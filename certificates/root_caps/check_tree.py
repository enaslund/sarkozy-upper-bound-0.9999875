#!/usr/bin/env python3
"""Independent checker for dumped decision trees / leaf certificates.

Requirements checked (EXTRACTION.md, paper Lemma wt:extraction):
 * every node state is a cylinder (P,A) with P&A=0;
 * the tree is a binary split tree: each internal node has exactly two children,
   obtained by deciding one previously free edge present / absent;
 * the root of every class is an A/B class of an independently enumerated
   compressed initial partition (and, for full runs, every class occurs once);
 * every leaf: k in {2,3,4}, distinct witness vertices, diagonal pairs present,
   all rectangle pairs decided, SCCs of the contracted present digraph of size
   <=2 (b = number of 2-SCCs; mult must be 1), or (only if allowed) a complete
   3x3 rectangle with mult=10;
 * covers disjoint from witnesses, and every non-absent pair outside V x W meets
   C_x or C_z;
 * ex == 2b + f_V + f_W + e(V) + e(W) + e(V,C_x) + e(W,C_z);
 * factor orders are permutations of U_x,U_z,C_z,C_x and the stored signature
   equals the multiset of s-values (t+h) for those orders, with exactly
   2(n-k) factors and s <= dmax;
 * complement mode: leaves have a present 3-matching; excluded leaves have
   non-absent matching number <= 2.
"""
import sys, json, argparse, gzip
from collections import Counter

if not __debug__:
    raise RuntimeError("Certificate checker requires Python without -O")

def popc(x):
    return x.bit_count()

def read_graph(path):
    t = open(path).read().split()
    n = int(t[0]); v = list(map(int, t[1:]))
    assert len(v) == 2 * n * n
    sig = [v[i*n:(i+1)*n] for i in range(n)]
    adj = [v[n*n+i*n:n*n+(i+1)*n] for i in range(n)]
    return n, sig, adj

class Fail(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Fail(msg)

def max_matching_upto3(edges_xy):
    """Maximum matching size (capped at 3) of a bipartite edge list, by brute force over small structure."""
    # simple augmenting path (independent of C++ Kuhn implementation)
    nbr = {}
    for x, y in edges_xy:
        nbr.setdefault(x, []).append(y)
    match_of_y = {}
    def try_x(x, seen):
        for y in nbr.get(x, ()):
            if y in seen:
                continue
            seen.add(y)
            if y not in match_of_y or try_x(match_of_y[y], seen):
                match_of_y[y] = x
                return True
        return False
    size = 0
    for x in nbr:
        if try_x(x, set()):
            size += 1
            if size >= 3:
                return 3
    return size

def has_three_disjoint(edges_xy):
    """Brute-force check for three pairwise disjoint edges (independent of matching code)."""
    E = edges_xy
    L = len(E)
    for a in range(L):
        xa, ya = E[a]
        for b in range(a+1, L):
            xb, yb = E[b]
            if xb == xa or yb == ya:
                continue
            for c in range(b+1, L):
                xc, yc = E[c]
                if xc != xa and xc != xb and yc != ya and yc != yb:
                    return True
    return False

class Checker:
    def __init__(self, args):
        self.args = args
        self.n, self.sig, self.adj = read_graph(args.graph)
        self.dmax = args.dmax
        self.stats = Counter()
        self.hist = Counter()
        self.class_seen = set()
        self.max_s = 0
        self.failures = []
        self.vals_out = open(args.save_vals, 'w') if args.save_vals else None
        self.fac = None; self.class_cost = 0.0
        self.cost_out = open(args.class_costs, 'w') if args.class_costs else None
        if args.factors:
            import math
            t = open(args.factors).read().split()
            rr, rf, eh, d = float(t[0]), float(t[1]), float(t[2]), int(t[3])
            vals = list(map(float, t[4:]))
            sq = {}
            for s_ in range(d + 1):
                sq[s_] = math.sqrt(vals[2 * s_]); sq[80 + s_] = math.sqrt(vals[2 * s_ + 1])
            self.fac = (rr, rf, eh, sq)

    # ---------------- graph header ----------------
    def setup(self, edges, rank):
        n = self.n
        m = len(edges)
        if self.args.exhaustive:
            assert m <= 24
            self.cov_leaf = bytearray(1 << m)
            self.cov_excl = bytearray(1 << m)
        self.m = m
        self.edges = edges
        expected = {(i, j) for i in range(n) for j in range(n) if self.sig[i][j]}
        need(set(edges) == expected and len(edges) == len(expected), 'edge list differs from graph')
        # documented numbering: column then row
        need(edges == sorted(edges, key=lambda e: (e[1], e[0])), 'edge ids not column-major')
        self.eid = {e: i for i, e in enumerate(edges)}
        self.ALL = (1 << m) - 1
        self.row = [0] * n
        self.col = [0] * n
        for i, (x, y) in enumerate(edges):
            self.row[x] |= 1 << i
            self.col[y] |= 1 << i
        self.adjbits = [sum(1 << v for v in range(n) if self.adj[u][v]) for u in range(n)]
        need(all(self.adj[u][u] == 0 for u in range(n)), 'adj diagonal')
        need(all(self.adj[u][v] == self.adj[v][u] for u in range(n) for v in range(n)), 'adj symmetric')
        self.rank = rank
        if self.args.order_file:
            order = list(map(int, open(self.args.order_file).read().split()))
            need(sorted(order) == list(range(m)), 'order not permutation')
            for i, e in enumerate(order):
                need(rank[e] == i, 'rank mismatch with order file')
        self.enumerate_classes()

    # ---------------- independent initial partition ----------------
    def enumerate_classes(self):
        m, n = self.m, self.n
        if self.args.class_order == 'index':
            key = list(range(m))
        else:
            key = list(self.rank)
        seq = sorted(range(m), key=lambda e: key[e])
        before = {}  # key value -> mask of edges with smaller key
        acc = 0
        for e in seq:
            before[key[e]] = acc
            acc |= 1 << e
        classes = []
        for e1 in seq:
            x, y = self.edges[e1]
            k1 = key[e1]
            disj = self.ALL & ~self.row[x] & ~self.col[y]
            # A classes
            for e2 in seq:
                if key[e2] <= k1 or self.edges[e2][0] != x:
                    continue
                for e3 in seq:
                    if key[e3] <= k1 or self.edges[e3][1] != y:
                        continue
                    P = (1 << e1) | (1 << e2) | (1 << e3)
                    A = before[k1] | disj | (self.row[x] & before[key[e2]]) | (self.col[y] & before[key[e3]])
                    A &= ~P
                    classes.append((P, A))
            # B classes
            for e2 in seq:
                if key[e2] <= k1:
                    continue
                x2, y2 = self.edges[e2]
                if x2 == x or y2 == y:
                    continue
                P0 = (1 << e1) | (1 << e2)
                A0 = (before[k1] | (disj & before[key[e2]])) & ~P0
                qs = []
                for (cx, cy) in ((x, y2), (x2, y)):
                    c = self.eid.get((cx, cy))
                    if c is not None and not (A0 >> c) & 1:
                        qs.append(c)
                for mask in range(1 << len(qs)):
                    P, A = P0, A0
                    for i, c in enumerate(qs):
                        if (mask >> i) & 1:
                            P |= 1 << c
                        else:
                            A |= 1 << c
                    classes.append((P, A))
        self.classes = classes
        self.class_index = {}
        for i, s in enumerate(classes):
            need(s not in self.class_index, 'duplicate class state')
            self.class_index[s] = i
        terminal = 1 + m
        for i in range(n):
            r = sum(1 for j in range(n) if self.sig[i][j])
            c = sum(1 for j in range(n) if self.sig[j][i])
            terminal += (2**r - 1 - r) + (2**c - 1 - c)
        self.terminal = terminal
        total = sum(1 << (m - popc(P | A)) for P, A in classes)
        need(total + terminal == 1 << m, 'independent class masses + terminal != 2^m')
        self.stats['classes_enumerated'] = len(classes)

    # ---------------- leaf certificate ----------------
    def check_leaf(self, P, A, tok):
        n, m = self.n, self.m
        it = iter(tok)
        k = int(next(it)); mult = int(next(it)); ex = int(next(it))
        need(k in (2, 3, 4), 'k')
        xs = [int(next(it)) for _ in range(k)]
        ys = [int(next(it)) for _ in range(k)]
        cxm = int(next(it), 16); cym = int(next(it), 16)
        ords = []
        for g in range(4):
            c = int(next(it))
            ords.append([int(next(it)) for _ in range(c)])
        ns = int(next(it))
        sig = {}
        for _ in range(ns):
            j = int(next(it)); c = int(next(it))
            need(j not in sig and c > 0, "duplicate or nonpositive signature entry")
            sig[j] = c
        need(next(it, None) is None, 'trailing tokens')
        F = self.ALL & ~P & ~A
        need(len(set(xs)) == k and len(set(ys)) == k, 'witness vertices not distinct')
        need(all(0 <= v < n for v in xs + ys), 'witness vertex range')
        rect = 0
        pres = [[False] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                e = self.eid.get((xs[i], ys[j]))
                if e is None:
                    continue
                rect |= 1 << e
                need(((P | A) >> e) & 1, 'rectangle pair undecided')
                pres[i][j] = bool((P >> e) & 1)
        for i in range(k):
            need(pres[i][i], 'diagonal pair not present')
        # SCCs of contracted digraph i->j iff (x_i,y_j) present
        reach = [[i == j or pres[i][j] for j in range(k)] for i in range(k)]
        for h in range(k):
            for i in range(k):
                if reach[i][h]:
                    for j in range(k):
                        if reach[h][j]:
                            reach[i][j] = True
        sizes = []
        done = set()
        for i in range(k):
            if i in done:
                continue
            comp = [j for j in range(k) if reach[i][j] and reach[j][i]]
            done.update(comp)
            sizes.append(len(comp))
        if max(sizes) <= 2:
            b = sum(1 for s in sizes if s == 2)
            need(mult == 1, 'mult != 1 for SCC-valid leaf')
        else:
            complete = k == 3 and all(pres[i][j] for i in range(3) for j in range(3))
            need(self.args.allow_mult10 and complete and mult == 10, 'large SCC without allowed complete-rectangle multiplier')
            b = 0
            self.stats['mult10_leaves'] += 1
        Vm = sum(1 << v for v in xs); Wm = sum(1 << v for v in ys)
        need(cxm >> n == 0 and cym >> n == 0, 'cover range')
        need(cxm & Vm == 0 and cym & Wm == 0, 'cover meets witness')
        covered = rect
        rowsV = 0
        for x in xs:
            rowsV |= self.row[x]
        colsW = 0
        for y in ys:
            colsW |= self.col[y]
        for x in range(n):
            if (cxm >> x) & 1:
                covered |= self.row[x]
            if (cym >> x) & 1:
                covered |= self.col[x]
        nonabs = self.ALL & ~A
        need(nonabs & ~covered == 0, 'cover property fails')
        fV = popc(F & rowsV); fW = popc(F & colsW)
        eV = sum(self.adj[xs[i]][xs[j]] for i in range(k) for j in range(i))
        eW = sum(self.adj[ys[i]][ys[j]] for i in range(k) for j in range(i))
        eVC = sum(popc(self.adjbits[x] & cxm) for x in xs)
        eWC = sum(popc(self.adjbits[y] & cym) for y in ys)
        req = 2 * b + fV + fW + eV + eW + eVC + eWC
        if ex != req:
            need(ex > req, 'exponent too small: stored %d required %d' % (ex, req))
            self.stats['exponent_conservative'] += 1
        full = (1 << n) - 1
        Ux = full & ~Vm & ~cxm; Uz = full & ~Wm & ~cym
        groups = ((Ux, Vm | cxm, 'x', 0), (Uz, Wm | cym, 'z', 0), (cym, 0, 'z', 80), (cxm, 0, 'x', 80))
        cnt = Counter()
        for (want, lab, side, off), order in zip(groups, ords):
            need(len(order) == popc(want) and sum(1 << v for v in order) == want and len(set(order)) == len(order), 'factor order not a permutation of its set')
            for u in order:
                h = popc(F & (self.row[u] if side == 'x' else self.col[u]))
                t = popc(self.adjbits[u] & lab)
                s = h + t
                if s > self.max_s:
                    self.max_s = s
                need(s <= self.dmax, 'factor index beyond table: %d' % s)
                cnt[off + s] += 1
                lab |= 1 << u
        need(sum(cnt.values()) == 2 * (n - k), 'factor count')
        need(dict(cnt) == sig, 'signature mismatch')
        if self.args.complement:
            Pe = [self.edges[e] for e in range(m) if (P >> e) & 1]
            need(max_matching_upto3(Pe) == 3, 'complement leaf without present 3-matching')
            if self.args.exhaustive:
                need(has_three_disjoint(Pe), 'complement leaf without present 3-matching (brute force)')
        self.stats['leaves_k%d' % k] += 1
        self.hist[(k, ex, mult, tuple(sorted(sig.items())))] += 1
        if self.fac is not None:
            rr, rf, eh, sq = self.fac
            c = mult * 2.0 ** (0.5 * ex) * rr ** (k - 2) * rf * rf * (1 - eh) ** (-k)
            for j, v in sig.items():
                c *= sq[j] ** v
            self.class_cost += c
        return b

    def check_excluded(self, P, A):
        need(self.args.complement, 'excluded leaf outside complement mode')
        NA = self.ALL & ~A
        E = [self.edges[e] for e in range(self.m) if (NA >> e) & 1]
        need(max_matching_upto3(E) <= 2, 'excluded leaf matching (aug path) >2')
        if self.args.exhaustive:
            need(not has_three_disjoint(E), 'excluded leaf has non-absent 3-matching')
        self.stats['excluded_leaves'] += 1
        self.excluded_mass += 1 << (self.m - popc(P | A))

    # ---------------- stream ----------------
    def run(self, stream):
        edges = []
        rank = None
        self.excluded_mass = 0
        cur = None
        stack = []
        root_done = False
        leaf_mass = 0
        cls_state = None
        for line in stream:
            tag = line[0]
            if tag == 'e':
                if getattr(self, 'm', None) is not None and hasattr(self, 'edges') and len(edges) == len(self.edges) and rank is not None:
                    # repeated header from a concatenated stream: restart collection
                    edges = []; rank = None; self.repeat_header = True
                _, i, x, y = line.split()
                need(int(i) == len(edges), 'edge id order')
                edges.append((int(x), int(y)))
                continue
            if tag == 'G':
                _, n, m = line.split(); need(int(n) == self.n, 'n'); self.m_hdr = int(m); continue
            if tag == 'R':
                rank = list(map(int, line.split()[1:]))
                need(len(edges) == self.m_hdr and len(rank) == self.m_hdr, 'header lengths')
                if getattr(self, 'repeat_header', False):
                    need(edges == self.edges and rank == self.rank, 'repeated header differs')
                    self.repeat_header = False
                else:
                    self.setup(edges, rank)
                continue
            if tag == 'P':
                self.params = line.strip(); continue
            if tag == 'Z':
                need(cur is None and not stack, 'trailer before complete class end')
                self.trailer = line.strip(); continue
            if tag == 'C':
                need(cur is None and not stack, 'new class before previous class end')
                tok = line.split()
                cid = int(tok[1]); P = int(tok[2], 16); A = int(tok[3], 16)
                if self.vals_out is not None and len(tok) > 8:
                    self.vals_out.write('%d %s\n' % (cid, tok[8]))
                try:
                    need(P & A == 0, 'class P&A')
                    need((P, A) in self.class_index, 'class state not an A/B class')
                    idx = self.class_index[(P, A)]
                    need(idx == cid, 'class id %d maps to independent class %d' % (cid, idx))
                    need(cid not in self.class_seen, 'class repeated')
                except (Fail, KeyError) as f:
                    self.fail('class %d: %s' % (cid, f))
                self.class_seen.add(cid)
                cur = cid; cls_state = (P, A); stack = []; root_done = False; leaf_mass = 0
                self.class_cost = 0.0; self.class_val = tok[8] if len(tok) > 8 else ''
                self.stats['classes_checked'] += 1
                continue
            if tag == 'E':
                end = line.split()
                need(cur is not None and len(end) == 2 and int(end[1]) == cur, 'class end id')
                if self.cost_out is not None:
                    self.cost_out.write('%s %s %.17g\n' % (cur, self.class_val, self.class_cost))
                try:
                    need(root_done and not stack, 'tree incomplete at class end')
                    P, A = cls_state
                    need(leaf_mass == 1 << (self.m - popc(P | A)), 'leaf masses do not sum to class mass')
                except Fail as f:
                    self.fail('class %d: %s' % (cur, f))
                cur = None
                continue
            if tag in 'ILX':
                tok = line.split()
                P = int(tok[1], 16); A = int(tok[2], 16)
                try:
                    need(cur is not None, 'node outside class')
                    need(P >= 0 and A >= 0 and ((P | A) & ~self.ALL) == 0, 'node mask outside graph')
                    need(P & A == 0, 'node P&A')
                    if not stack:
                        need(not root_done, 'second root')
                        need((P, A) == cls_state, 'root state != class state')
                    else:
                        fr = stack[-1]
                        P0, A0 = fr[0], fr[1]
                        need(P0 & ~P == 0 and A0 & ~A == 0, 'child not refinement of parent')
                        d = (P & ~P0) | (A & ~A0)
                        need(d and d & (d - 1) == 0, 'child differs from parent by %d edges' % popc(d))
                        side = 1 if P & d else 0
                        if fr[2] == 0:
                            fr[3] = d; fr[4] = side
                        else:
                            need(fr[2] == 1 and fr[3] == d and fr[4] != side, 'second child is not the complementary decision')
                        fr[2] += 1
                    if tag == 'I':
                        stack.append([P, A, 0, None, None])
                        self.stats['internal_nodes'] += 1
                    else:
                        if tag == 'L':
                            self.check_leaf(P, A, tok[3:])
                        else:
                            self.check_excluded(P, A)
                        leaf_mass += 1 << (self.m - popc(P | A))
                        if self.args.exhaustive:
                            F = self.ALL & ~P & ~A
                            arr = self.cov_leaf if tag == 'L' else self.cov_excl
                            sub = F
                            while True:
                                arr[P | sub] += 1
                                if sub == 0:
                                    break
                                sub = (sub - 1) & F
                        if not stack:
                            root_done = True
                        while stack and stack[-1][2] == 2:
                            stack.pop()
                        if not stack:
                            root_done = True
                except (Fail, StopIteration, ValueError, KeyError, IndexError) as f:
                    self.fail('class %s: %s %s' % (cur, type(f).__name__, f))
                    # resynchronise: abandon this class
                continue
            raise SystemExit('unknown line: ' + line[:50])
        need(cur is None and not stack and hasattr(self, 'trailer'), 'incomplete certificate stream')

    def exhaustive_report(self):
        m, n = self.m, self.n
        bad = Counter()
        nonstar = 0
        for S in range(1 << m):
            star = popc(S) <= 1 or any(S & ~self.row[x] == 0 for x in range(n)) or any(S & ~self.col[y] == 0 for y in range(n))
            cl, ce = self.cov_leaf[S], self.cov_excl[S]
            if star:
                if cl or ce:
                    bad['star_covered'] += 1
                continue
            nonstar += 1
            if self.args.complement:
                E = [self.edges[e] for e in range(m) if (S >> e) & 1]
                ge3 = has_three_disjoint(E)
                if ge3 and not (cl == 1 and ce == 0):
                    bad['ge3_not_once_in_leaves'] += 1
                if not ge3 and not (ce == 1 and cl == 0):
                    bad['two_not_once_in_excluded'] += 1
            else:
                if not (cl == 1 and ce == 0):
                    bad['nonstar_not_once'] += 1
        return dict(nonstar_subsets=nonstar, problems=dict(bad), ok=not bad)

    def fail(self, msg):
        self.stats['failures'] += 1
        if len(self.failures) < 50:
            self.failures.append(msg)

def load_hist(path):
    raw = open(path, 'rb').read()
    if path.endswith('.gz'):
        raw = gzip.decompress(raw)
    d = json.loads(raw)
    h = Counter()
    for k, ex, mult, count, sig in d['rows']:
        h[(k, ex, mult, tuple((s, v) for s, v in sig))] += count
    return h

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--graph', required=True)
    ap.add_argument('--order-file')
    ap.add_argument('--class-order', choices=('index', 'rank'), default='index')
    ap.add_argument('--dmax', type=int, required=True)
    ap.add_argument('--allow-mult10', action='store_true')
    ap.add_argument('--complement', action='store_true')
    ap.add_argument('--full', action='store_true', help='require every class exactly once')
    ap.add_argument('--compare-hist', action='append', default=[])
    ap.add_argument('--out')
    ap.add_argument('--exhaustive', action='store_true')
    ap.add_argument('--save-vals')
    ap.add_argument('--range', nargs=2, type=int)
    ap.add_argument('--save-hist')
    ap.add_argument('--factors')
    ap.add_argument('--class-costs')
    a = ap.parse_args()
    C = Checker(a)
    C.run(sys.stdin)
    if C.vals_out is not None:
        C.vals_out.close()
    if C.cost_out is not None:
        C.cost_out.close()
    res = dict(stats=dict(C.stats), max_s=C.max_s, failures=C.failures, params=getattr(C, 'params', None), trailer=getattr(C, 'trailer', None))
    if a.complement:
        res['excluded_mass'] = str(C.excluded_mass)
    if a.full:
        res['all_classes_once'] = C.class_seen == set(range(len(C.classes)))
    if a.range:
        res['range_classes_exact'] = C.class_seen == set(range(a.range[0], a.range[1]))
    res['classes_total'] = len(C.classes)
    if a.save_hist:
        with open(a.save_hist, 'w') as f:
            json.dump([[k, ex, mult, cnt, [list(t) for t in sig]] for (k, ex, mult, sig), cnt in sorted(C.hist.items())], f)
    if a.exhaustive:
        res['exhaustive'] = C.exhaustive_report()
    res['leaf_total'] = sum(C.hist.values())
    res['hist_rows'] = len(C.hist)
    for p in a.compare_hist:
        h = load_hist(p)
        res['compare:' + p.split('/')[-1]] = (h == C.hist)
        if h != C.hist:
            diff = (h - C.hist) + (C.hist - h)
            res['compare_diff_rows:' + p.split('/')[-1]] = len(diff)
    passed = not C.stats['failures'] and not C.failures
    passed = passed and all(v for k, v in res.items() if k in ('all_classes_once', 'range_classes_exact') or k.startswith('compare:'))
    if a.exhaustive:
        passed = passed and res['exhaustive']['ok']
    res['status'] = 'PASS' if passed else 'FAIL'
    js = json.dumps(res, indent=1, default=str)
    print(js)
    if a.out:
        open(a.out, 'w').write(js + '\n')
    if not passed:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
