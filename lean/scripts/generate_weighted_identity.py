#!/usr/bin/env python3
"""Emit kernel-checkable reductions for the weighted 400-term character moment.

This generator supplies graph data and explicit algebraic proof scripts. Every
relabeling and elimination is checked by Lean; Python is not a trusted oracle.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'Sarkozy/Variance/WeightedIdentityCertificate'
PAIRS = {n: list(combinations(range(n), 2)) for n in range(7)}
BASES = {
    'g5': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4)),
    'g10': ((0, 1), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)),
    'g12': ((0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)),
}
NODES, INDEX, PERMS = [], {}, []


def normalize(edges):
    return (-1) ** sum(a > b for a, b in edges), tuple(sorted((min(a, b), max(a, b)) for a, b in edges))


@lru_cache(None)
def canonical(edges):
    active = sorted({v for e in edges for v in e})
    inactive = [v for v in range(6) if v not in active]
    n = len(active)
    best, best_sign, best_perm = None, None, None
    for pi in permutations(range(n)):
        perm = [0] * 6
        for v, w in zip(active, pi):
            perm[v] = w
        for v, w in zip(inactive, range(n, 6)):
            perm[v] = w
        sign, image = normalize([(perm[a], perm[b]) for a, b in edges])
        mask = sum(1 << PAIRS[n].index(e) for e in image)
        if best is None or mask < best:
            best, best_sign, best_perm = mask, sign, perm
        elif mask == best and sign != best_sign:
            inverse = [perm.index(i) for i in range(6)]
            auto = tuple(inverse[best_perm[v]] for v in range(6))
            return 'zero', -1, auto, edges
    image = tuple(e for i, e in enumerate(PAIRS[n]) if best >> i & 1)
    return 'iso', best_sign, tuple(best_perm), image


def add(a, b, factor=1, power=0):
    result = defaultdict(int, a)
    for (name, k), value in b.items():
        result[name, k + power] += factor * value
    return {k: v for k, v in result.items() if v}


def perm_index(perm):
    if perm not in PERMS:
        PERMS.append(perm)
    return PERMS.index(perm)


def reduce_graph(edges):
    if edges in INDEX:
        return INDEX[edges]
    node = {'edges': edges}
    loop = next((a for a, b in edges if a == b), None)
    if loop is not None:
        rest = list(edges); rest.remove((loop, loop))
        node.update(kind='loop', vertex=loop, rest=tuple(rest), expr={})
    elif not edges:
        node.update(kind='empty', expr={(None, 0): 1})
    elif len(edges) % 2:
        node.update(kind='odd', expr={})
    elif any(c >= 2 for c in Counter(edges).values()):
        a, b = next(e for e, c in Counter(edges).items() if c >= 2)
        rest = list(edges); rest.remove((a, b)); rest.remove((a, b)); rest = tuple(rest)
        sign, merged = normalize([(a if u == b else u, a if v == b else v) for u, v in rest])
        left, right = reduce_graph(rest), reduce_graph(merged)
        node.update(kind='double', a=a, b=b, left=left, right=right, sign=sign,
                    expr=add(NODES[left]['expr'], NODES[right]['expr'], -sign, 1))
    else:
        degrees = Counter(v for e in edges for v in e)
        leaf = next((v for v, d in sorted(degrees.items()) if d == 1), None)
        if leaf is not None:
            edge = next(e for e in edges if leaf in e)
            a = next(v for v in edge if v != leaf)
            rest = tuple(e for e in edges if e != edge)
            node.update(kind='leaf', vertex=leaf, a=a, rest=rest,
                        sign=1 if leaf < a else -1, expr={})
        else:
            kind, sign, perm, target = canonical(edges)
            if kind == 'zero':
                node.update(kind='automorphism', perm=perm_index(perm), expr={})
            elif target != edges:
                child = reduce_graph(target)
                node.update(kind='iso', perm=perm_index(perm), child=child, sign=sign,
                            expr=add({}, NODES[child]['expr'], sign))
            elif edges in BASES.values():
                name = next(k for k, v in BASES.items() if v == edges)
                node.update(kind='base', name=name, expr={(name, 0): 1})
            else:
                v = next(v for v, d in sorted(degrees.items()) if d == 2)
                a, b = [next(t for t in e if t != v) for e in edges if v in e]
                sign = (-1) ** sum(t > v for t in (a, b))
                rest = tuple(e for e in edges if v not in e)
                contract_sign, merged = normalize([(a if u == b else u, a if w == b else w) for u, w in rest])
                left, right = reduce_graph(rest), reduce_graph(merged)
                expr = add({}, NODES[right]['expr'], sign * contract_sign, 1)
                expr = add(expr, NODES[left]['expr'], -sign, 1)
                node.update(kind='degree2', vertex=v, a=a, b=b, sign=sign,
                            contract_sign=contract_sign, left=left, right=right, expr=expr)
    index = len(NODES)
    NODES.append(node); INDEX[edges] = index
    return index


def graph(edges):
    return '[' + ', '.join(f'({a}, {b})' for a, b in edges) + ']'


def expr_lean(expr):
    terms = []
    for (name, power), coefficient in sorted(expr.items(), key=lambda t: (str(t[0][0]), t[0][1])):
        factors = [f'({coefficient} : ℝ)']
        if power:
            factors.append(f'(q F) ^ {power}')
        if name:
            factors.append(f'{name} F')
        terms.append(' * '.join(factors))
    return ' + '.join(terms) or '0'


def product_lean(edges):
    result = '1'
    for a, b in reversed(edges):
        result = f'chi (x {b} - x {a}) * ({result})'
    return result


def pointwise(left, right, sign, indent='    '):
    # `change` checks the graph data and permutation by definitional reduction.
    result = [indent + 'intro x',
              indent + f'change {product_lean(left)} = ({sign} : ℝ) * ({product_lean(right)})']
    flips = sorted({(a, b) for a, b in left + right if a > b})
    if flips:
        result += [indent + 'rw [' + ', '.join(f'chi_sub_comm hm1 (x {b}) (x {a})' for a, b in flips) + ']']
    result += [indent + 'ring']
    return result


def proof_node(i, node):
    kind, edges = node['kind'], node['edges']
    hF = '_hF' if kind in ('empty', 'base', 'odd', 'loop', 'automorphism') else 'hF'
    hm1 = '_hm1' if kind in ('empty', 'base', 'loop') else 'hm1'
    out = [f'theorem reduce{i} ({hF} : ringChar F ≠ 2) ({hm1} : quadraticChar F (-1) = -1) :',
           f'    moment F graph{i} = {expr_lean(node["expr"])} := by']
    if kind == 'empty':
        out += ['  exact moment_nil F']
    elif kind == 'base':
        out += [f'  simp only [{node["name"]}, graph{i}, one_mul]']
    elif kind == 'odd':
        out += [f'  exact moment_odd F hm1 graph{i} (by decide +kernel)']
    elif kind == 'automorphism':
        k = node['perm']; perm = PERMS[k]
        left = tuple((perm[a], perm[b]) for a, b in edges)
        out += [f'  have h : moment F graph{i} = (-1 : ℝ) * moment F graph{i} := by',
                f'    apply moment_relabel F graph{i} graph{i} perm{k} (-1)']
        out += pointwise(left, edges, -1, '    ')
        out += ['  linarith']
    elif kind == 'iso':
        k, child, sign = node['perm'], node['child'], node['sign']; perm = PERMS[k]
        left = tuple((perm[a], perm[b]) for a, b in edges)
        out += [f'  have h : moment F graph{i} = ({sign} : ℝ) * moment F graph{child} := by',
                f'    apply moment_relabel F graph{i} graph{child} perm{k} ({sign})']
        out += pointwise(left, NODES[child]['edges'], sign)
        out += [f'  rw [h, reduce{child} F hF hm1]', '  ring']
    elif kind in ('loop', 'leaf'):
        v, rest = node['vertex'], node['rest']
        sign = node.get('sign', 1)
        head = (v, v) if kind == 'loop' else (v, node['a'])
        target = (head,) + rest
        out += [f'  have h : moment F graph{i} = ({sign} : ℝ) * moment F ({graph(target)} : Graph) := by',
                f'    apply moment_pointwise F graph{i} {graph(target)} ({sign})']
        out += pointwise(edges, target, sign)
        if kind == 'loop':
            out += [f'  rw [h, moment_loop F {v} {graph(rest)}, mul_zero]']
        else:
            a = node['a']
            out += [f'  rw [h, moment_leaf F hF hm1 {v} {a} (by decide +kernel)',
                    f'    {graph(rest)} (by decide +kernel), mul_zero]']
    elif kind in ('double', 'degree2'):
        a, b = node['a'], node['b']; left, right = node['left'], node['right']
        rest = NODES[left]['edges']; sign = node['sign'] if kind == 'degree2' else 1
        heads = ((a, b), (a, b)) if kind == 'double' else ((node['vertex'], a), (node['vertex'], b))
        out += [f'  have h : moment F graph{i} = ({sign} : ℝ) * moment F ({graph(heads)} ++ graph{left}) := by',
                f'    apply moment_pointwise F graph{i} ({graph(heads)} ++ graph{left}) ({sign})']
        out += pointwise(edges, heads + rest, sign)
        csign = node['sign'] if kind == 'double' else node['contract_sign']
        merged = tuple((a if u == b else u, a if v == b else v) for u, v in rest)
        out += [f'  have hc : moment F (identify {a} {b} graph{left}) =',
                f'      ({csign} : ℝ) * moment F graph{right} := by',
                f'    apply moment_pointwise F (identify {a} {b} graph{left}) graph{right} ({csign})']
        out += pointwise(merged, NODES[right]['edges'], csign)
        if kind == 'double':
            out += [f'  rw [h, List.cons_append, List.cons_append, List.nil_append,',
                    f'    moment_double F {a} {b} (by decide +kernel) graph{left}, hc]']
        else:
            v = node['vertex']
            out += [f'  rw [h, List.cons_append, List.cons_append, List.nil_append,',
                    f'    moment_degree_two F hF {v} {a} {b} (by decide +kernel) (by decide +kernel)',
                    f'      (by decide +kernel) graph{left} (by decide +kernel), hc]']
        for child in sorted({left, right}):
            out += [f'  rw [reduce{child} F hF hm1]']
        if any(power for n in (node, NODES[left], NODES[right]) for _, power in n['expr']):
            out += ['  unfold q']
        out += ['  ring']
    else:
        raise RuntimeError(kind)
    return out + ['']


def term_proofs(terms, subsets, roots, half):
    signs = [1, 1, -1, -1, 1]
    lines = ['module', '', 'public import Sarkozy.Variance.WeightedIdentityCertificate.Data', '',
             '/-! The 400 terms before graph relabeling. -/', '', '@[expose] public section', '',
             'namespace Sarkozy.Variance.WeightedIdentityCertificate', '',
             'open Sarkozy.Variance.CharacterGraph', '',
             'def starGraph (a : Fin 5) (v : Fin 6) : Graph :=', '  match a with']
    for i, subset in enumerate(subsets):
        pattern = str(i) if i < 4 else '_'
        edges = '[' + ', '.join(f'({roots[j]}, v)' for j in subset) + ']'
        lines += [f'  | {pattern} => {edges}']
    lines += ['', 'def starSign (a : Fin 5) : ℝ :=', '  match a with']
    for i, s in enumerate(signs):
        lines += [f'  | {i if i < 4 else "_"} => {s}']
    lines += ['', 'def halfGraph (h : Fin 16) : Graph :=', '  match h with']
    for mask in range(16):
        lines += [f'  | {mask if mask < 15 else "_"} => {graph(tuple(e for j, e in enumerate(half) if mask >> j & 1))}']
    lines += ['', 'def termGraph (a b : Fin 5) (h : Fin 16) : Graph :=',
              '  starGraph a 2 ++ starGraph b 5 ++ halfGraph h', '',
              'variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]', '',
              'noncomputable def termValue (a b : Fin 5) (h : Fin 16) : ℝ :=',
              '  starSign a * starSign b * moment F (termGraph a b h)', '',
              'end Sarkozy.Variance.WeightedIdentityCertificate', '']
    (OUT / 'Terms.lean').write_text('\n'.join(lines))
    block_exprs = []
    for block in range(25):
        lines = ['module', '', 'public import Sarkozy.Variance.WeightedIdentityCertificate.Reductions22',
                 'public import Sarkozy.Variance.WeightedIdentityCertificate.Terms', '',
                 '/-! Sixteen explicitly checked terms of the weighted character expansion. -/', '',
                 '@[expose] public section', '', 'namespace Sarkozy.Variance.WeightedIdentityCertificate', '',
                 'open Finset Sarkozy.Variance.CharacterGraph Sarkozy.L20Cap', '',
                 'variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]', '']
        block_expr = {}
        for index in range(block * 16, block * 16 + 16):
            t = terms[index]; a, b, mask, node = t['a'], t['b'], t['mask'], t['node']
            raw = tuple([(roots[i], 2) for i in subsets[a]] + [(roots[i], 5) for i in subsets[b]] +
                        [e for j, e in enumerate(half) if mask >> j & 1])
            orientation, edges = normalize(raw)
            result = add({}, NODES[node]['expr'], t['sign'])
            block_expr = add(block_expr, result)
            lines += [f'theorem term{index} (hF : ringChar F ≠ 2) (hm1 : quadraticChar F (-1) = -1) :',
                      f'    termValue F {a} {b} {mask} = {expr_lean(result)} := by',
                      f'  have h : moment F (termGraph {a} {b} {mask}) =',
                      f'      ({orientation} : ℝ) * moment F graph{node} := by',
                      f'    apply moment_pointwise F (termGraph {a} {b} {mask}) graph{node} ({orientation})']
            lines += pointwise(raw, edges, orientation)
            lines += [f'  change ({signs[a]} : ℝ) * ({signs[b]} : ℝ) * moment F (termGraph {a} {b} {mask}) = _',
                      f'  rw [h, reduce{node} F hF hm1]', '  ring', '']
        a, b = divmod(block, 5)
        lines += [f'theorem block{block} (hF : ringChar F ≠ 2) (hm1 : quadraticChar F (-1) = -1) :',
                  f'    (∑ h : Fin 16, termValue F {a} {b} h) = {expr_lean(block_expr)} := by',
                  '  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,',
                  '    Fin.reduceSucc, add_zero]']
        lines += ['  rw [' + ', '.join(f'term{i} F hF hm1' for i in range(block * 16, block * 16 + 16)) + ']',
                  '  ring', '', 'end Sarkozy.Variance.WeightedIdentityCertificate', '']
        (OUT / f'TermReductions{block:02}.lean').write_text('\n'.join(lines))
        block_exprs.append(block_expr)
    return block_exprs


def main():
    roots, signs = [0, 3, 1, 4], [-1, -1, 1, 1]
    half = [(a, c) for a in roots[:2] for c in roots[2:]]
    subsets = [s for k in (3, 4) for s in combinations(range(4), k)]
    terms, total = [], {}
    for ai, bi, mask in product(range(5), range(5), range(16)):
        a, b = subsets[ai], subsets[bi]
        arrows = [(roots[i], 2) for i in a] + [(roots[i], 5) for i in b]
        arrows += [e for j, e in enumerate(half) if mask >> j & 1]
        sign, edges = normalize(arrows)
        for i in a + b:
            sign *= signs[i]
        node = reduce_graph(edges)
        total = add(total, NODES[node]['expr'], sign)
        terms.append(dict(a=ai, b=bi, mask=mask, sign=sign, node=node))
    expected = {('g5', 0): 4, ('g5', 1): 8, ('g12', 0): 1, ('g10', 0): 24,
                (None, 1): 5, (None, 2): -4, (None, 3): 14, (None, 4): -15}
    if total != expected:
        raise RuntimeError(('Unexpected reduction', total))
    OUT.mkdir(parents=True, exist_ok=True)
    data = ['module', '', 'public import Sarkozy.Variance.CharacterGraphElimination', '',
            '/-! Explicit graphs and permutations for the weighted moment certificate. -/', '',
            '@[expose] public section', '', 'namespace Sarkozy.Variance.WeightedIdentityCertificate', '',
            'open Sarkozy.Variance.CharacterGraph', '', 'abbrev Graph := List (Fin 6 × Fin 6)', '']
    for i, n in enumerate(NODES):
        data += [f'def graph{i} : Graph := {graph(n["edges"])}', '']
    for i, perm in enumerate(PERMS):
        inverse = [perm.index(j) for j in range(6)]
        vec = lambda xs: '![' + ', '.join(map(str, xs)) + ']'
        data += [f'def perm{i} : Equiv.Perm (Fin 6) where', f'  toFun := {vec(perm)}',
                 f'  invFun := {vec(inverse)}', '  left_inv := by decide +kernel',
                 '  right_inv := by decide +kernel', '']
    data += ['variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]', '',
             'noncomputable def q : ℝ := (Fintype.card F : ℝ)⁻¹', '']
    for name, edges in BASES.items():
        data += [f'noncomputable def {name} : ℝ := moment F ({graph(edges)} : Graph)', '']
    data += ['end Sarkozy.Variance.WeightedIdentityCertificate', '']
    (OUT / 'Data.lean').write_text('\n'.join(data))
    for chunk, start in enumerate(range(0, len(NODES), 20)):
        previous = 'Data' if chunk == 0 else f'Reductions{chunk - 1:02}'
        lines = ['module', '', f'public import Sarkozy.Variance.WeightedIdentityCertificate.{previous}', '',
                 '/-! Kernel-checked graph moment reductions. -/', '', '@[expose] public section', '',
                 'namespace Sarkozy.Variance.WeightedIdentityCertificate', '',
                 'open Sarkozy.Variance.CharacterGraph Sarkozy.L20Cap', '',
                 'variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]', '']
        for i in range(start, min(start + 20, len(NODES))):
            lines += proof_node(i, NODES[i])
        lines += ['end Sarkozy.Variance.WeightedIdentityCertificate', '']
        (OUT / f'Reductions{chunk:02}.lean').write_text('\n'.join(lines))
    serial = []
    for n in NODES:
        n = dict(n)
        n['expr'] = [[name, power, value] for (name, power), value in n['expr'].items()]
        serial.append(n)
    (OUT / 'manifest.json').write_text(json.dumps(dict(nodes=serial, perms=PERMS, terms=terms), indent=2) + '\n')
    term_proofs(terms, subsets, roots, half)
    assembly = ['module', '']
    assembly += [f'public import Sarkozy.Variance.WeightedIdentityCertificate.TermReductions{i:02}' for i in range(25)]
    assembly += ['', '/-! Sum the 400 independently checked term identities. -/', '',
                 '@[expose] public section', '', 'namespace Sarkozy.Variance.WeightedIdentityCertificate', '',
                 'open Finset', '', 'variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]', '',
                 'theorem weighted_sum (hF : ringChar F ≠ 2) (hm1 : quadraticChar F (-1) = -1) :',
                 '    (∑ a : Fin 5, ∑ b : Fin 5, ∑ h : Fin 16, termValue F a b h) =',
                 '      (4 + 8 * q F) * g5 F + g12 F + 24 * g10 F +',
                 '        5 * q F - 4 * q F ^ 2 + 14 * q F ^ 3 - 15 * q F ^ 4 := by',
                 '  simp only [Fin.sum_univ_five]',
                 '  rw [' + ', '.join(f'block{i} F hF hm1' for i in range(25)) + ']',
                 '  ring', '', 'end Sarkozy.Variance.WeightedIdentityCertificate', '']
    (OUT / 'Assembly.lean').write_text('\n'.join(assembly))
    print(len(NODES), 'reduction nodes;', len(PERMS), 'permutations;', Counter(n['kind'] for n in NODES))


if __name__ == '__main__':
    main()
