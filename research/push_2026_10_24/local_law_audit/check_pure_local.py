#!/usr/bin/env python3
"""Fresh outward rational audit of the pure paired F law and matching increment.

No historical numerical certificate is an input.  Square roots and every
arithmetic operation are enclosed by fractions on a fixed 10**45 grid.
The proof, including the monotonicity and units conventions, is in AUDIT.md.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import json

S = 10**45


def floor_grid(x):
    return F((x.numerator*S)//x.denominator, S)


def ceil_grid(x):
    return -floor_grid(-x)


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    @staticmethod
    def of(x):
        return x if isinstance(x, I) else I(F(x), F(x))

    @staticmethod
    def enclose(lo, hi):
        return I(floor_grid(lo), ceil_grid(hi))

    def __add__(self, x):
        x = I.of(x)
        return I.enclose(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, x):
        return self+-I.of(x)

    def __rsub__(self, x):
        return I.of(x)+-self

    def __mul__(self, x):
        x = I.of(x)
        v = [a*b for a in (self.lo,self.hi) for b in (x.lo,x.hi)]
        return I.enclose(min(v),max(v))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = I.of(x)
        assert x.lo*x.hi > 0, (x.lo,x.hi)
        return self*I.enclose(1/x.hi,1/x.lo)

    def __rtruediv__(self, x):
        return I.of(x)/self

    def __pow__(self, n):
        assert isinstance(n,int) and n >= 0
        result = I.of(1)
        for _ in range(n):
            result = result*self
        return result

    def sqrt(self):
        assert self.lo >= 0
        a = isqrt((self.lo.numerator*S*S)//self.lo.denominator)
        b = isqrt((self.hi.numerator*S*S)//self.hi.denominator)
        if F(b*b,S*S) < self.hi:
            b += 1
        return I(F(a,S),F(b,S))


def less(a,b):
    a,b = I.of(a),I.of(b)
    assert a.hi < b.lo, (decimal(a.hi),decimal(b.lo))


def decimal(x):
    # All stored endpoints are exact decimal fractions on this grid.
    k = (x.numerator*S)//x.denominator
    sign = '-' if k<0 else ''
    k = abs(k)
    return f'{sign}{k//S}.{k%S:045d}'


def serial(x):
    if isinstance(x,I):
        return dict(lower=decimal(floor_grid(x.lo)),upper=decimal(ceil_grid(x.hi)))
    if isinstance(x,F):
        return str(x)
    if isinstance(x,dict):
        return {k:serial(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):
        return [serial(v) for v in x]
    return x


def collision_table():
    # Independent polynomial construction from (1+A)(1+B)CD and
    # (1+A)(1+B)(C+D), followed by the nine actual fibre substitutions.
    parts = [{m:F(1) for m in (12,13,14,15)},
             {m:F(1) for m in (4,5,6,7,8,9,10,11)}]
    edges = ((0,5),(3,2),(1,3),(0,4))
    rows = []
    for i,j in product(range(3),repeat=2):
        labels = list(range(6))
        labels[3+j] = i
        left,right = set(labels[:3]),set(labels[3:])
        fixed = {}
        for u,v in ((labels[0],labels[2]),(labels[3],labels[5])):
            fixed[u,v],fixed[v,u] = 1,-1
        chars = []
        for a,b in edges:
            u,v = labels[a],labels[b]
            if u==v:
                chars.append(('fixed',0,(u,v)))
            elif (u,v) in fixed:
                chars.append(('fixed',fixed[u,v],(u,v)))
            elif u in left and v in left:
                chars.append(('left',1,(u,v)))
            elif u in right and v in right:
                chars.append(('right',1,(u,v)))
            else:
                chars.append(('cross',1,(u,v)))
        prices = []
        for poly in parts:
            simplified = {}
            for mask,c in poly.items():
                keep = 0
                for bit in range(4):
                    if mask & (1<<bit):
                        if chars[bit][0]=='fixed':
                            c *= chars[bit][1]
                        else:
                            keep |= 1<<bit
                simplified[keep] = simplified.get(keep,F(0))+c
            price = [F(0)]*3
            for mask,c in simplified.items():
                cross = [chars[bit][2] for bit in range(4)
                         if mask&(1<<bit) and chars[bit][0]=='cross']
                assert len(cross)<=2
                degree = 0 if not cross else 1
                if len(cross)==2 and not set(cross[0])&set(cross[1]):
                    degree = 2
                price[degree] += abs(c)
            prices.append(price)
        rows.append(dict(collision=[i,j],symmetric=prices[0],skew=prices[1]))
    expected_s = [(4,0,0),(0,0,0),(0,2,0),(0,0,0),(1,2,1),
                  (0,2,2),(0,2,0),(0,2,2),(0,0,4)]
    expected_a = [(8,0,0),(0,4,0),(1,3,0),(0,4,0),(2,4,2),
                  (2,4,2),(1,3,0),(2,4,2),(0,8,0)]
    assert [tuple(z['symmetric']) for z in rows] == expected_s
    assert [tuple(z['skew']) for z in rows] == expected_a
    return rows


def local(X):
    q = I.of(F(1,X))
    r = I.of(F(1,isqrt(X)))
    Z,h = (1-q)*(1-2*q),1-14*q
    eta0 = 2*q/((1-3*q)*(1-4*q))
    eta1 = 4*q/h
    theta = 6*q*q/((1-4*q)*(1-5*q))
    rho = r*(1+q).sqrt()/(1-q)
    rhop = q*(1+rho)/(1-2*q)
    Gamma = 1+rho+rhop
    # Every quantity carrying r^k is evaluated with q and r separately.
    old_over_r = (Gamma+(2/Z+36)*r)/h
    old_actual_over_r = (old_over_r+(eta0*eta0/q)*r)/(1-eta0)
    nc_over_r = (8+(18/Z+144)*r)/h
    Ns_over_q = (3+2*I.of(2).sqrt())/(1-2*q)
    Na_over_q = 2*(2/Z).sqrt()+4/Z.sqrt()
    Cs_over_q = 5+(2/Z)*(10*r+9*q)+144*q/(1-q)
    Ca_over_q = 7+2*(2+2*q/(1-2*q)).sqrt()+(2/Z)*(34*r+6*q)+288*q/(1-q)
    lead_over_r = ((2+2*q*q/(1-2*q))/(1-q)).sqrt()+q/(1-q)
    sigma_over_q = (Ns_over_q+Cs_over_q)/h+(theta/q)*nc_over_r*r
    alpha_res_over_q = (Na_over_q+Ca_over_q)/h+(theta/q)*nc_over_r*r
    # The proof of invariant repair needs only a centered raw bound.
    raw_over_r = old_over_r+lead_over_r/h+(sigma_over_q+alpha_res_over_q)*r
    raw = raw_over_r*r
    rho_raw = (raw+eta1*eta1)/(1-eta1)
    kinv_over_q = (18/Z+144)/h
    rho_inv_over_q = (kinv_over_q+eta1*eta1/q)/(1-eta1)
    rho_inv = rho_inv_over_q*q
    eta_star_over_q = (eta0/q+eta1/q)/(1-eta1)
    ell_over_q = eta_star_over_q/(1-rho_inv)
    phi_over_q = eta_star_over_q+rho_inv_over_q*r*ell_over_q/(1-eta1).sqrt()
    crep_over_q = 2*eta1*ell_over_q/(1-eta1).sqrt()+2*phi_over_q*raw
    symmetric_over_q = (sigma_over_q+crep_over_q)/(1-eta0)
    transport_over_q = (14/h+2*eta0/q+eta0*eta0/q)*lead_over_r*r/(1-eta0)
    remainder_over_q = (alpha_res_over_q+crep_over_q)/(1-eta0)+transport_over_q+12*r
    # Coordinate singletons retain uniform laws under the actual marginal,
    # so density perturbation adds at most eta0 to their uniform correlation.
    singleton_correlation = rhop+eta0
    uniform_singleton_over_qr = r/(1-q)+q/((1-q)*(1-2*q))
    projected_W_over_qr = (2/(1-singleton_correlation)).sqrt()*(uniform_singleton_over_qr+eta0/q)
    leading_actual_over_r = (1+eta0)*lead_over_r+12*q
    new_actual_over_r = old_actual_over_r+leading_actual_over_r+(symmetric_over_q+remainder_over_q)*r
    tight_remainder_over_q = ((alpha_res_over_q+crep_over_q)/(1-eta0)
                             +transport_over_q+2*projected_W_over_qr*r)
    tight_leading_actual_over_r = ((1+eta0)*lead_over_r
                                  +2*projected_W_over_qr*q)
    less(eta0,1)
    less(eta1,1)
    less(rho_inv,rho_raw)
    less(rho_raw,1)
    less(2*phi_over_q*q,1)
    less(projected_W_over_qr,6)
    # h <= z0 is inherited from the exact normalizers; z0 <= 1 follows
    # from the positive numerator below at all smaller q.
    normalizer_positive = 14-123*q-420*q*q*q
    less(0,normalizer_positive)
    return dict(X=X,q=q,r=r,eta0=eta0,eta1=eta1,
                rho_raw=rho_raw,rho_inv=rho_inv,
                repair_multiplier_error=2*phi_over_q*q,
                repair_over_q=crep_over_q,
                centered_difference_residual_over_q=sigma_over_q+alpha_res_over_q,
                symmetric_over_q=symmetric_over_q,
                skew_remainder_over_q=remainder_over_q,
                tight_skew_remainder_over_q=tight_remainder_over_q,
                projected_W_over_qr=projected_W_over_qr,
                old_actual_over_r=old_actual_over_r,
                leading_actual_over_r=leading_actual_over_r,
                tight_leading_actual_over_r=tight_leading_actual_over_r,
                new_actual_over_r=new_actual_over_r)


def matching(X=39903170):
    q,r = I.of(F(1,X)),I.of(F(1,isqrt(X)))
    Z,h = (1-q)*(1-2*q),1-14*q
    eta0 = 2*q/((1-3*q)*(1-4*q))
    eta1 = 4*q/h
    gamma = (1+q*(1+2*r)/(1-2*q)).sqrt()
    tau = I.of(F(31,32))
    b,d,f = I.of('0.6426372'),I.of('0.5181074'),I.of('0.1607446')
    aa,cc,off = 1/(tau*tau)+1+2*d*d,tau*tau+1+2*b*b,b/tau+tau
    s0 = ((aa+cc+((aa-cc)*(aa-cc)+4*off*off).sqrt())/2).sqrt()
    s1 = I.of(6).sqrt()
    nstar = (1+8*r+(18/Z+144)*q)/h
    ez = nstar*6*q/((1-4*q)*(1-5*q))
    newrem = (18/Z+144)/h+ez
    oldrem = 19/(Z*h)
    leadnorm = 2*I.of(3).sqrt()*gamma
    rawcenter = leadnorm*r/h+newrem*q
    rho = (rawcenter+eta1*eta1)/(1-eta1)
    U_over_q = (eta0/q+eta1/q)/(1-eta1)
    ell_over_q = U_over_q/(1-rho)
    sup_over_q = U_over_q+(16/(h*(1-eta1)*(1-eta1))).sqrt()*ell_over_q
    repair_per_q = 2*sup_over_q*(rawcenter+14*q/h)
    k0 = (2*gamma/h+(oldrem+14/h+2*eta0/q+eta0*eta0/q)*r)/(1-eta0)
    k1 = (leadnorm/h+(newrem+14/h+repair_per_q+2*eta0/q+eta0*eta0/q)*r)/(1-eta0)
    k = I.of(max(k0.hi,k1.hi))
    higher = 2*k*k*r
    # L=78125/108<724 and log(X)>25 log2>50/3 give n<=44.
    H = 1/(1-44*eta0)  # exp(44 eta0) <= (1-44 eta0)^(-1)
    cns0 = 2*b+1+2*d+4*f
    dc = r*(((1-b)+(b-d)*r)/((1-q)*h)+2*(9-cns0)/(Z*h)+ez+repair_per_q)
    deltaL = H/(1-eta0)*(gamma*(s1-s0*tau)/h+dc)
    deltaR = H/(1-eta0)*(gamma*(s1-s0/tau)/h+dc)
    average = (deltaL+deltaR)/2
    # A new use of the centered difference audit: reconstruct the pure
    # raw kernel from the old centered kernel and its leading difference.
    # This is far smaller than the direct section's generic 144q collision
    # allowance.  It absorbs every common-remainder increment uniformly.
    pure = local(X)
    new_centered_remainder = oldrem+pure['centered_difference_residual_over_q']
    old_generic_remainder_lower = 2*cns0+144+(b-d)
    frame_increment_upper = ((1-b)+(b-d)*r)/((1-q)*h)
    common_surplus = (old_generic_remainder_lower-new_centered_remainder
                      -frame_increment_upper-pure['repair_over_q'])
    less(100,common_surplus)
    improvedL = H/(1-eta0)*gamma*(s1-s0*tau)/h
    improvedR = H/(1-eta0)*gamma*(s1-s0/tau)/h
    improved_average = (improvedL+improvedR)/2
    less(improved_average,'0.3705693')
    # Reserve 100 units of the common-remainder surplus to absorb the
    # entire normalization/density increase, uniformly down to q=0.
    # sqrt(1+t)-1<=t/2, H<=1/(1-44 eta0), and q<=r^2 give this gate.
    normalization_increment_per_q = (((1+2*r)/(2*(1-2*q))+14)/h
                                     +45*eta0/q)
    less(r*normalization_increment_per_q,100)
    constantL,constantR = s1-s0*tau,s1-s0/tau
    less(constantL,1)
    less(constantR,1)
    constant_average = (constantL+constantR)/2
    less(constant_average,'0.370568272')
    less(0,s1-s0*tau)
    less(0,s1-s0/tau)
    less(rho,1)
    less(2*sup_over_q*q,1)
    less(k*r,1)
    less(higher,2)
    less(2,s0*tau)
    less(H,'1.000003')
    less(average,'0.372226')
    return dict(X=X,tau_old=tau,s0=s0,s1=s1,rho_new=rho,
                repair_multiplier_error=2*sup_over_q*q,
                higher_support_coefficient=higher,density_transport=H,
                delta_left=deltaL,delta_right=deltaR,delta_average=average,
                assigned_increment=I.of('0.372226'),
                improved_new_centered_remainder=new_centered_remainder,
                common_remainder_surplus=common_surplus,
                improved_delta_left=improvedL,improved_delta_right=improvedR,
                improved_delta_average=improved_average,
                normalization_absorption_gate=r*normalization_increment_per_q,
                constant_delta_left=constantL,constant_delta_right=constantR,
                constant_delta_average=constant_average,
                improved_assigned_increment=I.of('0.370568272'))


def run():
    coarse,endpoint = local(2**24),local(39903170)
    less(coarse['symmetric_over_q'],11)
    less(coarse['skew_remainder_over_q'],17)
    less(endpoint['old_actual_over_r'],'1.007')
    less(endpoint['leading_actual_over_r'],'1.4142142')
    less(endpoint['new_actual_over_r'],'2.427')
    rstar = F(1,6316)
    assert rstar*rstar > F(1,39903170)
    old_s,old_a = F('0.3063642'),F('0.9720707')
    zs = tuple(map(F,('0.1786814','0.2409463','0.0622649')))
    za = tuple(map(F,('0.1786814','0.7590537','0.5803723')))
    assert old_s*old_s < sum(x*x for x in zs)
    assert old_a*old_a < sum(x*x for x in za)
    less(11*rstar,F('0.00569')*old_s)
    less(F('1.4142142')+17*rstar,F('1.458')*old_a)
    less(17*rstar,F('0.001901')*F('1.458')*old_a)
    less((1+endpoint['eta0']).sqrt(),'1.000001')
    # Stronger middle-threshold ratios.  Round upward on a 10**10 grid.
    def cap(x,den=10**10):
        value = I.of(x).hi
        return F(-((-value.numerator*den)//value.denominator),den)
    tight_s = cap(endpoint['symmetric_over_q'],10**6)
    tight_a = cap(endpoint['tight_skew_remainder_over_q'],10**6)
    tight_lead = cap(endpoint['tight_leading_actual_over_r'],10**8)
    ratios = dict(symmetric_cap=tight_s,skew_remainder_cap=tight_a,
                  leading_cap=tight_lead)
    ratios['symmetric_ratio'] = cap(I.of(tight_s)*rstar/old_s)
    ratios['skew_ratio'] = cap((I.of(tight_lead)+tight_a*rstar)/old_a)
    ratios['relative_remainder_at_1_458'] = cap(I.of(tight_a)*rstar/(F('1.458')*old_a))
    ratios['relative_remainder_at_new_skew'] = cap(I.of(tight_a)*rstar/(ratios['skew_ratio']*old_a))
    higher = F('1.007')**2+F('2.427')**2
    assert higher==F('6.904378') and higher<11
    result = dict(status='PASS_RECONSTRUCTED_LOCAL_AND_MATCHING_GATES',
                  collision_rows=collision_table(),
                  prime_threshold=coarse,middle_threshold=endpoint,
                  multiprime_coefficient=higher,
                  assigned_ratios=dict(symmetric='0.00569',skew='1.458',
                                       skew_remainder='0.001901'),
                  strengthened_middle_ratios=ratios,
                  matching=matching(),
                  scope='Numerical gates plus the proofs in AUDIT.md; does not independently audit every inherited manuscript premise.')
    result['script_sha256'] = sha256(Path(__file__).read_bytes()).hexdigest()
    out = Path(__file__).with_suffix('.json')
    out.write_text(json.dumps(serial(result),indent=2)+'\n')
    print(json.dumps(serial({k:v for k,v in result.items() if k!='collision_rows'}),indent=2))


if __name__=='__main__':
    run()
