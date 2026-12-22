"""Certified integer search by checking signs of interval derivatives."""

def need(condition, message):
    if not condition:
        raise ValueError(message)


def best_integer(evaluate):
    """Bracket the unique continuous minimizer using rigorous derivative signs."""
    lower, upper = 2, 1000000
    _, d = evaluate(lower)
    if d.lo >= 0:
        return dict(best=lower, bracket=[lower], candidates={str(lower):evaluate(lower)[0].record()},
                    derivatives={str(lower):d.record()})
    need(d.hi < 0, 'Cannot determine derivative at the domain endpoint.')
    while evaluate(upper)[1].hi < 0:
        lower, upper = upper, 2*upper
    need(evaluate(upper)[1].lo > 0, 'Cannot determine upper derivative sign.')
    while upper-lower > 1:
        middle = (lower+upper)//2
        _, d = evaluate(middle)
        if d.hi < 0:
            lower = middle
        elif d.lo > 0:
            upper = middle
        else:
            raise ValueError('Derivative interval overlaps zero; increase arithmetic precision.')
    vl, dl = evaluate(lower)
    vu, du = evaluate(upper)
    need(dl.hi < 0 < du.lo, 'Derivative bracket is not certified.')
    if vl.hi < vu.lo:
        best = lower
    elif vu.hi < vl.lo:
        best = upper
    else:
        raise ValueError('Integer comparison is unresolved at this precision.')
    return dict(best=best, bracket=[lower,upper], candidates={str(lower):vl.record(), str(upper):vu.record()},
                derivatives={str(lower):dl.record(), str(upper):du.record()})
