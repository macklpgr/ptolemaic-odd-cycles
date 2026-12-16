"""Independent interval check for m >= 8. See intervals.md for its inequalities.

A box is a tuple of four closed rational intervals for x,u,y,r, in that order.
The subscripts lo and hi denote rigorous one-sided bounds. There is no tolerance.
"""
from collections import Counter
from fractions import Fraction as Q


def high_s():
    bounds = []
    for j in range(8, 20):
        l, h = Q(j, 20), Q(j + 1, 20)
        upper = ((2 + Q(8, 63) + 8/(49*l))/(3 + 28*(1-h))
                 + Q(8, 63) + 2*(1-l)/(7*l)
                 + (1-l)/4 * (1 + h/(1 - h/2 - (1-l)/7)))
        if upper >= 1:
            raise ArithmeticError((l, h, upper))
        bounds.append(upper)
    print('s >= 2/5: 12 intervals, largest upper bound', max(bounds))


def exclude(box):
    (xl, xh), (ul, uh), (yl, yh), (rl, rh) = box
    gl, gh = 1-xh, 1-xl
    a_lo = (xl*ul + gl*yl)/(1+xh)
    cap = (1-xl*xl)/(3*(2+xl))
    if a_lo > cap:
        return 'block average'
    a_hi = min((xh*uh + gh*yh)/(1+xl), cap)
    c_lo = xl*(1+xl)/(4+5*xl)
    c_hi = xh*(1+xh)/(4+5*xh)
    eta_lo = a_lo/gh + gl*yl + c_lo
    eta_hi = a_hi/gl + gh*yh + c_hi
    lam_hi = a_hi*(1+xh)/gl**2

    # s = r xu/(xu + gamma y) is increasing in xu and decreasing in gamma y.
    # Every box in the tree has strictly positive upper endpoints xh and uh.
    s_hi = min(Q(2, 5), rh*xh*uh/(xh*uh + gl*yl))
    p_hi = gh*s_hi
    lhs_lo = 1 - xh*uh/(1-xh*xh) + (1+xl-1/(1+xl))*yl - c_hi
    rhs_hi = 2*uh + p_hi + lam_hi*max(0, 1-eta_lo-a_lo-yl)
    if rhs_hi < lhs_lo:
        return 'transfer'

    b_hi, b_lo = (1-rl)*uh/2, (1-rh)*ul/2
    t_lo, t_hi = ul/(1-xl*xl), uh/(1-xh*xh)
    if 2*t_lo > 1 + b_hi/2:
        return 'short path'
    d_lo = 1-(p_hi+b_hi)/2
    if d_lo <= 0 or 2*t_hi < b_lo:
        raise ArithmeticError('invalid division bound')
    factor_lo = max(0, 1-(2*t_hi-b_lo)/d_lo)
    lower = t_lo - b_hi/2*(1+p_hi/d_lo) + max(0, a_lo/gh-p_hi/2)*factor_lo
    if lower > eta_hi:
        return 'Ptolemy'
    return None


def low_s():
    box = ((Q(0), Q(1, 8)), (Q(0), Q(4, 7)), (Q(0), Q(1, 4)), (Q(0), Q(1)))
    stack = [(box, 0)]
    counts = Counter()
    depth = 0
    while stack:
        box, h = stack.pop()
        why = exclude(box)
        if why:
            counts[why] += 1
            depth = max(h, depth)
            continue
        if h >= 40:
            raise ArithmeticError(('unresolved', box))
        j = max(range(4), key=lambda i: (box[i][1]-box[i][0])*(6, 5, 10, 1)[i])
        l, r = box[j]
        mid = (l+r)/2
        for pair in ((l, mid), (mid, r)):
            stack.append((box[:j] + (pair,) + box[j+1:], h+1))
    print('s <= 2/5: depth', depth, 'leaves', sum(counts.values()), dict(counts))


if __name__ == '__main__':
    high_s()
    low_s()
