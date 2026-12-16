"""Exact polynomial check for the strengthened cross bound, all m >= 3.

The formula, degree bounds and treatment of endpoints appear in Section 5.
"""
from fractions import Fraction as Q


def cleared(q, r, z):
    m = 3 + q
    x = Q(1, m)
    s = Q(r, 1+r)
    gamma = 1-x
    k = s*gamma
    h = Q(m+1, 3*(2*m+1))*Q(z, 1+z)
    c = Q(m+1, m*(4*m+5))
    lam = (1+x)*h/gamma
    w = (Q(1, 3)-x)*s
    a = Q(1, 4)+k/2
    A = 1+x-2*h-a*(1-w*s)
    C = c+(1-x-x*x+2*x*h)*h-a*(1-w)*(m+1)*h*k
    D = 2+x*(1+x)/gamma + x*lam*(1+1/gamma)
    E = 1-c+x*(2+x)*h-lam*(1-c-(4-x*x)*h)
    F = A*(E-k-(m+1)*h*k/2) - (D-Q(1, 2))*C
    return 216*m**4*(m-1)**2*(2*m+1)**3*(4*m+5)*(1+r)**7*(1+z)**3*F


def monomials(values):
    """Convert P(0),...,P(d) into ordinary monomial coefficients.

    The Newton forward difference expansion is sum_i Delta^i P(0) binom(X,i).
    """
    row = list(values)
    out = [Q(0)]*len(row)
    basis = [Q(1)]
    for i in range(len(row)):
        for j, entry in enumerate(basis):
            out[j] += row[0]*entry
        row = [b-a for a, b in zip(row, row[1:])]
        # binom(X,i+1) = (X-i) binom(X,i)/(i+1).
        basis = [(a-i*b)/(i+1) for a, b in zip([Q(0)]+basis, basis+[Q(0)])]
    return out


def coefficients():
    # Interpolate exactly on Cartesian grids, one variable at a time.
    by_z = [[monomials(cleared(i, j, k) for k in range(4))
             for j in range(8)] for i in range(12)]
    by_r = [[monomials(by_z[i][j][k] for j in range(8))
             for k in range(4)] for i in range(12)]
    return {(i, j, k): a
            for j in range(8) for k in range(4)
            for i, a in enumerate(monomials(by_r[n][k][j] for n in range(12)))}


def verify():
    table = coefficients()
    if not all(c.denominator == 1 and c >= 0 for c in table.values()):
        raise ArithmeticError('expected nonnegative integer coefficients')
    corners = [table[0, j, k] for j in (0, 7) for k in (0, 3)]
    if min(corners) <= 0:
        raise ArithmeticError('strict positivity is not certified on every face')
    # Recreate every minimum and degree in the table on page 6.
    minima = [
        [5184, 27648, 61056, 72576, 50112, 19584, 3456, 2160],
        [10656, 51264, 1008, 4704, 8640, 7776, 3408, 576],
        [6720, 192, 3168, 12288, 21120, 18432, 7968, 1344],
        [992, 192, 2160, 7584, 12480, 10656, 4560, 768],
    ]
    degrees = [[10]*7+[8], [10]*2+[11]*6, [10]+[11]*7, [10]+[11]*7]
    for k in range(4):
        for j in range(8):
            col = [table[i, j, k] for i in range(12)]
            deg = max(i for i, value in enumerate(col) if value)
            if deg != degrees[k][j] or min(col[:deg+1]) != minima[k][j]:
                raise ArithmeticError(('incorrect table entry', k, j))
    if corners != [338063544, 75565656, 8668296, 101139624]:
        raise ArithmeticError('incorrect corner values')
    # Additional consistency tests outside the interpolation grid.
    for q, r, z in [(12, 8, 4), (19, 13, 7), (23, 19, 11)]:
        value = sum(c*q**i*r**j*z**k for (i, j, k), c in table.items())
        if value != cleared(q, r, z):
            raise ArithmeticError('inconsistent reconstruction')
    print(sum(c > 0 for c in table.values()), 'positive coefficients,',
          sum(c == 0 for c in table.values()), 'zero')
    print('constant-in-q corners:', [int(c) for c in corners])


if __name__ == '__main__':
    verify()
