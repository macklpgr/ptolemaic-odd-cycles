"""Deterministic rational tests on actual lists, including all lower examples.

These checks illustrate the proof. They do not replace the general argument.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

if not __debug__:
    raise RuntimeError("run this check without Python's -O option")


def metric(alpha, beta):
    """Four sites in the order a, X, b, Y."""
    r = alpha + beta - 2*alpha*beta
    table = [[0, 1-alpha, 1, 1-beta], [1-alpha, 0, alpha, r],
             [1, alpha, 0, beta], [1-beta, r, beta, 0]]
    for i, j, k in product(range(4), repeat=3):
        assert table[i][k] <= table[i][j]+table[j][k]
        for l in range(4):
            assert table[i][j]*table[k][l] <= (
                table[i][k]*table[j][l]+table[i][l]*table[j][k])
    return table


def law_check(m, labels, table):
    n = 2*m+1
    assert len(labels) == n
    S = sum(table[labels[i]][labels[i-1]] for i in range(n))
    assert S > 0
    dm = [[2*F(t)/S for t in row] for row in table]

    def d(i, j):
        return dm[labels[i]][labels[j]]

    def inside(indices):
        return sum((d(i, j) for i, j in combinations(indices, 2)), F(0))

    def block(i):
        return [(i+j) % n for j in range(m)]

    A = min(map(block, range(n)), key=inside)
    i, j = (A[0]-1) % n, (A[-1]+1) % n
    B = [(j+k) % n for k in range(1, m)]
    sides = [d(t, (t+1) % n) for t in range(n)]
    P = sum(sides[k] for k in [i]+A)
    T = 2-P
    p, b = P-d(i, j), T-d(i, j)
    a, y = inside(A)/m**2, inside(B)/(m-1)**2
    X = sum(d(k, v) for k in A for v in B)/(m*(m-1))
    G = sum(P-d(i, v)-d(j, v) for v in A)
    H = sum(T-d(i, v)-d(j, v) for v in B)
    D = inside(range(n))
    K = F((m-1)*(2*m+3)**2, 4*(m+1))
    h = inside(A)/(m*(m-1))
    u = (m+1)*a-(m-1)*y
    t = u+h/m
    lam = (m+1)*h/(m-1)
    assert D == m*(m-1)*X + m*m*a + (m-1)**2*y + 2*m-b-G-H
    assert h <= F(m+1, 3*(2*m+1))
    assert G >= m*p*h
    assert t == (inside(A)-inside(B))/(m-1)
    for end in (i, j):
        assert sum(d(end, v) for v in B)/(m-1) >= t
        assert sum(d(end, v) for v in A)/m <= 1-b/2-h
    # For arbitrary test lists t can be negative. Both end means are
    # nonnegative, so use their common nonnegative lower bound.
    tau = max(t, 0)
    assert d(i, j)*X <= (1-b/2-h)*(T-2*tau)+(P-p*h)*tau
    if m == 2:
        assert d(i, j)*X <= (1-b/2-h-max(0, t-p/2))*(T-2*t)+(P-p*h)*t

    def margin(move):
        w = [F(1)]*n
        for v in A:
            w[v] = (m+1-move)/m
        for v in B:
            w[v] = (m+move)/(m-1)
        assert min(w) >= 0 and sum(w) == 2*m+3
        weighted = sum(d(v, z)*w[v]*w[z] for v, z in combinations(range(n), 2))
        return (K*4*weighted/(2*m+3)**2-D+2)*(m+1)

    raw, new = margin(F(0)), margin(lam)
    assert raw == F(m+1, m)*G+H+2*b-u
    shift = X+2*y-2*u+b-lam*(X-a-y)
    assert new-raw == (m-1)*lam*(shift-p+G/m-H/(m-1))
    assert new >= 2*b-u+(m-1)*lam*shift
    best = max(raw, new, (K*4*D/n**2-D+2)*(m+1))
    assert best >= 0 and (h == 0 or best > 0)

    delta = m*(m+1)-D
    window = sides[:]
    for length in range(2, m+1):
        window = [w+sides[(v+length-1) % n] for v, w in enumerate(window)]
        assert delta >= (length**2//2)*(1-max(window))
    return best


def cost(labels, table, m, free):
    """Exact minimum over all rotations and choices of the two target sites."""
    def one(block):
        return min(sum(row[j] for j in block) for row in table)
    n = len(labels)
    rotations = (labels[k:]+labels[:k] for k in range(n))
    return min(one(L[:m])+one(L[m:n-free]) for L in rotations)


def sharpness(m):
    n = 2*m+1
    labels = [0]*m+[1]+[2]*(m-1)+[3]
    t = F(m-1, 4*m)
    for alpha, beta in [(t, t), (F(1, 1000), F(1, 1000)), (F(1, 2), F(1, 100000))]:
        d = metric(alpha, beta)
        D = sum(d[i][j] for i, j in combinations(labels, 2))
        assert m*(m+1)-D == 2*alpha*beta
        if alpha == t:
            rows = [sum(d[i][j] for j in labels) for i in labels]
            assert 2*m*m-D-(m-1)*min(rows) == -F((m-1)**2, 8*m)
        elif alpha == beta:
            assert cost(labels, d, m, 1) == alpha
        else:
            assert cost(labels, d, m, 0) == alpha+beta
    count = 2
    for r in range(1, (m-1)//2+1):
        labels = [0]*(m-r)+[1]*(m+1+r)
        assert m*(m+1)-labels.count(0)*labels.count(1) == r*(r+1)
        for free in (0, 1):
            assert cost(labels, [[0, 1], [1, 0]], m, free) == r
            count += 1
    return count


def main():
    rng = Random(325398)
    # A tied minimal window with negative t and coincident end labels.
    values = [0, 2, -9, 9]
    law_check(16, [0]*4+[1]*8+[0]*5+[2]*8+[3]*7+[0],
              [[abs(i-j) for i in values] for j in values])
    count = 1
    for m in [2, 3, 4, 5, 6, 7, 8, 9, 12, 23, 41]:
        n = 2*m+1
        for _ in range(10):
            values = [rng.randrange(100) for _ in range(6)]
            line = [[abs(i-j) for i in values] for j in values]
            law_check(m, [rng.randrange(6) for _ in range(n)], line)
            a, b = F(1, rng.randrange(2, 80)), F(1, rng.randrange(2, 80))
            law_check(m, [0]*(m-1)+[1]+[2]*(m-1)+[3, 3], metric(a, b))
            count += 2
        triangle = [[0, n, m+1], [n, 0, m+1], [m+1, m+1, 0]]
        assert law_check(m, [0]*m+[1]*m+[2], triangle) == 0
        count += 1
    optima = sum(sharpness(m) for m in range(2, 16))
    print(count, "law and overlap checks,", optima, "displacement minima verified.")


if __name__ == "__main__":
    main()
