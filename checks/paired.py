"""Finite checks for the sharp small-deficit bound. Python 3, integers only."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O")


def metric(m, x, y, stems):
    """Four sites with arms x,y in millionths, then one pendant per label."""
    q = 10**6
    h, u, v, w = q*q, x*q, y*q, (x+y)*q-2*x*y
    t = ((0, h-u, h, h-v), (h-u, 0, u, w), (h, u, 0, v), (h-v, w, v, 0))
    for i, j, k, l in product(range(4), repeat=4):
        assert t[i][j] <= t[i][k]+t[k][j]
        assert t[i][j]*t[k][l] <= t[i][k]*t[j][l]+t[i][l]*t[j][k]
    # In Ptolemy, the quadratic stem terms cancel, and each linear
    # coefficient in the slack is a triangle slack of the base metric.
    labels = [0]*m+[1]+[2]*(m-1)+[3]
    return [[0 if i == j else t[a][b]+stems[i]+stems[j]
             for j, b in enumerate(labels)] for i, a in enumerate(labels)]


def check(m, d, symmetric):
    n, X = 2*m+1, m
    edge = [d[j][(j+1) % n] for j in range(n)]
    H, rem = divmod(sum(edge), 2)  # Divide distances by H for perimeter two.
    assert not rem
    delta = H*m*(m+1)-sum(d[i][j] for i, j in combinations(range(n), 2))
    assert 0 <= 10**5*delta <= H

    def arc(start, end):
        return [(start+j) % n for j in range((end-start) % n)]

    def length(path):
        return sum(edge[j] for j in path)

    paths = [arc(j, j+m) for j in range(n)]
    save = [length(p)-d[j][(j+m) % n] for j, p in enumerate(paths)]
    assert min(save) >= 0
    e = save[X]
    eps = delta-e
    assert sum(save)-e <= eps
    A, B = list(range(m)), list(range(m+1, n-1))
    a, b = (block[len(block)//2] for block in (A, B))
    r, s = sorted((d[X][b], d[-1][b]))
    starts, W = set(), 0
    for i in range(1, m//2+1):
        lo, hi = i-1, m-i  # A_i and A_{m+1-i}
        U = length(arc(lo, hi))+length(arc(m+i, 2*m-i))
        W += U
        gaps = 0
        for j, k, stop in ((lo, hi, 2*m-i), (m+i, n-i, hi)):
            assert {j, k}.isdisjoint(starts | {X}) and j != k
            starts.update((j, k))
            overlap = set(paths[j]) & set(paths[k])
            gap = set(range(n))-set(paths[j])-set(paths[k])
            assert gap == set(arc(stop, j))
            assert len(overlap) == 2*i-1 and len(gap) == 2*i
            L, C = length(overlap), length(gap)
            gaps += C
            assert 2*L*(H-C) <= H*(save[j]+save[k])
            if i > 1:
                assert L >= H-12*delta
            elif 4*s <= H:
                assert 100*L >= 49*H
                assert 2*C <= 2*H+eps
        assert gaps+U == 2*H
        assert i != 1 or U <= 11*delta
    assert len(starts) == 4*(m//2) and sum(save[j] for j in starts) <= eps
    movement = sum(d[a][j] for j in A)+sum(d[b][j] for j in B)
    assert movement <= W <= 12*delta
    if 4*s <= H:
        assert W <= 2*eps and d[a][b] >= H-4*eps
        assert 2*r*s <= H*e+16*eps*s
    else:
        assert r <= 26*delta

    # Minimise independently over every cyclic shift and original centre.
    best = [min(sum(row[t] for t in path) for row in d) for path in paths]
    cost = min(best[j]+best[(j+m) % n] for j in range(n))
    assert cost <= movement+r and 2*(movement+r)**2 <= H*delta
    if delta:
        assert (2*cost*cost == H*delta) == symmetric


def main():
    count = 0
    for m in range(2, 34):
        n = 2*m+1
        patterns = [[0]*n, [(j*j+3*j+1) % 7 for j in range(n)]]
        if m <= 3:
            patterns = list(product(range(2), repeat=n))
        for x, y in [(0, 0), (0, 400000), (1000, 1000), (4, 400000), (4, 3)]:
            for stems in patterns:
                check(m, metric(m, x, y, stems), x == y and not any(stems))
                count += 1
        check(m, metric(m, 2000, 2500, [0]*n), False)  # delta = 10^-5
        count += 1
    print(count, "paired-path and exact displacement checks passed")


if __name__ == "__main__":
    main()
