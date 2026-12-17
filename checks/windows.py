"""Independent exact checks for the two Ptolemaic cycle results. Python 3, stdlib.

No release code is imported. Distances use a common integer unit. For the
first test we check *every* tied minimum window. If all three laws are
non-improving and the base law is stationary, the displayed equality
pattern is necessary. The second test optimises over every legal rotation
and pair of original centres using independent running sums.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

if not __debug__:
    raise RuntimeError("Assertions are required")

counts = Counter()
def possible_table(k, heights):
    edges = list(combinations(range(k), 2))
    tri = list(combinations(range(k), 3))
    quad = list(combinations(range(k), 4))
    d = [[0]*k for _ in range(k)]
    for values in product(heights, repeat=len(edges)):
        for (a, b), v in zip(edges, values):
            d[a][b] = d[b][a] = v
        for a, b, c in tri:
            x, y, z = d[a][b], d[a][c], d[b][c]
            if 2*max(x,y,z) > x+y+z:
                break
        else:
            for a, b, c, e in quad:
                x, y, z = d[a][b]*d[c][e], d[a][c]*d[b][e], d[a][e]*d[b][c]
                if 2*max(x,y,z) > x+y+z:
                    break
            else:
                yield d

def lift(d, labels):
    return [[d[a][b] for b in labels] for a in labels]

def test_laws(d):
    n = len(d)
    m = (n-1)//2
    pairs = list(combinations(range(n), 2))
    D = sum(d[a][b] for a,b in pairs)
    S = sum(row[i-1] for i,row in enumerate(d))
    E = D-S
    if not S:
        assert not D
        return
    counts['lists'] += 1
    spans = [[(i+j)%n for j in range(n)] for i in range(n)]
    sums = [sum(d[a][b] for a,b in combinations(v[1:m+1], 2)) for v in spans]
    minimum = min(sums)
    if sums.count(minimum)>1:
        counts['ties'] += 1
    uniform = (m-1)*(2*m+3)**2*D - (m+1)*n*n*E
    for idx, (v, inside) in enumerate(zip(spans,sums)):
        if inside!=minimum:
            continue
        counts['windows'] += 1
        # Order i, A, j, B. The paper scales the perimeter to two.
        num = 2*(m+1)*inside
        den = S*m*(m-1)**2
        assert 0 <= num < den and 5*num <= 3*den
        unit = den*m*(m-1)
        def gain(r):
            weights = [unit]+[((m+1)*den-r)*(m-1)]*m+[unit]+[(m*den+r)*m]*(m-1)
            w = weights[-idx:]+weights[:-idx]
            assert sum(w) == unit*(2*m+3)
            value = sum(w[a]*w[b]*d[a][b] for a,b in pairs)
            return (m-1)*value-(m+1)*E*unit**2, w

        base, w = gain(0)
        moved = gain(num)[0] if num else base
        best = max(base,moved,uniform)
        assert best >= 0 and (best > 0 or not inside), d
        if uniform < 0 and base < 0 and moved > 0:
            counts['transfer_needed'] += 1
        if best:
            continue
        assert base == 0
        assert all(d[a][b]==0 for a,b in combinations(v[m+2:], 2))
        scores = {sum(w[a]*row[a] for a in range(n)) for row in d}
        i, j, a, b = v[0], v[m+1], v[1], v[-1]
        L, H = d[i][j], d[a][b]
        displayed = (L>0 and (m+1)*H == n*L and
                     (d[i][a],d[j][a],d[i][b],d[j][b]) in
                     [(L,H,L,0), (H,L,0,L)])
        assert displayed == (len(scores)==1), d
        counts['stationary' if displayed else 'improvable'] += 1

def words(n,k):
    # Restricted growth strings give all site assignments up to renaming.
    def grow(s,used):
        if len(s)==n:
            if used==k:
                yield s
            return
        for i in range(min(used+1,k)):
            yield from grow(s+(i,), max(used,i+1))
    for word in grow((0,),1):
        if all(word <= v[i:]+v[:i] for v in [word,word[::-1]] for i in range(n)):
            yield word

def grid():
    # For n=5 cover all Ptolemaic pseudometrics with entries 0..3
    # up to dihedral symmetry. For 7 and 9 use all 1..3 tables on <=4
    # sites and one representative of each dihedral orbit of words.
    for n in (5,7,9):
        start = counts['lists']
        for k in range(2,min(n,4 if n>5 else 5)+1):
            lists = list(words(n,k))
            for d in possible_table(k,range(1,4)):
                for w in lists:
                    test_laws(lift(d,w))
        print(f"n={n}, {counts['lists']-start} small integer lists")
    for m in (2,3,4,7,8,12,16,17,32):
        n = 2*m+1
        t = (0,)*m+(1,)*m+(2,)
        for shift in (0,1,m,n-1):
            test_laws(lift([[0,n,m+1],[n,0,m+1],[m+1,m+1,0]], t[shift:]+t[:shift]))

def near(d, exact1=False, exact0=False):
    n = len(d)
    m = (n-1)//2
    D = sum(map(sum,d))//2
    S = sum(row[i-1] for i,row in enumerate(d))
    deficit = m*(m+1)*S - 2*D
    if 10**5 * deficit > S:
        return
    assert 0<=deficit
    counts['small_deficit'] += 1
    counts['endpoint'] += (10**5*deficit==S)
    def best(length):
        costs = [S*n]*n
        for row in d:
            cost = sum(row[:length])
            for i in range(n):
                costs[i] = min(costs[i],cost)
                cost += row[(i+length)%n]-row[i]
        return costs
    p, q = best(m), best(m+1)
    T1 = min(p[i]+p[(i+m)%n] for i in range(n))
    T0 = min(p[i]+q[(i+m)%n] for i in range(n))
    assert 8*T1**2<=deficit*S and 4*T0<=S+136*deficit
    if deficit:
        assert (8*T1**2==deficit*S) == exact1, (m,T1,S,deficit,exact1)
    if exact0:
        assert 4*T0==S+2*deficit

def stress():
    rng = Random(443903)
    Q = 10**9
    H = Q*Q
    # Start with four sites a,X,b,Y and lift individual labels by tree
    # branches. Use a shorter X-Y chord than in the paper as well as the
    # Ptolemy-saturated value. All four-point products obey the triangle
    # test, including when an arm is zero.
    for m in (2,3,4,5,6,7,8,9,14,15,16,17,23,24,25,31,32,33,63,64,65,127):
        n = 2*m+1
        w = [0]*m+[1]+[2]*(m-1)+[3]
        z = isqrt(Q*Q//200000)
        for a,b in ((0,0),(0,Q//2),(1,1),(z,z),(z-1,z),(Q//2,Q//100000),
                    (Q//4-1,2),(Q//4,2),(Q//4+1,2),(2*Q//1000,25*Q//10000),
                    (Q//2,Q//100000-1),(1, Q//2)):
            for extra in {0,min(10**9, 2*(min(a,b)*Q-a*b))}:
                f = (a+b)*Q-2*a*b-extra
                A,B=a*Q,b*Q
                d = [[0,H-A,H,H-B],[H-A,0,A,f],[H,A,0,B],[H-B,f,B,0]]
                for i,j,k,l in permutations(range(4)):
                    assert d[i][j] <= d[i][k]+d[k][j]
                    assert d[i][j]*d[k][l] <= d[i][k]*d[j][l]+d[i][l]*d[j][k]
                expanded = lift(d,w)
                near(expanded, exact1=a==b and not extra, exact0=(a==Q//2 and not extra))
                # The metric on the expanded list is a tree extension.
                # In Ptolemy every linear term in the branch lengths
                # has a triangle slack as coefficient.
                for pattern in (1,2):
                    limit = max(1,10**11//(m*m*n))
                    branches = [rng.randrange(limit+1) for _ in range(n)]
                    if pattern==1:
                        branches = [0]*n
                        branches[rng.randrange(n)] = limit
                    amended = [[x+branches[i]+branches[j] if i!=j else 0
                                for j,x in enumerate(row)] for i,row in enumerate(expanded)]
                    near(amended)
    print("small-deficit and threshold tests complete")

def split_triangles():
    # Integer distances 8m-8,8m+10,16m. Interpolate two distinct points
    # along edges with barycentric weights 1/q and 2/q. Check every
    # triangle and opposite product explicitly, then use these five sites
    # to force the *transferred* law to be the only successful test.
    for m in (2,3,4,5,6,7,8,10,12,16,20,32,64):
        x,u,t = 16*m,8*m-8,8*m+10
        triangle = [[0,u,t],[u,0,x],[t,x,0]]
        q = 10**6
        weights = [(q,0,0),(0,q,0),(0,q-1,1),(0,0,q),(2,0,q-2)]
        table = [[sum(triangle[i][j]*a[i]*b[j] for i in range(3) for j in range(3))
                  if a!=b else 0 for b in weights] for a in weights]
        for i,j,k,l in permutations(range(5),4):
            assert table[i][j] <= table[i][k]+table[k][j]
            assert table[i][j]*table[k][l] <= table[i][k]*table[j][l]+table[i][l]*table[j][k]
        previous = counts['transfer_needed']
        test_laws(lift(table,[0]+[1]*(m-1)+[2,3]+[4]*(m-1)))
        assert counts['transfer_needed'] == previous+1
    print("all selected five-site examples require transfer among the three tests")

if __name__=='__main__':
    split_triangles()
    grid()
    stress()
    print(dict(counts))
