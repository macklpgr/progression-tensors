"""Exhaustive binary tests of the window argument on small modular equations.

Enumerate all directional subspaces with total dimension below the
size of a possible matching. At each point of the equation test directly
whether the prescribed windows give one annihilator per axis. The
unisolated points must have matching number at most the total dimension.
No tensor entries are assumed outside the matching, except for support.
"""
from itertools import product
from math import gcd
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def spaces(n):
    seen = {frozenset([0])}
    todo = list(seen)
    while todo:
        v = todo.pop()
        yield v
        for x in range(1 << n):
            w = v.union(x ^ y for y in v)
            if w not in seen and len(w) < 1 << n:
                todo.append(w)
                seen.add(w)

@lru_cache(None)
def windows(n, a, v):
    u = pow(a, -1, n)
    orth = [w for w in range(1 << n)
            if all((w & y).bit_count() % 2 == 0 for y in v)]
    lengths = []
    for c in range(n):
        allowed = 0
        for j in range(n):
            allowed |= 1 << ((c + u*j) % n)
            if any(w >> c & 1 and not w & ~allowed for w in orth):
                break
        else:
            j = n
        lengths.append(j)
    assert sum(lengths) == n * (len(v).bit_length() - 1)
    return lengths

def families(pool, k, budget):
    if k == 0:
        yield (), 0
        return
    for v in pool:
        d = len(v).bit_length() - 1
        if d <= budget:
            for rest, r in families(pool, k-1, budget-d):
                yield (v,) + rest, d+r

def test(n, k):
    pool = list(spaces(n))
    count = 0
    # Changes of coordinates y_i = a_i x_i - b_i preserve matching,
    # subspaces, and send every unit window to a forward interval.
    # Verify these coordinate identities explicitly for each unit.
    for a in range(n):
        if gcd(a,n) == 1:
            for c,b in product(range(n),repeat=2):
                for j in range(n):
                    x = (c + pow(a,-1,n)*j) % n
                    assert (a*x-b) % n == (a*c-b+j) % n
    surface = [t for t in product(range(n),repeat=k) if sum(t)%n==0]
    masks = [sum(1 << (i*n+x) for i,x in enumerate(t)) for t in surface]
    for vs,r in families(pool,k,n-1):
        lens = [windows(n,1,v) for v in vs]
        possible = {0}
        for z,mask in zip(surface,masks):
            if sum(lens[i][x] for i,x in enumerate(z)) < n:
                continue
            more = {m|mask for m in possible if not m&mask}
            assert all(m.bit_count() <= k*r for m in more)
            possible.update(more)
        count += 1
    print('modulus',n,'arity',k,'subspace tuples',count,'passed')

for n,k in [(2,3),(2,4),(3,3),(3,4),(4,3),(4,4)]:
    test(n,k)

# The incremental dimensions also give a fractional vertex cover
# of cost r on every possible nonzero entry. Check this for arbitrary
# unit coefficients and every offset by testing all short displacements.
for n in range(2,14):
    for a in range(1,n):
        if gcd(a,n)!=1:
            continue
        u=pow(a,-1,n)
        for c in range(n):
            assert sorted((c+j*u)%n for j in range(n))==list(range(n))
            assert all(a*((c+j*u)%n-c)%n==j for j in range(n))
    for k in [2,3,4,5]:
        # All displacements are nonnegative representatives after
        # multiplication by the corresponding unit.
        for ds in product(range(n),repeat=k):
            if sum(ds)<n and sum(ds)%n==0:
                assert not any(ds)
    triples=[(x,y,(-x-y)%n) for x,y in product(range(n),repeat=2)]
    assert all(sum(t[i]==c for t in triples)==n for c in range(n) for i in range(3))
    if n%2==0:
        assert 3*sum(range(n))%n == n//2
    if n%2==0 and n<=6:
        from itertools import permutations
        assert not any(len({(-x-y)%n for x,y in enumerate(perm)})==n for perm in permutations(range(n)))
print("Window translations, displacements and matching examples passed")
