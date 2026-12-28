#!/usr/bin/env python3
"""Exact enumeration behind the note on the L_p John ellipsoid inequality.

A centrally symmetric 2-level polytope K in R^n is linearly equivalent to conv(W) with
W = -W inside {-1,1}^n (use n independent facet normals as coordinates).  For such K write
  a_i  : vertices of the polar K*  (K = {x : <x,a_i> <= 1}),   alpha_i : cone-volume fractions of K
  w_j  : vertices of K             (K* = {y : <y,w_j> <= 1}),  beta_j  : cone-volume fractions of K*
  M = sum alpha_i a_i a_i^T,  N = sum beta_j w_j w_j^T.
Equality in the lower LYZ bound for 0 < p < infinity  <=>  K is 2-level and n M N = I.
This script lists all such K for n <= 5 up to linear maps, tests n M N = I exactly, tests whether
K is a Hanner polytope, and prints the volume product relative to 4^n/n!.
Everything is exact (integers and Fractions); no third-party packages.
"""
import itertools, sys
from fractions import Fraction as Q
from math import factorial

def rank_basis(vs, n):
    rows, basis = [], []
    for v in vs:
        r = [Q(x) for x in v]
        for (p, b) in rows:
            if r[p]:
                c = r[p]; r = [x - c*y for x, y in zip(r, b)]
        p = next((i for i, x in enumerate(r) if x), None)
        if p is None: continue
        c = r[p]; r = [x/c for x in r]
        rows.append((p, r)); basis.append(v)
        if len(basis) == n: break
    return basis

def det(m):
    m = [[Q(x) for x in r] for r in m]; n = len(m); d = Q(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i]), None)
        if p is None: return Q(0)
        if p != i: m[i], m[p] = m[p], m[i]; d = -d
        d *= m[i][i]
        for r in range(i+1, n):
            if m[r][i]:
                c = m[r][i]/m[i][i]; m[r] = [x - c*y for x, y in zip(m[r], m[i])]
    return d

def inv(m):
    n = len(m); a = [[Q(x) for x in r] + [Q(i == j) for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        p = next(r for r in range(i, n) if a[r][i]); a[i], a[p] = a[p], a[i]
        c = a[i][i]; a[i] = [x/c for x in a[i]]
        for r in range(n):
            if r != i and a[r][i]:
                c = a[r][i]; a[r] = [x - c*y for x, y in zip(a[r], a[i])]
    return [r[n:] for r in a]

def dot(a, b): return sum(x*y for x, y in zip(a, b))

def orth(W, n):
    """All a with <a,w> in {-1,1} for every w in W (W spanning)."""
    B = rank_basis(W, n)
    if len(B) < n: return None
    Bi = inv(B); out = []
    for s in itertools.product((1, -1), repeat=n):
        a = tuple(sum(Bi[i][j]*s[j] for j in range(n)) for i in range(n))
        if all(abs(dot(a, w)) == 1 for w in W): out.append(a)
    return out

def rank(vs, n): return len(rank_basis(vs, n))

def is_dual_pair(W, A, n):
    """Is conv(A) the whole polar of conv(W)?  Checked by walking over ridges: every facet of
    conv(W) must have its normal in A.  Returns facet vertex sets (index sets) or None."""
    fac = []
    for a in A:
        F = frozenset(i for i, w in enumerate(W) if dot(a, w) == 1)
        if rank([W[i] for i in F], n) == n: fac.append((a, F))
    if not fac: return None
    # Each ridge of a listed facet must lie in exactly two listed facets (closed pseudomanifold).
    for a, F in fac:
        for R in facets_of_face(F, W, n):
            if sum(1 for _, G in fac if R <= G) != 2: return None
    return fac

def facets_of_face(F, W, n):
    """Facets (vertex sets) of the polytope conv(W_F) lying in a hyperplane missing 0,
    found by brute force over supporting hyperplanes through 0 and n-1 vertices."""
    idx = sorted(F); res = set()
    for c in itertools.combinations(idx, n-1):
        if any(set(c) <= r for r in res): continue
        B = [W[i] for i in c]
        nv = normal(B, n)
        if nv is None: continue
        vals = {i: dot(nv, W[i]) for i in idx}
        if all(v >= 0 for v in vals.values()) or all(v <= 0 for v in vals.values()):
            res.add(frozenset(i for i in idx if vals[i] == 0))
    return res

def normal(B, n):
    """Generalised cross product of n-1 integer/rational vectors."""
    v = [(-1)**j * det([[r[k] for k in range(n) if k != j] for r in B]) for j in range(n)]
    return None if not any(v) else v

def cone_volumes(W, fac, n):
    """n!*volume of cone(0, facet) for every facet, by pulling triangulation."""
    F_all = [F for _, F in fac]
    memo = {}
    def tri(F, d):
        if d == 0: return [tuple(F)]
        if F in memo: return memo[F]
        v = min(F); subs = {F & G for G in F_all if F & G and not F <= G}
        subs = [S for S in subs if not any(S < T for T in subs)]
        out = [(v,)+s for S in subs if v not in S for s in tri(S, d-1)]
        memo[F] = out; return out
    return [sum(abs(det([W[i] for i in s])) for s in tri(F, n-1)) for F in F_all]

def second_moment(vecs, wts, n):
    tot = sum(wts)
    return [[sum(w*v[i]*v[j] for v, w in zip(vecs, wts))/tot for j in range(n)] for i in range(n)]

def is_hanner(W, A, n):
    """W, A complete dual vertex sets.  K = K1 x K2 splits the facet normals into two complementary
    subspaces; K* splits likewise for an l1 sum.  Recursive test."""
    if n == 1: return True
    for P, Pd in ((A, W), (W, A)):          # split P (up to sign) into complementary subspaces
        reps = []
        for a in P:
            if tuple(-x for x in a) not in reps: reps.append(a)
        parts = matroid_components(reps, n)
        if len(parts) > 1:
            for part in parts:
                B = rank_basis(part, n); d = len(B)
                Pp = [coords(B, v, n) for v in part]; Pp += [tuple(-x for x in v) for v in Pp]
                Dp = list({tuple(dot(b, w) for b in B) for w in Pd})
                if not is_hanner(Pp, Dp, d): return False
            return True
    return False

def coords(B, v, n):
    d = len(B); G = inv([[dot(x, y) for y in B] for x in B]); r = [dot(b, v) for b in B]
    return tuple(sum(G[i][j]*r[j] for j in range(d)) for i in range(d))

def matroid_components(vs, n):
    B = rank_basis(vs, n); par = list(range(len(B)))
    def f(x):
        while par[x] != x: x = par[x]
        return x
    cs = [coords(B, v, n) for v in vs]
    for c in cs:
        s = [i for i, x in enumerate(c) if x]
        for i in s[1:]: par[f(i)] = f(s[0])
    comp = {}
    for v, c in zip(vs, cs): comp.setdefault(f(next(i for i, x in enumerate(c) if x)), []).append(v)
    return list(comp.values())

def enumerate_classes(n):
    pts = [(1,)+t for t in itertools.product((1, -1), repeat=n-1)]     # one per antipodal pair
    index = {}
    for i, p in enumerate(pts): index[p] = i; index[tuple(-x for x in p)] = i
    m = len(pts); gens = []
    for k in range(n): gens.append([index[tuple(-x if i == k else x for i, x in enumerate(p))] for p in pts])
    for k in range(n-1):
        def sw(p, k=k): q = list(p); q[k], q[k+1] = q[k+1], q[k]; return tuple(q)
        gens.append([index[sw(p)] for p in pts])
    tabs = []
    for g in gens:                                       # table-driven action on masks
        lo = [0]*(1 << (m//2)); hi = [0]*(1 << (m - m//2))
        for x in range(len(lo)): lo[x] = sum(1 << g[i] for i in range(m//2) if x >> i & 1)
        for x in range(len(hi)): hi[x] = sum(1 << g[i + m//2] for i in range(m - m//2) if x >> i & 1)
        tabs.append((lo, hi))
    orb = {}; reps = []
    for s in range(1, 1 << m):
        if s in orb: continue
        orb[s] = len(reps); reps.append(s); st = [s]
        while st:
            x = st.pop()
            for lo, hi in tabs:
                y = lo[x & (len(lo)-1)] | hi[x >> (m//2)]
                if y not in orb: orb[y] = orb[s]; st.append(y)
    good = {}
    for o, s in enumerate(reps):
        W = [pts[i] for i in range(m) if s >> i & 1]; W += [tuple(-x for x in w) for w in W]
        A = orth(W, n)
        if not A: continue
        WW = orth(A, n)
        if WW is None or len(WW) != len(W): continue     # not Galois closed, so not 2-level
        fac = is_dual_pair(W, A, n)
        if fac is None or len(fac) != len(A): continue
        good[o] = (W, A, fac)
    # merge hyperoctahedral orbits that are linearly equivalent (other choices of facet basis)
    seen, classes = set(), []
    for o, (W, A, fac) in good.items():
        if o in seen: continue
        half = []
        for a in A:
            if tuple(-x for x in a) not in half: half.append(a)
        eq = set()
        for B in itertools.combinations(half, n):
            if det(B) == 0: continue
            mask = 0
            for w in W: mask |= 1 << index[tuple(int(dot(b, w)) for b in B)]
            eq.add(orb[mask])
        assert o in eq and all(e in good for e in eq)
        seen |= eq; classes.append((W, A, fac))
    return len(reps), len(good), classes

def analyse(n, W, A, fac):
    dfac = is_dual_pair([a for a in A], [tuple(w) for w in W], n)
    assert dfac is not None and len(dfac) == len(W)
    cv = cone_volumes(W, fac, n); cvd = cone_volumes(A, dfac, n)
    vol, vold = sum(cv)/factorial(n), sum(cvd)/factorial(n)
    M = second_moment([a for a, _ in fac], cv, n); N = second_moment([w for w, _ in dfac], cvd, n)
    MN = [[n*sum(M[i][k]*N[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    assert sum(MN[i][i] for i in range(n)) == n
    eq = all(MN[i][j] == (i == j) for i in range(n) for j in range(n))
    return vol*vold, vol*vold*factorial(n)/Q(4)**n, eq, det(MN)

if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 6):
        r, g, cl = enumerate_classes(n)
        print(f"n={n}: {r} orbits of symmetric subsets, {g} give 2-level polytopes, {len(cl)} linear classes")
        rows = []
        for W, A, fac in cl:
            prod, ratio, eq, d = analyse(n, W, A, fac)
            rows.append((not is_hanner(W, A, n), len(W), len(A), prod, ratio, eq, d))
        for h, v, f, prod, ratio, eq, d in sorted(rows):
            print(f"   {'Hanner    ' if not h else 'non-Hanner'} vertices={v:2d} facets={f:2d} |K||K*|={str(prod):>10} ratio to 4^n/n!={str(ratio):>9} equality(p<inf)={eq} det(nMN)={d}")
        print(f"   Hanner classes {sum(not r[0] for r in rows)}, equality classes {sum(r[5] for r in rows)}")
