#!/usr/bin/env python3
"""Volumes of the explicit examples in the L_p John ellipsoid note (exact arithmetic)."""
import itertools
from fractions import Fraction as Q
from math import factorial, comb, pi, sqrt
from lyz_equality_enumeration import is_dual_pair, cone_volumes, second_moment, dot, is_hanner, inv, det

def product(W, A, n):
    fac = is_dual_pair(W, A, n); dfac = is_dual_pair(A, W, n)
    assert fac and dfac and len(fac) == len(A) and len(dfac) == len(W)
    return Q(sum(cone_volumes(W, fac, n)))/factorial(n), Q(sum(cone_volumes(A, dfac, n)))/factorial(n)

# Example at p = infinity in dimension 4: |x_i| <= 1, |x_1+...+x_4| <= 2
W = [w for w in itertools.product((1, -1), repeat=4) if abs(sum(w)) <= 2]
A = [tuple(s*(i == j) for j in range(4)) for i in range(4) for s in (1, -1)] + [(Q(1, 2),)*4, (Q(-1, 2),)*4]
v, vd = product(W, A, 4)
print("n=4 example: |K| =", v, " |K*| =", vd, " product =", v*vd, " cube product =", Q(4**4, 24))
assert (v, vd) == (Q(44, 3), Q(3, 4))
V = [tuple(1 - 2*(i == j) for j in range(4)) for i in range(4)]
assert all(w in W for w in V) and all(dot(x, y) == 4*(x == y) for x in V for y in V)
print("   contains the orthogonal vectors", V, "of norm 2, and touches the unit ball at +-e_i")

# Hypersimplices: K_k = [-1,1]^{2k} cut by sum = 0
def eul(n, m): return sum((-1)**j*comb(n+1, j)*(m+1-j)**n for j in range(m+1))
for k in range(2, 9):
    n = 2*k-1; R = Q(2*k*eul(n, k-1)*comb(2*k, k), factorial(n)*4**k)
    print(f"k={k} n={n}: ratio |K||K*|/(4^n/n!) = {R} = {float(R):.6f}, per dimension {float(R)**(1/n):.6f}")
print("limit 2 sqrt(3)/pi =", 2*sqrt(3)/pi)

# Direct check of the formula for k=3 in coordinates (drop the last coordinate)
W = [w[:5] for w in itertools.product((1, -1), repeat=6) if sum(w) == 0]
A = [tuple(s*(i == j) for j in range(5)) for i in range(5) for s in (1, -1)] + [(1,)*5, (-1,)*5]
v, vd = product(W, A, 5); print("k=3 direct: product =", v*vd, " cube product =", Q(4**5, 120)); assert v*vd == Q(44, 5)
fac = is_dual_pair(W, A, 5); dfac = is_dual_pair(A, W, 5)
M = second_moment([a for a, _ in fac], cone_volumes(W, fac, 5), 5); N = second_moment([w for w, _ in dfac], cone_volumes(A, dfac, 5), 5)
assert all(5*sum(M[i][k]*N[k][j] for k in range(5)) == (i == j) for i in range(5) for j in range(5))
print("   n M N = I holds; Hanner:", is_hanner(W, A, 5)); print("ALL CHECKS PASSED")
