#!/usr/bin/env python3
"""
Independent exact-arithmetic audit for the equal-Hilbert-volume pair.

Standard library only.  All linear algebra is done with Python integers or
fractions.Fraction.  Random objects use a fixed seed and small rationals;
the exact ranges are printed at the end.

Coordinate order in X = R^23:
    0       a
    1       b
    2       c
    3..6    u in H = R^4
    7..14   v in S = H + H = R^8
    15..22  w in S = H + H = R^8
The Spin space S is ordered as (first quaternion copy, second quaternion copy).
"""

from fractions import Fraction as F
import math
import random
import sys
import time


# ----------------------------------------------------------------------------
# Basic exact linear algebra
# ----------------------------------------------------------------------------

def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = F(1)
    return M


def mat_mul(A, B):
    n = len(A)
    k = len(B)
    m = len(B[0])
    C = zeros(n, m)
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(m):
                    if Bt[j]:
                        Ci[j] += a * Bt[j]
    return C


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[F(c) * x for x in row] for row in A]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_eq(A, B):
    return A == B


def neg_mat(A):
    return [[-x for x in row] for row in A]


def block_diag(*blocks):
    n = sum(len(B) for B in blocks)
    M = zeros(n, n)
    off = 0
    for B in blocks:
        for i in range(len(B)):
            for j in range(len(B[0])):
                M[off + i][off + j] = B[i][j]
        off += len(B)
    return M


def from_blocks(A, B, C, D):
    na, nb = len(A), len(B)
    ma, mb = len(A[0]), len(C[0])
    M = zeros(na + nb, ma + mb)
    for i in range(na):
        for j in range(ma):
            M[i][j] = A[i][j]
        for j in range(mb):
            M[i][ma + j] = B[i][j]
    for i in range(nb):
        for j in range(ma):
            M[na + i][j] = C[i][j]
        for j in range(mb):
            M[na + i][ma + j] = D[i][j]
    return M


def bareiss_det_int(M):
    """Fraction-free determinant of a square integer matrix."""
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return M[0][0]
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            p = k + 1
            while p < n and A[p][k] == 0:
                p += 1
            if p == n:
                return 0
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            Ai = A[i]
            Ak = A[k]
            for j in range(k + 1, n):
                num = Ai[j] * pivot - aik * Ak[j]
                if prev != 1:
                    assert num % prev == 0, "non-exact Bareiss division"
                    num //= prev
                Ai[j] = num
            Ai[k] = 0
        prev = pivot
    return sign * A[n - 1][n - 1]


def det(M):
    """Exact rational determinant."""
    n = len(M)
    if n == 0:
        return F(1)
    if n == 1:
        return F(M[0][0])
    den = 1
    fracs = [[F(x) for x in row] for row in M]
    for row in fracs:
        for x in row:
            den = den * x.denominator // math.gcd(den, x.denominator)
    A = [[int(x * den) for x in row] for row in fracs]
    d = bareiss_det_int(A)
    return F(d, den ** n)


def vec_dot(x, y):
    return sum((F(a) * F(b) for a, b in zip(x, y)), F(0))


def vec_sq(x):
    return vec_dot(x, x)


def vadd(x, y):
    return [F(a) + F(b) for a, b in zip(x, y)]


def vsub(x, y):
    return [F(a) - F(b) for a, b in zip(x, y)]


def vscale(c, x):
    c = F(c)
    return [c * F(a) for a in x]


def vneg(x):
    return [-F(a) for a in x]


def basis_vec(n, i):
    e = [F(0)] * n
    e[i] = F(1)
    return e


def mat_vec(M, x):
    return [sum((M[i][j] * F(x[j]) for j in range(len(x))), F(0))
            for i in range(len(M))]


# ----------------------------------------------------------------------------
# Quaternions and Hamilton matrices
# ----------------------------------------------------------------------------

def qmul(u, x):
    a, b, c, d = [F(t) for t in u]
    e, f, g, h = [F(t) for t in x]
    return [
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    ]


def qconj(u):
    a, b, c, d = u
    return [a, -b, -c, -d]


def left_from_multiplication(u):
    # Column j is u * e_j.
    M = zeros(4, 4)
    for j in range(4):
        col = qmul(u, basis_vec(4, j))
        for i in range(4):
            M[i][j] = col[i]
    return M


def right_from_multiplication(u):
    # Column j is e_j * u.
    M = zeros(4, 4)
    for j in range(4):
        col = qmul(basis_vec(4, j), u)
        for i in range(4):
            M[i][j] = col[i]
    return M


def left_formula(u):
    u0, u1, u2, u3 = [F(t) for t in u]
    return [
        [u0, -u1, -u2, -u3],
        [u1, u0, -u3, u2],
        [u2, u3, u0, -u1],
        [u3, -u2, u1, u0],
    ]


def right_formula(u):
    u0, u1, u2, u3 = [F(t) for t in u]
    return [
        [u0, -u1, -u2, -u3],
        [u1, u0, u3, -u2],
        [u2, -u3, u0, u1],
        [u3, u2, -u1, u0],
    ]


def action(kind, u):
    """kind 'A': diag(L_u,L_u); kind 'B': diag(L_u,R_u)."""
    L = left_from_multiplication(u)
    if kind == 'A':
        R = L
    else:
        R = right_from_multiplication(u)
    return block_diag(L, R)


def rotation(u):
    """R_u = B_u A_u^T / |u|^2 for u != 0; I at u = 0."""
    sq = vec_sq(u)
    if sq == 0:
        return eye(8)
    A = action('A', u)
    B = action('B', u)
    P = mat_mul(B, mat_T(A))
    return mat_scale(F(1, 1) / sq, P)


# ----------------------------------------------------------------------------
# Pencil, cubic, transport
# ----------------------------------------------------------------------------

def unpack(x):
    return (F(x[0]), F(x[1]), F(x[2]),
            [F(t) for t in x[3:7]],
            [F(t) for t in x[7:15]],
            [F(t) for t in x[15:23]])


def pencil(kind, x):
    a, b, c, u, v, w = unpack(x)
    C = action(kind, u)
    M = zeros(17, 17)
    for i in range(8):
        M[i][i] = a
        M[8 + i][8 + i] = b
        for j in range(8):
            M[i][8 + j] = C[j][i]      # C^T
            M[8 + i][j] = C[i][j]      # C
    for i in range(8):
        M[i][16] = v[i]
        M[16][i] = v[i]
        M[8 + i][16] = w[i]
        M[16][8 + i] = w[i]
    M[16][16] = c
    return M


def H_quad(x):
    a, b, c, u, v, w = unpack(x)
    return a * b - vec_sq(u)


def cubicD(kind, x):
    a, b, c, u, v, w = unpack(x)
    C = action(kind, u)
    Cv = mat_vec(C, v)
    return ((a * b - vec_sq(u)) * c - b * vec_sq(v) - a * vec_sq(w)
            + 2 * vec_dot(w, Cv))


def schur_second(x):
    a, b, c, u, v, w = unpack(x)
    return b - vec_sq(u) / a


def shear_residual(kind, x):
    a, b, c, u, v, w = unpack(x)
    C = action(kind, u)
    return vsub(w, vscale(F(1) / a, mat_vec(C, v)))


def schur_third(kind, x):
    a, b, c, u, v, w = unpack(x)
    q = schur_second(x)
    s = shear_residual(kind, x)
    return c - vec_sq(v) / a - vec_sq(s) / q


def in_cone(kind, x):
    a, b, c, u, v, w = unpack(x)
    if a <= 0:
        return False
    q = b - vec_sq(u) / a
    if q <= 0:
        return False
    s = vsub(w, vscale(F(1) / a, mat_vec(action(kind, u), v)))
    z = c - vec_sq(v) / a - vec_sq(s) / q
    return z > 0


def transport(x):
    a, b, c, u, v, w = unpack(x)
    R = rotation(u)
    w2 = mat_vec(R, w)
    return [a, b, c] + list(u) + list(v) + list(w2)


# ----------------------------------------------------------------------------
# Shears and diagonal scalings
# ----------------------------------------------------------------------------

def shearU(kind, alpha, x):
    a, b, c, u, v, w = unpack(x)
    alpha = [F(t) for t in alpha]
    Aalpha = action(kind, alpha)
    b2 = b + 2 * vec_dot(u, alpha) + vec_sq(alpha) * a
    u2 = vadd(u, vscale(a, alpha))
    w2 = vadd(w, mat_vec(Aalpha, v))
    return [a, b2, c] + u2 + v + w2


def shearV(kind, beta, x):
    a, b, c, u, v, w = unpack(x)
    beta = [F(t) for t in beta]
    Cu = action(kind, u)
    c2 = c + 2 * vec_dot(v, beta) + vec_sq(beta) * a
    v2 = vadd(v, vscale(a, beta))
    w2 = vadd(w, mat_vec(Cu, beta))
    return [a, b, c2] + u + v2 + w2


def shearW(kind, gamma, x):
    a, b, c, u, v, w = unpack(x)
    gamma = [F(t) for t in gamma]
    Cu = action(kind, u)
    CuT = mat_T(Cu)
    c2 = c + 2 * vec_dot(w, gamma) + vec_sq(gamma) * b
    v2 = vadd(v, mat_vec(CuT, gamma))
    w2 = vadd(w, vscale(b, gamma))
    return [a, b, c2] + u + v2 + w2


def scale_diag(r, s, t, x):
    a, b, c, u, v, w = unpack(x)
    r, s, t = F(r), F(s), F(t)
    return ([r * r * a, s * s * b, t * t * c]
            + vscale(r * s, u) + vscale(r * t, v) + vscale(s * t, w))


def linear_matrix_from_map(fn, n=23):
    M = zeros(n, n)
    for j in range(n):
        col = fn(basis_vec(n, j))
        for i in range(n):
            M[i][j] = col[i]
    return M


def from_center(kind, x):
    """Linear map X -> X (for chosen x with a, q, z rational squares)
    sending o to x and preserving the cone."""
    a, b, c, u, v, w = unpack(x)
    q = b - vec_sq(u) / a
    sres = shear_residual(kind, x)
    z = c - vec_sq(v) / a - vec_sq(sres) / q

    def sqrt_exact(val):
        if val <= 0:
            raise ValueError("nonpositive sqrt")
        num = math.isqrt(val.numerator)
        den = math.isqrt(val.denominator)
        assert num * num == val.numerator and den * den == val.denominator
        return F(num, den)

    r = sqrt_exact(a)
    s = sqrt_exact(q)
    t = sqrt_exact(z)
    alpha = vscale(-F(1) / a, u)
    beta = vscale(-F(1) / a, v)
    gamma = vscale(-F(1) / q, sres)

    def fn(y):
        y1 = scale_diag(r, s, t, y)
        y2 = shearW(kind, vneg(gamma), y1)
        y3 = shearV(kind, vneg(beta), y2)
        y4 = shearU(kind, vneg(alpha), y3)
        return y4

    return fn, (a, q, z)


# ----------------------------------------------------------------------------
# Clifford matrices J and K
# ----------------------------------------------------------------------------

def J_matrix(kind, t, u):
    t = F(t)
    C = action(kind, u)
    I8 = eye(8)
    return from_blocks(mat_scale(t, I8), mat_T(C), C, mat_scale(-t, I8))


def swap_conj_matrix():
    # S(p,q) = (conj(q), conj(p)) on H + H.
    S = zeros(8, 8)
    for j in range(8):
        e = basis_vec(8, j)
        p = e[:4]
        q = e[4:]
        out = qconj(q) + qconj(p)
        for i in range(8):
            S[i][j] = out[i]
    return S


def K_matrix():
    S = swap_conj_matrix()
    Z = zeros(8, 8)
    return from_blocks(Z, S, neg_mat(S), Z)


# ----------------------------------------------------------------------------
# Intrinsic cubic, polarization and L_x
# ----------------------------------------------------------------------------

def symS(x):
    a, b, c, u, v, w = unpack(x)
    return (a * b + a * c + b * c - vec_sq(u) - vec_sq(v) - vec_sq(w))


def traceSlice(x):
    return F(x[0]) + F(x[1]) + F(x[2])


def cubicH(kind, x):
    tr = traceSlice(x)
    return tr ** 3 - 3 * tr * symS(x) + 3 * cubicD(kind, x)


def L_matrix(kind, x, basis):
    """Matrix of L_x from the polarized cubic, via the paired diagonal metric."""
    n = 23
    Px = cubicH(kind, x)
    P = {}
    def getP(v):
        key = tuple(v)
        if key not in P:
            P[key] = cubicH(kind, v)
        return P[key]
    Pe = [getP(basis[i]) for i in range(n)]
    Pxe = [getP(vadd(x, basis[i])) for i in range(n)]
    # weights of paired metric: 1 for a,b,c; 2 for u,v,w coordinates
    wt = [1, 1, 1] + [2] * 20
    M = zeros(n, n)
    for j in range(n):
        for i in range(n):
            val = (getP(vadd(vadd(x, basis[j]), basis[i]))
                   - Pxe[j] - Pxe[i]
                   - getP(vadd(basis[j], basis[i]))
                   + Px + Pe[j] + Pe[i]) / F(6)
            M[i][j] = val / F(wt[i])
    return M


# ----------------------------------------------------------------------------
# Random generation helpers
# ----------------------------------------------------------------------------

rng = random.Random(20261228)


def rand_rat(maxnum=3, maxden=2):
    num = rng.randint(-maxnum, maxnum)
    den = rng.randint(1, maxden)
    return F(num, den)


def rand_vec(n, maxnum=2, maxden=2):
    return [rand_rat(maxnum, maxden) for _ in range(n)]


def rand_point_in_cone_A():
    """Choose a,q,z to be exact rational squares and return x in cone_A."""
    r = F(rng.randint(1, 3), rng.randint(1, 2))
    s = F(rng.randint(1, 3), rng.randint(1, 2))
    t = F(rng.randint(1, 3), rng.randint(1, 2))
    a = r * r
    q = s * s
    z = t * t
    u = rand_vec(4, 2, 2)
    b = q + vec_sq(u) / a
    v = rand_vec(8, 2, 2)
    w = rand_vec(8, 2, 2)
    x0 = [a, b, F(0), ] + list(u) + list(v) + list(w)
    sres = shear_residual('A', x0)
    c = vec_sq(v) / a + vec_sq(sres) / q + z
    x = [a, b, c] + list(u) + list(v) + list(w)
    assert in_cone('A', x)
    assert schur_second(x) == q
    assert schur_third('A', x) == z
    return x


# ----------------------------------------------------------------------------
# Checks
# ----------------------------------------------------------------------------

results = []

def record(name, detail):
    results.append((name, detail))
    print("[OK]", name, "--", detail)
    sys.stdout.flush()


def check_hamilton():
    # Explicit formulas vs quaternionic multiplication.
    for _ in range(25):
        u = rand_vec(4, 3, 2)
        x = rand_vec(4, 3, 2)
        L = left_from_multiplication(u)
        R = right_from_multiplication(u)
        assert L == left_formula(u)
        assert R == right_formula(u)
        assert mat_vec(L, x) == qmul(u, x)
        assert mat_vec(R, x) == qmul(x, u)
        assert mat_mul(mat_T(L), L) == mat_scale(vec_sq(u), eye(4))
        assert mat_mul(L, mat_T(L)) == mat_scale(vec_sq(u), eye(4))
        assert mat_mul(mat_T(R), R) == mat_scale(vec_sq(u), eye(4))
        assert mat_mul(R, mat_T(R)) == mat_scale(vec_sq(u), eye(4))
        v = rand_vec(4, 3, 2)
        assert mat_mul(L, left_from_multiplication(v)) == left_from_multiplication(qmul(u, v))
        # Right matrices compose in reverse order: R_v R_u = R_{u v}.
        assert mat_mul(right_from_multiplication(v), R) == right_from_multiplication(qmul(u, v))
        # Left and right multiplication commute.
        assert mat_mul(L, right_from_multiplication(v)) == mat_mul(right_from_multiplication(v), L)
    # Standard quaternion units.
    e = [basis_vec(4, i) for i in range(4)]
    assert mat_mul(mat_mul(left_formula(e[1]), left_formula(e[2])), left_formula(e[3])) == mat_scale(-1, eye(4))
    assert mat_mul(left_formula(e[1]), left_formula(e[1])) == mat_scale(-1, eye(4))
    assert mat_mul(left_formula(e[1]), left_formula(e[2])) == left_formula(e[3])
    record("Hamilton left/right matrices",
           "25 random rational quaternions: formulas, Gram, commutation, multiplication; units checked")


def check_pencil_det(n_points=8):
    cnt = 0
    for kind in ('A', 'B'):
        for _ in range(n_points):
            x = [rand_rat(2, 2) for _ in range(23)]
            # avoid non-generic zero seeds only for determinant? formula holds anyway
            M = pencil(kind, x)
            H = H_quad(x)
            D = cubicD(kind, x)
            dM = det(M)
            assert dM == H ** 7 * D, (kind, x, dM, H ** 7 * D)
            cnt += 1
    record("Pencil determinant formula",
           f"det M_C(x) = (ab-|u|^2)^7 D_C(x) at {cnt} random rational points (both C)")


def check_congruence(n_points=30):
    for _ in range(n_points):
        x = [rand_rat(3, 2) for _ in range(23)]
        a, b, c, u, v, w = unpack(x)
        R = rotation(u)
        assert mat_mul(mat_T(R), R) == eye(8)
        assert mat_mul(R, mat_T(R)) == eye(8)
        assert mat_mul(R, action('A', u)) == action('B', u)
        # Pencil congruence M_B(Tx) = D M_A(x) D^T, D = diag(I8, R, 1).
        D = block_diag(eye(8), R, eye(1))
        lhs = pencil('B', transport(x))
        rhs = mat_mul(mat_mul(D, pencil('A', x)), mat_T(D))
        assert lhs == rhs
    # include u = 0 separately
    x0 = [F(1), F(2), F(3)] + [F(0)] * 20
    R0 = rotation([F(0)] * 4)
    assert R0 == eye(8)
    assert pencil('B', transport(x0)) == pencil('A', x0)
    record("Fibrewise rotation congruence",
           f"R_u orthogonal, R_u A_u = B_u, M_B(Tx)=D M_A(x) D^T at {n_points} random rational points plus u=0")


def check_shears(n_points=8):
    # Each shear has determinant 1, is invertible with inverse parameter -param,
    # and preserves cone membership / Schur coordinates on random cone points.
    for kind in ('A', 'B'):
        for _ in range(4):
            x = rand_point_in_cone_A() if kind == 'A' else transport(rand_point_in_cone_A())
            alpha = rand_vec(4, 2, 2)
            beta = rand_vec(8, 2, 2)
            gamma = rand_vec(8, 2, 2)
            for name, fn, invfn, param in [
                ('U', shearU, lambda y, p: shearU(kind, vneg(p), y), alpha),
                ('V', shearV, lambda y, p: shearV(kind, vneg(p), y), beta),
                ('W', shearW, lambda y, p: shearW(kind, vneg(p), y), gamma),
            ]:
                M = linear_matrix_from_map(lambda y: fn(kind, param, y))
                assert det(M) == F(1), (name, kind, det(M))
                y = fn(kind, param, x)
                assert invfn(y, param) == x
                assert in_cone(kind, y)
                # Schur quantities are preserved (up to these exact formulas).
                if name == 'U':
                    assert schur_second(y) == schur_second(x)
                    assert schur_third(kind, y) == schur_third(kind, x)
                if name == 'V':
                    assert schur_second(y) == schur_second(x)
                    assert schur_third(kind, y) == schur_third(kind, x)
                if name == 'W':
                    assert schur_second(y) == schur_second(x)
                    assert schur_third(kind, y) == schur_third(kind, x)
    # Diagonal scaling with positive rational squares: determinant formula
    # r^14 s^14 t^18, and preservation of cone.
    for _ in range(4):
        r, s, t = F(rng.randint(1, 3), 2), F(rng.randint(1, 3), 2), F(rng.randint(1, 3), 2)
        M = linear_matrix_from_map(lambda y: scale_diag(r, s, t, y))
        assert det(M) == r ** 14 * s ** 14 * t ** 18
        x = rand_point_in_cone_A()
        assert in_cone('A', scale_diag(r, s, t, x))
    record("Shear and diagonal automorphisms",
           "det shearU/V/W = 1 and inverse identities; det scale = r^14 s^14 t^18; cone preservation on random cone points")


def check_from_center(n_points=6):
    o = [F(1), F(1), F(1)] + [F(0)] * 20
    for idx in range(n_points):
        x = rand_point_in_cone_A()
        Tx = transport(x)
        assert in_cone('B', Tx)
        fnA, (a, q, z) = from_center('A', x)
        fnB, (a2, q2, z2) = from_center('B', Tx)
        assert (a2, q2, z2) == (a, q, z)
        GA = linear_matrix_from_map(fnA)
        GB = linear_matrix_from_map(fnB)
        assert mat_vec(GA, o) == x, "fromCenter_A does not send o to x"
        assert mat_vec(GB, o) == Tx, "fromCenter_B does not send o to T(x)"
        dA = det(GA)
        dB = det(GB)
        assert abs(dA) == abs(dB), (dA, dB)
        assert abs(dA) == (a * q) ** 7 * z ** 9
        # cone preservation on two extra random cone points
        for _ in range(2):
            y = rand_point_in_cone_A()
            assert in_cone('A', mat_vec(GA, y))
        for _ in range(2):
            y = transport(rand_point_in_cone_A())
            assert in_cone('B', mat_vec(GB, y))
    record("Centered automorphisms and matched determinants",
           f"{n_points} random perfect-square points x in cone_A: G_A(o)=x, G_B(o)=T(x), "
           "|det G_A|=|det G_B|=(a q)^7 z^9")


def check_clifford():
    zero4 = [F(0)] * 4
    e = [basis_vec(4, i) for i in range(4)]
    gensA = [J_matrix('A', 1, zero4)] + [J_matrix('A', 0, e[i]) for i in range(4)]
    W = gensA[0]
    for M in gensA[1:]:
        W = mat_mul(W, M)
    I16 = eye(16)
    assert W == I16 or W == neg_mat(I16)
    signA = "+I" if W == I16 else "-I"

    K = K_matrix()
    I16_neg = mat_scale(-1, I16)
    assert mat_mul(K, K) == I16_neg
    assert K != zeros(16, 16)
    # K anticommutes with every J_B(t,u).
    for _ in range(30):
        t = rand_rat(3, 2)
        u = rand_vec(4, 3, 2)
        JB = J_matrix('B', t, u)
        assert mat_add(mat_mul(K, JB), mat_mul(JB, K)) == zeros(16, 16)
    # S conjugates B_u to B_u^T.
    S = swap_conj_matrix()
    for _ in range(20):
        u = rand_vec(4, 3, 2)
        B = action('B', u)
        assert mat_mul(S, B) == mat_mul(mat_T(B), S)
    # Products of five J_B generators anticommute with K.
    count = 0
    for _ in range(40):
        Wb = eye(16)
        for _ in range(5):
            t = rand_rat(3, 2)
            u = rand_vec(4, 3, 2)
            Wb = mat_mul(Wb, J_matrix('B', t, u))
        assert mat_add(mat_mul(K, Wb), mat_mul(Wb, K)) == zeros(16, 16)
        assert Wb != I16
        count += 1
    # Also the five standard B generators.
    gensB = [J_matrix('B', 1, zero4)] + [J_matrix('B', 0, e[i]) for i in range(4)]
    Wb = gensB[0]
    for M in gensB[1:]:
        Wb = mat_mul(Wb, M)
    assert mat_add(mat_mul(K, Wb), mat_mul(Wb, K)) == zeros(16, 16)
    assert Wb != I16
    record("Clifford obstruction",
           f"five standard J_A generators multiply to {signA}; K^2=-I and K J_B = -J_B K; "
           f"{count} random fivefold J_B products and standard B product anticommute with K")


def check_trace_L(n_points=3):
    basis = [basis_vec(23, i) for i in range(23)]
    count = 0
    for kind in ('A', 'B'):
        for _ in range(n_points):
            a, b, c = rand_rat(2, 1), rand_rat(2, 1), rand_rat(2, 1)
            rest = rand_vec(20, 2, 1)
            x = [a, b, c] + rest
            M = L_matrix(kind, x, basis)
            tr = sum((M[i][i] for i in range(23)), F(0))
            assert tr == 7 * a + 7 * b + 9 * c, (kind, tr, 7 * a + 7 * b + 9 * c)
            count += 1
    # Also check on a random cone point with denominators 2.
    x = rand_point_in_cone_A()
    for kind in ('A', 'B'):
        M = L_matrix(kind, x, basis)
        tr = sum((M[i][i] for i in range(23)), F(0))
        assert tr == 7 * x[0] + 7 * x[1] + 9 * x[2]
    record("Trace formula",
           f"tr L_x = 7a+7b+9c verified exactly at {count} random rational x (both C) and a cone point")


def main():
    t0 = time.time()
    check_hamilton()
    check_pencil_det()
    check_congruence()
    check_shears()
    check_from_center()
    check_clifford()
    check_trace_L()
    print()
    print("All exact checks passed.")
    print("Elapsed: %.2f s" % (time.time() - t0))
    print("Random seed: 20261228; coordinates are exact Fractions; no floating-point decisions.")


if __name__ == "__main__":
    main()
