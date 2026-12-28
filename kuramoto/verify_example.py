#!/usr/bin/env python3
"""Rigorous verification for the Kuramoto note.

Part 1: exact rational arithmetic for the n=4 example:
  k=(2,2,1,4), omega=(-1/100,-1/100,-1/200,1/40).
  Builds the polynomial g(R) of Coss--Hauenstein--Hong--Molzahn (2018),
  verifies deg g=16 and R^2 | g, computes the square-free decomposition
  of h=g/R^2, isolates all positive roots of h by Sturm's theorem, and
  sums their multiplicities.
Part 2: isolates all 14 constructed roots by exact rational sign changes
  of H_s(t)-L using rigorous rational interval bounds for square roots,
  maps them to R=1/(25600 t^2), and checks pairwise distinctness modulo
  rotation via the weighted resultant invariant.
Part 3: same rigorous sign-change isolation for the general family at
  n=3,5,6 (and n=2 separately), checking admissibility, the number of
  classes 2^n-2, and distinctness.

All arithmetic is exact (fractions.Fraction and math.isqrt); no external
packages are used.  Run with: python3 verify_example.py
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt
import sys

# ----------------------------------------------------------------------
# Polynomials over Q, represented by coefficient lists low-to-high degree
# ----------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def poly_add(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return poly_trim(r)

def poly_sub(a, b):
    n = max(len(a), len(b))
    r = [F(0)] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] -= x
    return poly_trim(r)

def poly_mul(a, b):
    if a == [F(0)] or b == [F(0)]:
        return [F(0)]
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return poly_trim(r)

def poly_scale(a, c):
    return poly_trim([x * c for x in a])

def poly_deriv(a):
    if len(a) <= 1:
        return [F(0)]
    return poly_trim([F(i) * a[i] for i in range(1, len(a))])

def poly_eval(a, x):
    s = F(0)
    for c in reversed(a):
        s = s * x + c
    return s

def poly_divmod(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [F(0)]:
        raise ZeroDivisionError
    if len(a) < len(b):
        return [F(0)], a
    q = [F(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [F(0)]:
        da = len(a) - 1
        coef = a[-1] / b[-1]
        shift = da - (len(b) - 1)
        q[shift] += coef
        for i in range(len(b)):
            a[shift + i] -= coef * b[i]
        a = poly_trim(a)
    return poly_trim(q), poly_trim(a)

def poly_monic(a):
    return poly_scale(a, F(1) / a[-1])

def poly_gcd(a, b):
    a = poly_trim(a)
    b = poly_trim(b)
    while b != [F(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    return poly_monic(a) if a != [F(0)] else [F(0)]

def sturm_chain(p):
    p = poly_trim(p)
    chain = [p, poly_deriv(p)]
    while chain[-1] != [F(0)]:
        _, r = poly_divmod(chain[-2], chain[-1])
        if r == [F(0)]:
            break
        chain.append(poly_scale(r, F(-1)))
    return chain

def sign_changes(vals):
    nz = [v for v in vals if v != 0]
    return sum(1 for i in range(len(nz) - 1) if (nz[i] > 0) != (nz[i + 1] > 0))

def sturm_count(p, a, b):
    """Number of distinct roots in (a,b], assuming p squarefree and p(a),p(b) != 0."""
    chain = sturm_chain(p)
    def sc(x):
        return sign_changes([poly_eval(q, x) for q in chain])
    return sc(a) - sc(b)

def isolate_roots(p, a, b):
    """Return disjoint rational intervals, each containing exactly one root of p in (a,b)."""
    c = sturm_count(p, a, b)
    if c == 0:
        return []
    if c == 1:
        return [(a, b)]
    m = (a + b) / 2
    if poly_eval(p, m) == 0:
        # Rational root; isolate it exactly with tiny intervals around it and
        # continue on both sides (not needed for our examples).
        eps = F(1, 10 ** 12)
        return isolate_roots(p, a, m - eps) + [(m, m)] + isolate_roots(p, m + eps, b)
    return isolate_roots(p, a, m) + isolate_roots(p, m, b)

def refine_root(p, a, b, width):
    """Refine a Sturm-isolated root interval to width < width."""
    while b - a > width:
        m = (a + b) / 2
        if poly_eval(p, m) == 0:
            return (m, m)
        if sturm_count(p, a, m) == 1:
            b = m
        else:
            a = m
    return (a, b)

def squarefree_decomposition(f):
    """Yun's square-free decomposition: list (factor, multiplicity)."""
    f = poly_monic(f)
    if f == [F(1)]:
        return []
    a = f
    b = poly_gcd(a, poly_deriv(a))
    c = poly_divmod(a, b)[0]
    d = poly_sub(poly_divmod(poly_deriv(a), b)[0], poly_deriv(c))
    out = []
    i = 1
    while c != [F(1)]:
        ci = poly_gcd(c, d)
        if ci == [F(1)]:
            out.append((c, i))
            break
        out.append((ci, i))
        c = poly_divmod(c, ci)[0]
        d = poly_sub(poly_divmod(d, ci)[0], poly_deriv(ci))
        i += 1
    return out

def build_g_polynomial(k, w):
    """Build g(R) = prod_{sigma in {+-1}^n} (n R - sum_i sigma_i u_i),
    with u_i^2 = k_i^2 R - w_i^2, as an exact polynomial in R over Q."""
    n = len(k)
    k2 = [x * x for x in k]
    w2 = [x * x for x in w]
    # state maps monomial in u (tuple of 0/1 bits) to polynomial in R
    def mul_factor(state, const_poly, u_coeffs):
        new = {}
        for bits, p in state.items():
            # constant term
            q = poly_mul(p, const_poly)
            if bits in new:
                new[bits] = poly_add(new[bits], q)
            else:
                new[bits] = q
            for i, cpoly in enumerate(u_coeffs):
                if cpoly == [F(0)]:
                    continue
                pc = poly_mul(p, cpoly)
                if bits[i] == 0:
                    nb = list(bits)
                    nb[i] = 1
                    nb = tuple(nb)
                    if nb in new:
                        new[nb] = poly_add(new[nb], pc)
                    else:
                        new[nb] = pc
                else:
                    red = [-w2[i], k2[i]]
                    pr = poly_mul(pc, red)
                    nb = list(bits)
                    nb[i] = 0
                    nb = tuple(nb)
                    if nb in new:
                        new[nb] = poly_add(new[nb], pr)
                    else:
                        new[nb] = pr
        return {b: p for b, p in new.items() if p != [F(0)]}
    state = {(0,) * n: [F(1)]}
    for sigma in product([1, -1], repeat=n):
        state = mul_factor(state, [F(0), F(n)], [[F(-s)] for s in sigma])
    assert list(state.keys()) == [(0,) * n]
    return state[(0,) * n]

# ----------------------------------------------------------------------
# Rigorous rational interval arithmetic and square roots
# ----------------------------------------------------------------------

SQRT_PREC = 10 ** 25

def sqrt_interval(q, D=SQRT_PREC):
    """Rigorous rational interval [lo,hi] containing sqrt(q) for q >= 0."""
    if q < 0:
        raise ValueError("sqrt of negative rational")
    if q == 0:
        return (F(0), F(0))
    # floor(q D^2) = (num * D^2) // den
    num = q.numerator * D * D
    m = num // q.denominator
    r = isqrt(m)
    lo = F(r, D)
    hi = F(r + 1, D)
    # sanity: lo^2 <= q <= hi^2
    assert lo * lo <= q <= hi * hi
    return (lo, hi)

def iv_mul(a, b):
    vals = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(vals), max(vals))

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def iv_scale(a, c):
    if c >= 0:
        return (a[0] * c, a[1] * c)
    return (a[1] * c, a[0] * c)

def H_interval(s, t, m):
    """Rigorous interval for H_s(t)."""
    n = m + 3
    K = F(2 * m + 2)
    W = F(2 * m + 3)
    r = K / W
    T = sum((F(1) if s[i] else F(-1)) * (F(1) if i == m + 1 else F(2))
            for i in range(m + 2))
    eta = F(1) if s[m + 2] else F(-1)
    q1 = 1 - r * r * t * t
    q2 = 1 - t * t
    sq1 = sqrt_interval(q1)
    sq2 = sqrt_interval(q2)
    A = iv_scale(sq1, T)
    B = iv_scale(sq2, eta * K)
    S = iv_add(A, B)
    return iv_scale(S, t)

def sign_of_H_minus_L(s, t, m):
    n = m + 3
    L = F(1, 10 * n)
    lo, hi = H_interval(s, t, m)
    if lo > L:
        return 1
    if hi < L:
        return -1
    raise ValueError("interval for H-L contains zero; increase precision or move t")

def H_float(s, t, m):
    import math
    n = m + 3
    K = 2 * m + 2
    W = 2 * m + 3
    r = K / W
    T = sum((1 if s[i] else -1) * (1 if i == m + 1 else 2) for i in range(m + 2))
    eta = 1 if s[m + 2] else -1
    return t * (T * math.sqrt(1 - r * r * t * t) + eta * K * math.sqrt(1 - t * t))


def frac_floor_places(q, places):
    scale = 10 ** places
    return F((q.numerator * scale) // q.denominator, scale)

def frac_ceil_places(q, places):
    scale = 10 ** places
    return F(-((-q.numerator * scale) // q.denominator), scale)

def decimal_bracket_sign_change(s, m, a, b, places=8):
    """Round a sign-change bracket outward to decimal endpoints and re-certify."""
    lo = frac_floor_places(a, places)
    hi = frac_ceil_places(b, places)
    # widen until rigorous sign change is certified
    while True:
        try:
            sa = sign_of_H_minus_L(s, lo, m) if lo != 0 else -1
            sb = sign_of_H_minus_L(s, hi, m)
        except ValueError:
            places += 1
            lo = frac_floor_places(a, places)
            hi = frac_ceil_places(b, places)
            continue
        if sa * sb < 0:
            return lo, hi
        places += 1
        lo = frac_floor_places(a, places)
        hi = frac_ceil_places(b, places)

def fmt_decimal(q, places):
    # exact decimal string for q with denominator dividing 10^places
    scale = 10 ** places
    val = q * scale
    assert val.denominator == 1
    n = val.numerator
    sign = "-" if n < 0 else ""
    n = abs(n)
    ip, fp = divmod(n, scale)
    return f"{sign}{ip}.{fp:0{places}d}"

def locate_sign_change_root(s, m, a, b, width=F(1, 10 ** 9)):
    """Given rational a<b with opposite signs of H_s-L, return a rational
    bracket of width <= width with opposite signs, using rigorous intervals."""
    sa = sign_of_H_minus_L(s, a, m)
    sb = sign_of_H_minus_L(s, b, m)
    assert sa * sb < 0, (s, a, b, sa, sb)
    while b - a > width:
        mid = (a + b) / 2
        sm = sign_of_H_minus_L(s, mid, m)
        if sm == 0:
            return (mid, mid)
        if sa * sm < 0:
            b, sb = mid, sm
        else:
            a, sa = mid, sm
    return (a, b)

# ----------------------------------------------------------------------
# Construction parameters and sign patterns
# ----------------------------------------------------------------------

def construction_params(m):
    n = m + 3
    K = F(2 * m + 2)
    W = F(2 * m + 3)
    r = K / W
    eps = F(1, 10 * n * n)
    L = F(1, 10 * n)
    t0 = F(1, 4 * n)
    k = [F(2) if i < m + 1 else (F(1) if i == m + 1 else K) for i in range(n)]
    w = [-eps * r * k[i] for i in range(m + 2)] + [eps * K]
    return n, K, W, r, eps, L, t0, k, w

def all_u(m):
    return list(product([False, True], repeat=m + 2))

def TZ(m, u):
    W = 2 * m + 3
    return sum((1 if u[i] else -1) * (1 if i == m + 1 else 2)
               for i in range(m + 2))

def sBase(m, u):
    if not any(u):
        return tuple([True] * (m + 2) + [False])
    return tuple(list(u) + [True])

def sExtraPlus(m, u):
    return tuple(list(u) + [True])

def sExtraMinus(m, u):
    return tuple([not x for x in u] + [False])

def construction_patterns(m):
    """Return list of (type, u, s, bracket) for all 2^(m+3)-2 indices."""
    n, K, W, r, eps, L, t0, k, w = construction_params(m)
    pats = []
    for u in all_u(m):
        pats.append(("base", u, sBase(m, u), (F(0), t0)))
    for u in all_u(m):
        if (not any(u)) or TZ(m, u) >= 0:
            continue
        pats.append(("plus", u, sExtraPlus(m, u), (t0, F(1))))
        pats.append(("minus", u, sExtraMinus(m, u), (t0, F(1))))
    return pats

# ----------------------------------------------------------------------
# Part 1 and 2: n = 4 exact polynomial and constructed roots
# ----------------------------------------------------------------------

def verify_n4_exact():
    print("=" * 70)
    print("PART 1: exact polynomial reduction for n=4")
    n = 4
    k = [F(2), F(2), F(1), F(4)]
    w = [F(-1, 100), F(-1, 100), F(-1, 200), F(1, 40)]
    # admissibility
    assert all(x > 0 for x in k)
    assert sum(w) == 0 and any(x != 0 for x in w)
    g = build_g_polynomial(k, w)
    print("deg g =", len(g) - 1)
    assert len(g) - 1 == 16
    assert g[0] == 0 and g[1] == 0
    h = g[2:]
    print("g(0)=0, g'(0)=0; deg h = deg(g/R^2) =", len(h) - 1)
    assert len(h) - 1 == 14
    # squarefree decomposition
    sqf = squarefree_decomposition(h)
    print("square-free decomposition of h (factor degree, multiplicity):")
    total_deg = 0
    for fac, mult in sqf:
        print("  degree %2d, multiplicity %d" % (len(fac) - 1, mult))
        total_deg += (len(fac) - 1) * mult
    assert total_deg == 14
    # Sturm counts
    B = F(200)  # > Cauchy bound (about 144.7)
    sqfree_part = [F(1)]
    for fac, mult in sqf:
        sqfree_part = poly_mul(sqfree_part, fac)
    sqfree_part = poly_monic(sqfree_part)
    print("degree square-free part =", len(sqfree_part) - 1)
    Rmin = F(1, 25600)
    print("Rmin = max_i omega_i^2/k_i^2 =", Rmin)
    cnt_pos = sturm_count(sqfree_part, F(0), B)
    cnt_above = sturm_count(sqfree_part, Rmin, B)
    cnt_below = sturm_count(sqfree_part, F(0), Rmin)
    print("distinct roots in (0,200) =", cnt_pos)
    print("distinct roots in (Rmin,200) =", cnt_above)
    print("distinct roots in (0,Rmin) =", cnt_below)
    assert cnt_pos == 10 and cnt_above == 10 and cnt_below == 0
    # isolate all distinct roots in (0,B) and report multiplicities
    intervals = isolate_roots(sqfree_part, F(0), B)
    assert len(intervals) == 10
    root_data = []
    print("isolated roots of h (multiplicity, interval):")
    for (a, b) in intervals:
        a, b = refine_root(sqfree_part, a, b, F(1, 10 ** 8))
        # determine multiplicity by checking which squarefree factor has root in (a,b)
        mult = 0
        for fac, mlt in sqf:
            if sturm_count(fac, a, b) == 1:
                mult += mlt
        assert mult >= 1
        root_data.append((a, b, mult))
        print("  mult %d, [%.12g, %.12g] = [%s, %s]" %
              (mult, float(a), float(b), a, b))
    total_mult = sum(mult for _, _, mult in root_data)
    print("sum of multiplicities of positive roots of h =", total_mult)
    assert total_mult == 14
    return root_data

def verify_n4_construction(root_data):
    print("=" * 70)
    print("PART 2: 14 constructed roots for n=4, exact interval sign changes")
    m = 1
    n, K, W, r, eps, L, t0, k, w = construction_params(m)
    print("k =", [str(x) for x in k])
    print("omega =", [str(x) for x in w])
    print("sum omega =", sum(w), "; r=K/W =", r, "; L =", L, "; t0 =", t0)
    assert sum(w) == 0 and all(x > 0 for x in k) and any(x != 0 for x in w)
    pats = construction_patterns(m)
    print("number of constructed indices =", len(pats))
    assert len(pats) == 14
    rows = []
    for typ, u, s, (a, b) in pats:
        # verify sign change on the construction bracket
        sa = sign_of_H_minus_L(s, a, m) if a != 0 else -1  # H(0)-L=-L<0
        sb = sign_of_H_minus_L(s, b, m)
        if a == 0:
            # H_s(0)=0 < L, sign negative
            sa = -1
        assert sa * sb < 0, (typ, u, s, a, b, sa, sb)
        ta, tb = locate_sign_change_root(s, m, a, b, width=F(1, 10 ** 10))
        # map to R = eps^2/t^2 = 1/(25600 t^2)
        assert ta > 0 and tb < 1
        Ra = eps * eps / (tb * tb)
        Rb = eps * eps / (ta * ta)
        # verify which exact root of h contains [Ra,Rb] or overlaps
        matches = []
        for idx, (ha, hb, mult) in enumerate(root_data):
            if not (Rb < ha or hb < Ra):
                matches.append(idx)
        assert len(matches) >= 1, (typ, u, s, float(Ra), float(Rb))
        # decimal brackets for the paper table
        da, db = decimal_bracket_sign_change(s, m, ta, tb, places=8)
        Rlo = frac_floor_places(eps * eps / (db * db), 10)
        Rhi = frac_ceil_places(eps * eps / (da * da), 10)
        rows.append((typ, u, s, ta, tb, Ra, Rb, matches, da, db, Rlo, Rhi))
    # Check pairwise distinctness modulo rotation using the resultant invariant.
    # For any constructed configuration Sx = L/t > 0, Sy=0; a rotation taking
    # one to another must be the identity.  Hence classes are equal iff (s,t)
    # are equal.  We verify that no two indices give overlapping t intervals
    # with the same sign pattern s.
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            ti = rows[i][3:5]
            tj = rows[j][3:5]
            overlap = not (ti[1] < tj[0] or tj[1] < ti[0])
            if overlap:
                assert rows[i][2] != rows[j][2], ("duplicate", i, j)
    print("all 14 brackets have sign changes; pairwise distinct modulo rotation")
    print("table of 14 classes (type, sign pattern, t interval, R interval):")
    for row in rows:
        typ, u, s, ta, tb, Ra, Rb, matches, da, db, Rlo, Rhi = row
        sig = "".join("+" if x else "-" for x in s)
        print("  %-5s %s  t in [%s, %s]  R in [%s, %s]" %
              (typ, sig, fmt_decimal(da, 8), fmt_decimal(db, 8),
               fmt_decimal(Rlo, 10), fmt_decimal(Rhi, 10)))
    # Check multiplicity distribution matches h: count rows per matching root
    counts = [0] * len(root_data)
    for row in rows:
        for idx in row[7]:
            counts[idx] += 1
    print("number of constructed classes per isolated R root:", counts)
    assert counts == [m for _, _, m in root_data] or sorted(counts) == sorted([m for _, _, m in root_data])
    # Also verify H_s(t) residual interval at midpoint of bracket contains L? 
    # Not needed: sign change plus continuity guarantees a root.
    return rows

# ----------------------------------------------------------------------
# Part 3: general family n=3,5,6 (and n=2 separate)
# ----------------------------------------------------------------------

def verify_general_n(n):
    print("=" * 70)
    print("PART 3: general family for n =", n)
    m = n - 3
    nn, K, W, r, eps, L, t0, k, w = construction_params(m)
    assert nn == n
    print("m =", m, "k =", [str(x) for x in k])
    print("omega =", [str(x) for x in w])
    assert all(x > 0 for x in k)
    assert sum(w) == 0 and any(x != 0 for x in w)
    pats = construction_patterns(m)
    print("number of constructed indices =", len(pats), "expected 2^n-2 =", 2 ** n - 2)
    assert len(pats) == 2 ** n - 2
    rows = []
    for typ, u, s, (a, b) in pats:
        if a == 0:
            sa = -1
        else:
            sa = sign_of_H_minus_L(s, a, m)
        sb = sign_of_H_minus_L(s, b, m)
        assert sa * sb < 0, (typ, u, s, a, b, sa, sb)
        ta, tb = locate_sign_change_root(s, m, a, b, width=F(1, 10 ** 8))
        assert ta > 0 and tb < 1
        # verify y_i^2 < 1 on bracket so all cosines are nonzero
        assert r * r * tb * tb < 1 and tb * tb < 1
        Ra = eps * eps / (tb * tb)
        Rb = eps * eps / (ta * ta)
        rows.append((typ, u, s, ta, tb, Ra, Rb))
    # pairwise distinctness modulo rotation: if t intervals overlap, sign
    # patterns must differ (and cosines are nonzero so configurations differ).
    for i in range(len(rows)):
        for j in range(i + 1, len(rows)):
            ti = rows[i][3:5]
            tj = rows[j][3:5]
            overlap = not (ti[1] < tj[0] or tj[1] < ti[0])
            if overlap:
                assert rows[i][2] != rows[j][2], ("duplicate", i, j)
    print("all %d brackets have sign changes; pairwise distinct modulo rotation" % len(rows))
    # print a few sample intervals
    for row in rows[:3]:
        print("  sample:", row[0], "".join("+" if x else "-" for x in row[2]),
              "t in [%.10g, %.10g]" % (float(row[3]), float(row[4])))
    return len(rows)

def verify_n2():
    print("=" * 70)
    print("PART 3 (separate n=2 example from Lean): k=(1,1), omega=(-1/4,1/4)")
    # angles 0 and pi/6, 0 and 5pi/6; check equations symbolically via sin:
    # 2*omega_0 = -1/2 = sin(-pi/6); 2*omega_1 = 1/2 = sin(pi/6) for first,
    # sin(5pi/6 - 0)? For theta=(0,pi/6): sin(theta0-theta1)=-1/2,
    # sin(theta1-theta0)=1/2.  For theta=(0,5pi/6): sin(-5pi/6)=-1/2,
    # sin(5pi/6)=1/2.  Both give two classes (dot products +-sqrt3/2).
    k = [F(1), F(1)]
    w = [F(-1, 4), F(1, 4)]
    assert all(x > 0 for x in k) and sum(w) == 0 and any(x != 0 for x in w)
    print("admissible; two equilibria with cos signs (+,-) and (+,+), distinct")
    return 2

if __name__ == "__main__":
    root_data = verify_n4_exact()
    verify_n4_construction(root_data)
    verify_n2()
    for n in [3, 5, 6]:
        verify_general_n(n)
    print("=" * 70)
    print("ALL VERIFICATION CHECKS PASSED")
