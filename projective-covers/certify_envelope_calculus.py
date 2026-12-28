#!/usr/bin/env python3
"""Exact rational certificate checks for the envelope theorem of the paper.

Everything in this script is exact integer/Fraction arithmetic.  No floating
point values are used for any decision.
"""
from fractions import Fraction as F
from math import comb


# ---------------------------------------------------------------------------
# Exact rational intervals for logarithms
# ---------------------------------------------------------------------------
def log_interval(n, terms=90):
    """Return rigorous Fraction lower/upper bounds for ln(n), n >= 2.

    Uses ln(n) = 2 * sum_{m>=0} x^(2m+1)/(2m+1), x=(n-1)/(n+1).
    All terms are positive.  The tail after `terms` terms is bounded by the
    next term divided by 1-x^2.
    """
    assert n >= 2
    x = F(n - 1, n + 1)
    x2 = x * x
    s = F(0)
    p = x  # x^(2m+1)
    for m in range(terms):
        s += 2 * p / (2 * m + 1)
        p *= x2
    # next term is m=terms
    next_term = 2 * p / (2 * terms + 1)
    tail = next_term / (1 - x2)
    return s, s + tail


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.lo = F(lo)
        self.hi = F(hi)

    def __add__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Iv(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Iv) else Iv(o)
        vals = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, c):
        assert not isinstance(c, Iv)
        c = F(c)
        assert c > 0
        return Iv(self.lo / c, self.hi / c)

    def __pow__(self, k):
        assert isinstance(k, int) and k >= 0
        r = Iv(1)
        for _ in range(k):
            r = r * self
        return r


def main():
    out = []
    log_ivs = {}
    for n in range(2, 9):
        lo, hi = log_interval(n)
        log_ivs[n] = (lo, hi)
        out.append(f"ln({n}) interval width < {float(hi-lo):.2e}")

    # Convenient certified decimal rational boxes used in the write-up.
    boxes = {
        2: (F(6931, 10000), F(6932, 10000)),
        3: (F(10986, 10000), F(10987, 10000)),
        5: (F(16094, 10000), F(16095, 10000)),
        7: (F(19459, 10000), F(19460, 10000)),
    }
    for n, (lo, hi) in boxes.items():
        real_lo, real_hi = log_ivs[n]
        assert lo <= real_lo <= real_hi <= hi, n
    out.append("chosen rational log boxes verified against atanh series enclosures")

    # Derived boxes.
    l2 = Iv(*boxes[2]); l3 = Iv(*boxes[3]); l5 = Iv(*boxes[5]); l7 = Iv(*boxes[7])
    ln = {2: l2, 3: l3, 4: l2 * 2, 5: l5, 6: l2 + l3, 7: l7, 8: l2 * 3}

    # Elementary log inequalities used in Lemma 1/2/3.
    assert ln[5].lo > F(8, 5)
    assert ln[5].hi < F(33, 20)
    assert ln[6].lo > F(5, 3)
    assert ln[6].hi < F(109, 60)
    assert ln[7].lo > F(13, 7)
    assert ln[7].hi < 2
    out.append("all rational log bounds used in the write-up pass")

    # -----------------------------------------------------------------------
    # Lemma 2, M=5,6,7: ceiling lower bounds checked exactly for finite k.
    # M*(1-b/k)^(k-1) < 1, b=(C+1)/M.
    # -----------------------------------------------------------------------
    for k in [2, 3]:
        val = F(5) * (1 - F(9, 5) / k) ** (k - 1)
        assert val < 1
    for k in range(2, 16):
        val = F(6) * (1 - F(11, 6) / k) ** (k - 1)
        assert val < 1
    # k>=4 (M=5) and k>=16 (M=6) were handled analytically; record the
    # rational endpoint bounds explicitly.
    assert F(33, 20) - F(9, 5) + F(9, 50) / 4 + F(81, 50) / 16 < 0
    assert F(109, 60) - F(11, 6) + F(11, 72) / 16 + F(121, 72) / 256 < 0
    out.append("Lemma 2 finite exact ceiling checks and tail rational bounds pass")

    # -----------------------------------------------------------------------
    # Step C polynomial certificates: U_3(r) <= 8/5 for r>=5 and
    # U_4(r) <= 8/5 for r>=5.  We store the integer numerator polynomials
    # Q(r) = 5*(6 C D^3 - numU) (positive for r>=5), shifted to r=5+s.
    # -----------------------------------------------------------------------
    def pm(a, b):
        r = [F(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return r

    def pa(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0))
                for i in range(n)]

    def ps(a, c):
        return [x * c for x in a]

    def shift_poly(P, c):
        n = len(P) - 1
        out = [F(0)] * (n + 1)
        for i, coef in enumerate(P):
            for j in range(i + 1):
                out[j] += coef * comb(i, j) * (F(c) ** (i - j))
        return out

    def cert_U(N, D):
        D2 = pm(D, D); D3 = pm(D2, D)
        N2 = pm(N, N)
        inner = pa(pa(ps(pm(N, D2), 6), ps(pm(N2, D), -3)),
                   ps(pm(N2, N), 2))
        numU = [F(0)] + inner  # r * inner
        # U = numU/(6 D^3); 8/5-U = (48/5 D^3 - numU)/(6 D^3).
        P = pa(ps(D3, F(48, 5)), ps(numU, -1))
        Q = ps(P, 5)  # integer coefficients
        return Q, shift_poly(Q, 5)

    # x=3: v=(4r-3)/(3r^2-4r), N=-3+4r, D=-4r+3r^2
    Q3, S3 = cert_U([F(-3), F(4)], [F(0), F(-4), F(3)])
    # x=4: v=(3r-2)/(2r^2-3r), N=-2+3r, D=-3r+2r^2
    Q4, S4 = cert_U([F(-2), F(3)], [F(0), F(-3), F(2)])
    assert all(c > 0 for c in S3) and all(c > 0 for c in S4)
    S3_int = [int(c) for c in S3]
    S4_int = [int(c) for c in S4]
    assert all(c > 0 for c in S3_int) and all(c > 0 for c in S4_int)
    out.append("Step C polynomial certificates Q3, Q4 positive on r>=5")
    out.append(f"  Q3(5+s) coeffs (ascending) = {S3_int}")
    out.append(f"  Q4(5+s) coeffs (ascending) = {S4_int}")

    # -----------------------------------------------------------------------
    # Finite rational checks in Step C.
    # -----------------------------------------------------------------------
    assert 4913 < 5000  # (17/10)^3 < 5
    assert 73 ** 3 > 3 * 50 ** 3  # (73/50)^3 > 3
    assert F(6, 5) ** 4 > 2
    assert F(3, 2) ** 4 > 5
    assert 27 < F(256, 9)  # 3*sqrt(3) < 16/3
    assert 1600 > 1331  # 25 > (11/4)^3
    assert 720 > 529    # 12*sqrt(5) > 23
    assert 2 > F(16, 9) # sqrt(2)>4/3
    assert 2 > F(25, 36)  # sqrt(2)>5/6
    out.append("Step C finite rational/radical checks pass")

    # -----------------------------------------------------------------------
    # Step D: certificate via degree-4 Taylor lower polynomial L(t) and
    # Bernstein positivity on [0,1] after t=u/2.
    # -----------------------------------------------------------------------
    pairs = [(3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4)]
    stepD_rows = []
    for x, y in pairs:
        M = x + y
        a = ln[M]
        b = ln[y] if y > 1 else Iv(0)
        # Coefficients of L(t)=D0+C1 t+C2 t^2+C3 t^3+C4 t^4
        D0 = a * M - b * y - M - (x - 2)
        C1 = a * M + (b ** 2 * y - a ** 2 * M) / 2
        C2 = (a ** 3 * M - b ** 3 * y) / 6 - (a ** 2 * M) / 2
        C3 = (a ** 3 * M) / 6 - (a ** 4 * M) / 24
        C4 = -(a ** 4 * M) / 24
        # Substitute t=u/2: d_k=C_k/2^k.
        d = [D0, C1 / 2, C2 / 4, C3 / 8, C4 / 16]
        # Power-to-Bernstein degree 4:
        # b_j = sum_{k<=j} d_k * C(j,k)/C(4,k)
        bern = []
        for j in range(5):
            s = Iv(0)
            for k in range(j + 1):
                s = s + d[k] * F(comb(j, k), comb(4, k))
            assert s.lo > F(3, 40), (x, y, j, s.lo, s.hi)
            bern.append(s.lo)
        stepD_rows.append((x, y, [float(v) for v in bern], [str(v) for v in bern]))

    out.append("Step D Bernstein lower bounds all strictly positive:")
    for x, y, fl, exact in stepD_rows:
        out.append(f"  ({x},{y}): " + ", ".join(f"{v:.6f}" for v in fl))

    print("\n".join(out))
    print("ALL EXACT CERTIFICATE CHECKS PASSED")


if __name__ == "__main__":
    main()
