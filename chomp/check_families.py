#!/usr/bin/env python3
"""Finite checks of the two-row lemma, the hook-section recurrence and the closed forms.

Usage: python3 check_families.py

  1. Two-row boards: (a,b) with a >= b >= 1 is a P-position iff a = b+1, for all a <= 120.
  2. Hook sections: Lambda_mu(a,b) is a P-position iff b = sigma_mu(a), where sigma is computed
     from the mex recurrence, for all cores mu with at most 4 cells and 0 <= a,b <= 7.
  3. Closed forms: sigma_(p) = f_p for p <= 25, a <= 159, and the formula for sigma_(p,1)
     for p <= 15, a <= 99, both against the recurrence.

P-positions are decided by a solver that uses only the rules of the game.  Standard library only.
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(100000)


def bite(b, i, j):
    """Remove all cells (r,c) with r >= i and c >= j (indices from 0)."""
    return tuple(x for x in b[:i] + tuple(min(x, j) for x in b[i:]) if x)


@lru_cache(None)
def is_p(b):
    """The player to move loses: no legal bite leads to a P-position.  Cell (0,0) is poison."""
    return not any(is_p(bite(b, i, j)) for i in range(len(b)) for j in range(b[i]) if (i, j) != (0, 0))


def partitions(n, m):
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


SIGMA = {}


def sigma(mu, a):
    """The mex recurrence of the hook-section theorem.  In the paper rows and columns count from 1."""
    s = SIGMA.setdefault(mu, [])
    while len(s) <= a:
        x = len(s)
        blocked = set(s)
        for r in range(1, len(mu) + 1):
            for c in range(1, min(mu[r - 1], x) + 1):
                v = sigma(bite(mu, r - 1, c - 1), x)
                if v >= r:
                    blocked.add(v)
        m = 0
        while m in blocked:
            m += 1
        s.append(m)
    return s[a]


def clamped(mu, a, b):
    rows = [a + 1] + [1 + min(mu[i] if i < len(mu) else 0, a) for i in range(b)]
    return tuple(rows)


def f(p, a):
    m = (p + 1) // 2
    if a == 0:
        return 0
    if a <= p:
        return a + (a + 1) // 2
    if a == p + 1:
        return 1
    if (a - p) % 2 == 0:
        return a + m
    return a - max(m, p - 1 - (a - p - 3) // 2)


def g(p, a):
    if a == 0:
        return 0
    if a <= p:
        return f(p, a) + 1
    if a == p + 1:
        return 1
    return f(p, a - 1) + 1


def main():
    n = 0
    for a in range(1, 121):
        for b in range(1, a + 1):
            assert is_p((a, b)) == (a == b + 1), (a, b)
            n += 1
    assert is_p((101, 100))
    print(f"two-row boards: {n} checked, including (101,100)")

    n = 0
    for size in range(5):
        for mu in partitions(size, size):
            for a in range(8):
                for b in range(8):
                    assert is_p(clamped(mu, a, b)) == (sigma(mu, a) == b), (mu, a, b)
                    n += 1
    print(f"hook sections: {n} choices of (mu, a, b) checked")

    n = 0
    for p in range(1, 26):
        for a in range(160):
            assert sigma((p,), a) == f(p, a), (p, a)
            n += 1
    print(f"closed form for the core (p): {n} values checked")

    n = 0
    for p in range(1, 16):
        for a in range(100):
            assert sigma((p, 1), a) == g(p, a), (p, a)
            n += 1
    print(f"closed form for the core (p,1): {n} values checked")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
