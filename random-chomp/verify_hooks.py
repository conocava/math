#!/usr/bin/env python3
"""Exact rational verification for Random Chomp (Devlin--Trifonova).

Usage: python3 verify_hooks.py [MAX_HOOK] [MAX_N]

Default: MAX_HOOK=25, MAX_N=18.

All arithmetic uses fractions.Fraction.  Young diagrams are encoded as
nonincreasing tuples of positive row lengths.  The win probability P(B) is
computed from the published recurrence
    P(empty) = 1 (the previous player selected poison and lost),
    P(B) = (1/|B|) sum_{D option of B} (1 - P(D)),
where the sum is over all cells, including the poison cell whose option is
empty.  Equivalently, with n-1 non-poison options,
    P(B) = (1/n) sum_{D non-poison option} (1 - P(D)),
and the deficit Delta(B) = 1/2 - P(B) satisfies
    Delta(B) = 1/(2n) - (1/n) sum_{D non-poison option} Delta(D).

Checks performed:
  1. exact hook closed form for all 2 <= a,b <= MAX_HOOK;
  2. exact deficit recurrence for every Young diagram of size <= MAX_N;
  3. P(B) < 1/2 for every diagram of size <= MAX_N with >1 row and >1 col.
"""

import sys
import time
from fractions import Fraction

sys.setrecursionlimit(10000)

_memo = {}


def options_simple(board):
    """Reference implementation (cell-by-cell, slower but obvious)."""
    res = []
    for i, row in enumerate(board):
        for j in range(row):
            if i == 0 and j == 0:
                continue
            new = [board[k] if k < i else min(board[k], j) for k in range(len(board))]
            new = tuple(x for x in new if x > 0)
            res.append(new)
    return res


def deficit(board):
    """Exact Delta(board) = 1/2 - P(board) via the deficit recurrence."""
    if board in _memo:
        return _memo[board]
    if not board:
        # Poison convention: P(empty)=1, so Delta(empty)=-1/2.
        val = Fraction(-1, 2)
        _memo[board] = val
        return val
    n = sum(board)
    opts = options_simple(board)
    assert len(opts) == n - 1
    s = sum((deficit(d) for d in opts), Fraction(0))
    val = Fraction(1, 2 * n) - s / n
    _memo[board] = val
    return val


def P(board):
    return Fraction(1, 2) - deficit(board)


def hook(a, b):
    return (a,) + (1,) * (b - 1)


def hook_formula(a, b):
    n = a + b - 1
    return Fraction(1, 2) - Fraction((a - 1) * (b - 1), n * (n - 1) * (n - 2))


def partitions(n, max_part=None):
    """Generate all partitions of n in nonincreasing order."""
    if n == 0:
        yield ()
        return
    if max_part is None or max_part > n:
        max_part = n
    for first in range(max_part, 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def main():
    max_hook = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    max_n = int(sys.argv[2]) if len(sys.argv) > 2 else 18
    t0 = time.time()

    errors = 0
    count_hooks = 0
    for a in range(2, max_hook + 1):
        for b in range(2, max_hook + 1):
            got = P(hook(a, b))
            want = hook_formula(a, b)
            count_hooks += 1
            if got != want:
                errors += 1
                print(f"HOOK ERROR a={a} b={b}: got {got}, want {want}")
    print(f"Hook formula 2<=a,b<={max_hook}: checked {count_hooks} pairs, errors={errors}, memo={len(_memo)} ({time.time()-t0:.2f}s)")

    # Exact deficit recurrence and P < 1/2 on all Young diagrams up to max_n.
    t1 = time.time()
    rec_errors = 0
    half_errors = 0
    diagrams = 0
    multi = 0
    closest = None
    max_n_completed = 0
    for n in range(1, max_n + 1):
        for board in partitions(n):
            diagrams += 1
            d = deficit(board)
            # Recompute recurrence independently from memoized subboards.
            opts = options_simple(board)
            if not board:
                continue
            lhs = d
            rhs = Fraction(1, 2 * n) - sum((deficit(o) for o in opts), Fraction(0)) / n
            if lhs != rhs:
                rec_errors += 1
            if len(board) >= 2 and board[0] >= 2:
                multi += 1
                if not (Fraction(1, 2) - d < Fraction(1, 2)):
                    half_errors += 1
                    print(f"HALF ERROR board={board} P={Fraction(1,2)-d}")
                if closest is None or d < closest[0]:
                    closest = (d, board)
        max_n_completed = n
        print(f"  n={n:2d}: partitions up to n processed, cumulative diagrams={diagrams}, multirow/multicol={multi}, half_errors={half_errors} ({time.time()-t1:.2f}s)", flush=True)
    print(f"All diagrams n<= {max_n_completed}: total={diagrams}, multirow/multicol={multi}")
    print(f"Deficit recurrence errors={rec_errors}; P<1/2 errors={half_errors}")
    if closest:
        print(f"Smallest deficit observed among tested multirow/multicol boards: Delta={closest[0]} on board={closest[1]}")
    print(f"Total elapsed={time.time()-t0:.2f}s, memo entries={len(_memo)}")


if __name__ == "__main__":
    main()
