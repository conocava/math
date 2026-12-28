#!/usr/bin/env python3
"""Independent exact brute force for Version B of multi-pile oooooob.

Usage: python3 verify_gq.py [MAX_Q]

The program solves the normal-play game in pile coordinates on sorted
multisets (nonincreasing positive integer tuples).  A move is either:
  UNI: subtract 1 from one positive pile (deleting a pile of size 1), or
  ALL: subtract 1 from every positive pile (deleting piles of size 1).

It verifies that G_q = (q^q, (q-1)^q) is a P-position for every
2 <= q <= MAX_Q (default 7), reports the odd-pile count, the minimum pile
size, ceil(2q/3), and checks whether q violates the published odd-pile
condition of Conjecture 2.1 (step-2 reading) and the literal Lean
AllowedOddCount predicate.  It also records which q already satisfy the
minimum-pile hypothesis min(pile) > ceil(2q/3).
"""

import sys
import time

sys.setrecursionlimit(10000)


def pile_options(state):
    """All distinct legal successors of a sorted nonincreasing positive tuple."""
    opts = set()
    if not state:
        return opts
    # ALL: decrement every pile, deleting zeros.
    all_move = tuple(x - 1 for x in state if x > 1)
    opts.add(all_move)
    # UNI: decrement one copy of each distinct pile height.
    prev = None
    for i, a in enumerate(state):
        if a == prev:
            continue
        prev = a
        rest = list(state)
        rest.pop(i)
        if a > 1:
            rest.append(a - 1)
        rest.sort(reverse=True)
        opts.add(tuple(rest))
    return opts


_memo = {}


def is_P(state):
    if state in _memo:
        return _memo[state]
    # A position is P iff it has no option that is P.
    val = True
    for nxt in pile_options(state):
        if is_P(nxt):
            val = False
            break
    _memo[state] = val
    return val


def Gq(q):
    return tuple([q] * q + [q - 1] * q)


def ceil_div3(n):
    return (n + 2) // 3


def allowed_published(k, odd):
    """Conjecture 2.1 as published: upper ranges are step 2."""
    if k % 2 == 1:
        return odd % 2 == 0 and odd < k
    if k % 4 == 0:
        if odd % 2 == 0 and odd <= k // 2 - 2:
            return True
        return odd % 2 == 1 and k // 2 + 1 <= odd <= k - 1
    # k == 2 (mod 4)
    if odd % 2 == 0 and odd <= k // 2 - 1:
        return True
    return odd % 2 == 1 and k // 2 + 2 <= odd <= k - 1


def allowed_lean_literal(k, odd):
    """AllowedOddCount in Oooooob.lean, transcribed verbatim."""
    if k % 2 == 1:
        return odd % 2 == 0 and odd < k
    if k % 4 == 0:
        return ((odd % 2 == 0 and odd <= k // 2 - 2)
                or (k // 2 + 1 <= odd <= k - 1))
    return ((odd % 2 == 0 and odd <= k // 2 - 1)
            or (k // 2 + 2 <= odd <= k - 1))


def main():
    max_q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    print(f"Verifying G_q for q = 2..{max_q}")
    print("q  k=2q  total  P?   odd  min  ceil(2q/3)  min>ceil?  pub_allowed  lean_allowed  states")
    first_even_failure = None
    for q in range(2, max_q + 1):
        t0 = time.time()
        _memo.clear()
        g = Gq(q)
        p = is_P(g)
        total = sum(g)
        odd = sum(1 for x in g if x % 2 == 1)
        mn = min(g)
        k = 2 * q
        c3 = ceil_div3(k)
        hyp = mn > c3
        pub = allowed_published(k, odd)
        lean = allowed_lean_literal(k, odd)
        dt = time.time() - t0
        print(f"{q}  {k:4d}  {total:5d}  {str(p):5s}  {odd:3d}  {mn:3d}  {c3:10d}  {str(hyp):9s}  {str(pub):11s}  {str(lean):12s}  {len(_memo)} ({dt:.2f}s)", flush=True)
        if k % 2 == 0 and p and hyp and not pub:
            if first_even_failure is None:
                first_even_failure = (q, k, g)
    if first_even_failure:
        q, k, g = first_even_failure
        print(f"First even-k counterexample from this family: k={k}, q={q}, G_q={g}")
    else:
        print("No even-k counterexample found in the tested range.")


if __name__ == "__main__":
    main()
