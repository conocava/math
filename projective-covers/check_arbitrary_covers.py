"""Exhaustive checks of Theorem 1 and equality classification in P^2(F_q)."""
import itertools, json
from pathlib import Path

def projective_points(q):
    out=[]
    for v in itertools.product(range(q), repeat=3):
        if not any(v): continue
        first=next(x for x in v if x)
        if first==1: out.append(v)
    return out

def inv(x,q): return pow(x%q, q-2, q)

def key_off(p, t, q):
    o = tuple(p[i] for i in range(3) if i != t)
    if not any(o):
        return None  # axis e_t: pi_t undefined, no condition
    first = next(x for x in o if x)
    c = inv(first, q)
    return tuple((x*c)%q for x in o)

def is_k_cover(D, k, q):
    for p in D:
        for t in range(3):
            kp = key_off(p, t, q)
            if kp is None:
                continue
            cnt = sum(1 for u in D if key_off(u, t, q) == kp)
            if cnt < k:
                return False
    return True

def is_zero_free(D):
    return all(all(x != 0 for x in p) for p in D)

def min_cover(q, k):
    pts = projective_points(q)
    M = len(pts)
    best = None
    best_sets = []
    for mask in range(1, 1<<M):
        size = mask.bit_count()
        if best is not None and size > best:
            continue
        D = [pts[i] for i in range(M) if mask >> i & 1]
        if is_k_cover(D, k, q):
            if best is None or size < best:
                best = size; best_sets = [D]
            elif size == best:
                best_sets.append(D)
    return best, M, best_sets

if __name__ == "__main__":
    out={"covers":{}, "equality":{}}
    for q,k in [(2,2),(2,3),(3,2),(3,3)]:
        best,M,sets=min_cover(q,k)
        out["covers"][f"q{q}_k{k}"]={
            "min_size":best, "points":M, "bound":k**2,
            "ok":(best is None or best>=k**2)}
        if best is not None and best==k**2:
            out["equality"][f"q{q}_k{k}"]={
                "num_min_covers":len(sets),
                "all_min_covers_zero_free":all(is_zero_free(D) for D in sets),
                "sizes_zero_free":[len(D) for D in sets if is_zero_free(D)],
            }
        print(q,k,best,M,k**2)
    print(json.dumps(out["equality"],indent=2))
    Path(__file__).with_name("arbitrary_covers.json").write_text(json.dumps(out,indent=2)+"\n")
