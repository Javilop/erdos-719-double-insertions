"""Section 9. Two targets and one book, including the double hit."""
from collections import Counter
from itertools import combinations

U, T, S = map(frozenset, ((0,1,2,3), (1,2,3,4), (0,2,3,5)))


def hit(p, q):
    return len(p & q) >= 3


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify():
    counts = Counter()
    # A row hitting either target uses at most one new point, renamed 6.
    # Any lost tip belongs to T or S because the base was bought.
    for row in combinations(range(7), 4):
        v = frozenset(row)
        if hit(v, U) or not (hit(T, v) or hit(S, v)):
            continue
        for d in row:
            h = v - {d}
            if h <= T or h <= S:
                continue
            for e, f in combinations(sorted((T | S) - v), 2):
                pages = (h | {e}, h | {f})
                if any(hit(U, p) for p in pages):
                    continue
                if any(not (hit(T, p) or hit(S, p)) for p in pages):
                    continue
                counts["two losses"] += 1
                for a, b in ((T, S), (S, T)):
                    if not all(hit(a, p) for p in pages):
                        continue
                    counts["double hit"] += 1
                    check(a == (a & h) | {e, f} and len(a & h) == 2, "double shape")
                    check(not hit(a, v) and hit(b, v), "ownership")
                    check(len(a & h & U) == 1 and U - v == {e, f}, "two tips")
                    check(len(b - v) == 1 and b - v <= {e, f}, "added point")
                    check(sum(hit(b, p) for p in pages) == 1, "other target")
                # For a two-tip book some target meets V and a page.
                # The forbidden pair then forces a payment covering that target.
                witnesses = [a for a in (T,S) if hit(a, v) and any(hit(a,p) for p in pages)]
                check(witnesses, "no primary hit")
                for a in witnesses:
                    check(any((v - {b,c}) | {e,f} == U and v - {b} <= a
                              for b in h for c in h if b != c), "forbidden payment")
    return counts


if __name__ == "__main__":
    result = verify()
    check(result == {"double hit": 4, "two losses": 6}, "unexpected coverage")
    print(sorted(result.items()))
