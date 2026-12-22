"""Section 9 from actual owner data, independent of the two §6 solvers."""
from collections import Counter
from itertools import combinations

U, T, S = map(frozenset, ((0, 1, 2, 3), (1, 2, 3, 4), (0, 2, 3, 5)))
KNOWN = U | T | S
POOL = frozenset(range(10))


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def hit(a, b):
    return len(a & b) >= 3


def live(q):
    return not hit(T, q) and not hit(S, q)


def legal(v, opts, typ):
    """Recognize §6 directly, without looking at how the options arose."""
    main = T if hit(T, v) else S
    shared = hit(T, v) and hit(S, v)
    if typ.startswith("book"):
        for p, q in combinations(opts, 2):
            h = p & q
            if (len(h) == 3 and h <= v and not (h <= T or h <= S)
                    and (p - h).isdisjoint(v) and (q - h).isdisjoint(v)
                    and (live(p) or live(q))):
                return True
        return False
    short = typ in {"two", "discount"}
    for chosen in combinations(opts, 2 if short else 3):
        tips = frozenset().union(*(p - v for p in chosen))
        holes = frozenset().union(*(v - p for p in chosen))
        if len(tips) != 1 or tips & (v | main):
            continue
        if short:
            if len(holes) == 2 and holes <= (v & main) and (not shared or any(map(live, chosen))):
                return True
        elif holes == v & main:
            return True
    return False


def rows():
    for points in combinations(sorted(POOL), 4):
        v = frozenset(points)
        if hit(v, U) or not (hit(v, T) or hit(v, S)):
            continue
        check(len(U & v) == 2 and len(v - KNOWN) <= 1, "owner geometry")
        if v - KNOWN <= {6}:
            yield v


def configurations(v):
    """Enumerate all marked-face shapes from §§3–4, before testing payments."""
    for tip in sorted(POOL - v):
        for size, typ in [(2, "two"), (3, "three"), (3, "discount"), (4, "four")]:
            for holes in combinations(sorted(v), size):
                opts = tuple((v - {p}) | {tip} for p in holes)
                missed = set()
                if any(hit(p, U) for p in opts):
                    missed.add("privacy")
                if typ in {"two", "three"}:
                    for p in holes:
                        if v - {p} <= T or v - {p} <= S:
                            missed.add("mark-" + typ)
                if size == 2:
                    # Buying the common face of the other two top rows if
                    # either of them occurs. T and S both occur.
                    if T <= v | {tip} or S <= v | {tip}:
                        missed.add("top")
                elif "privacy" not in missed:
                    # A fifth member through U would force U to touch V
                    # or a private row. This is a check, not a filter.
                    check(not (T <= v | {tip} or S <= v | {tip}), "fifth row")
                yield typ, opts, missed
    for d in sorted(v):
        h = v - {d}
        for size in (2, 3):
            for tips in combinations(sorted(POOL - v), size):
                opts = tuple(h | {z} for z in tips)
                missed = set()
                if any(hit(p, U) for p in opts):
                    missed.add("privacy")
                if h <= T or h <= S:
                    missed.add("base")
                if size == 2:
                    for b, c in combinations(sorted(h), 2):
                        if (v - {b, c}) | set(tips) == U:
                            if any(v - {j} <= z for j in (b, c) for z in (T, S)):
                                missed.add("forbidden")
                yield "book" + str(size), opts, missed


def main():
    counts = Counter()
    shared = Counter()
    bad = Counter()
    for v in rows():
        for typ, opts, missed in configurations(v):
            if len(missed) > 1:
                continue
            ok = legal(v, opts, typ)
            if missed:
                if not ok:
                    bad[next(iter(missed))] += 1
                continue
            check(ok, (v, typ, opts))
            counts[typ] += 1
            if hit(v, T) and hit(v, S):
                shared[typ] += 1
    check(sum(counts.values()) == 1242 and sum(shared.values()) == 92, "coverage")
    check(bad == {"base": 120, "forbidden": 6, "mark-three": 132, "mark-two": 132,
                  "privacy": 81, "top": 12}, "single-deletion controls")
    print("Owner menus", sorted(counts.items()))
    print("Shared owners", sorted(shared.items()))
    print("Invalid menus after dropping one rule", sorted(bad.items()))


if __name__ == "__main__":
    main()
