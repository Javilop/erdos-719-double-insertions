"""A short certificate search for Lemma 3 of vjnkh3.

Observe at most one row's actual list, then respond to each row separately.
The acceptance test checks positive witnesses only. No imports from the
other enumerations. Python 3.10+ without -O.
"""

from collections import Counter
from itertools import combinations as choose

if not __debug__:
    raise SystemExit("Run without -O")

U = frozenset((0, 1, 2, 3))
T = frozenset((1, 2, 3, 4))
S = frozenset((0, 2, 3, 5))


def avoids(a, b):
    return len(a & b) < 3


def row_patterns():
    # The pair (intersection with T, intersection with S) is a unique
    # position. Order positions by the intersection with the fixed six.
    fixed = frozenset(range(6))
    candidates = []
    for four in choose(range(12), 4):
        v = frozenset(four)
        if avoids(v, U) and (not avoids(v, T) or not avoids(v, S)):
            candidates.append(v)
    candidates.sort(key=lambda v: sorted(v & fixed))

    def extend(rows, start, n):
        yield rows, n
        for i in range(start, len(candidates)):
            v = candidates[i]
            if max(v) <= n and all(avoids(v, w) for w in rows):
                yield from extend(rows + (v,), i + 1, max(n, 1 + max(v)))
    yield from extend((), 0, 6)


def menus(v, rows, n):
    # Three kinds of menus. The two free book tips occupy n and n+1.
    # In all other cases, n alone suffices.
    result = {k: set() for k in ("ordinary", "special", "double")}
    a = S if avoids(v, T) else T
    shared = not avoids(v, T) and not avoids(v, S)

    def put(kind, options, needs_live):
        if any(not avoids(q, w) for q in options for w in (U,) + rows if w != v):
            return
        live = frozenset(q for q in options if avoids(q, T) and avoids(q, S))
        if live or not needs_live:
            result[kind].add(live)

    for y in set(range(n + 1)) - (v | a):
        options = [v - {p} | {y} for p in v & a]
        assert len(options) == 3
        put("ordinary", options, False)
        for short in choose(options, 2):
            put("special", short, shared)
    for h in map(frozenset, choose(v, 3)):
        if h <= T or h <= S:
            continue
        for e, f in choose(set(range(n + 1)) - v, 2):
            put("special", (h | {e}, h | {f}), True)
        put("double", (h | {n}, h | {n+1}), True)
    return result


def responses(todo):
    # Search for a set of representatives at each row meeting every menu.
    # Conflicts within one row are harmless. None is search failure.
    if not todo:
        return []
    i, options = min(todo, key=lambda x: len(x[1]))
    for q in sorted(options, key=sorted):
        rest = []
        for j, choices in todo:
            if j == i:
                if q not in choices:
                    rest.append((j, choices))
            else:
                rem = [x for x in choices if avoids(x, q)]
                if not rem:
                    break
                rest.append((j, rem))
        else:
            tail = responses(rest)
            if tail is not None:
                return [(i, q)] + tail
    return None


def witness(groups):
    choices = responses([(i, opts) for i, g in enumerate(groups) for opts in g])
    if choices is None:
        return False
    # The two obligations for an accepted certificate.
    for i, g in enumerate(groups):
        pool = {q for j, q in choices if i == j}
        assert all(pool & opts for opts in g)
    assert all(i == j or avoids(p, q) for (i, p), (j, q) in choose(choices, 2))
    return True


def certify(groups):
    if witness(groups):
        return 0, 1
    # The pivot is chosen before observing any of the lists.
    for i, g in sorted(enumerate(groups), key=lambda x: len(x[1])):
        if len(g) < 2:
            continue
        if all(witness(groups[:i] + [[opts]] + groups[i+1:]) for opts in g):
            return 1, len(g)
    raise RuntimeError("No one-row strategy found")


def main():
    rows_seen = Counter()
    count = Counter()
    tables = Counter()
    for rows, n in row_patterns():
        rows_seen[len(rows)] += 1
        one = [menus(v, rows, n) for v in rows]
        ordinary = [d["ordinary"] for d in one]
        extra = [menus(v, rows, n+1)["ordinary"] for v in rows]
        for i in range(-1, len(rows)):
            for mode in (["single"] if i == -1 else ["single", "double"]):
                groups = (ordinary if mode == "single" else extra).copy()
                if i != -1:
                    groups[i] = one[i]["special" if mode == "single" else "double"]
                if any(not g for g in groups):
                    continue
                q, number = certify(groups)
                count[mode, q] += 1
                tables[mode] += number
    print("Row patterns", sorted(rows_seen.items()))
    print("Cases by mode and number of questions", sorted(count.items()))
    print("Checked tables", sorted(tables.items()))
    assert [rows_seen[i] for i in range(7)] == [1, 11, 49, 130, 207, 189, 77]
    assert count == {("single", 0): 3024, ("single", 1): 374,
                     ("double", 0): 2650, ("double", 1): 84}
    assert tables == {"single": 15482, "double": 2818}
    # Two short lists, Section 12. Even the fully revealed problem fails.
    blocked = [[{frozenset((2, 4, 6, 7)), frozenset((2, 3, 6, 7))}],
               [{frozenset((2, 5, 6, 7)), frozenset((0, 2, 6, 7))}]]
    assert not witness(blocked)
    print("PASS")


if __name__ == "__main__":
    main()
