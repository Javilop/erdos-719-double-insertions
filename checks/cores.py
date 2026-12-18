"""Independent check by minimal counterexamples. Python 3.10+."""
from itertools import combinations, product

U, T, S = map(frozenset, ((0,1,2,3), (1,2,3,4), (0,2,3,5)))
FIXED = frozenset(range(6))


def hit(a, b):
    return len(a & b) >= 3


def avoid(a, others):
    return not any(hit(a, b) for b in others)


def owner_lists():
    # Build the packing first. A support row can add at most one point
    # outside FIXED. Order by intersections with the two targets, without
    # using the extra point. Distinct rows have different keys.
    def key(v):
        return tuple(sorted(v & T)), tuple(sorted(v & S))

    candidates = []
    for c in combinations(range(12), 4):
        v = frozenset(c)
        if not hit(v, U) and (hit(v,T) or hit(v,S)):
            if len(v - FIXED) > 1:
                raise AssertionError(v)
            candidates.append(v)
    order = sorted(candidates, key=key)

    def visit(i, rows, free):
        yield rows, free
        for j in range(i, len(order)):
            v = order[j]
            if max(v) > free or not avoid(v, rows):
                continue
            if len(rows) == 6 or (rows and key(rows[-1]) == key(v)):
                raise AssertionError(rows + (v,))
            yield from visit(j + 1, rows + (v,), free + (free in v))
    yield from visit(0, (), 6)


def menus(v, others, ground):
    targets = tuple(t for t in (T,S) if hit(v,t))
    primary = targets[0]
    ordinary, auxiliary = set(), set()
    by_base = {}
    for y in sorted(ground - v):
        same_tip = []
        for p in sorted(v):
            base = v - {p}
            q = base | {y}
            if not avoid(q, others):
                continue
            if not hit(q, primary):
                same_tip.append(q)
            if avoid(base, (T,S)):
                by_base.setdefault(base, []).append(q)
        for group in combinations(same_tip, 3):
            ordinary.add(frozenset(q for q in group if avoid(q, (T,S))))
        for group in combinations(same_tip, 2):
            live = frozenset(q for q in group if avoid(q, (T,S)))
            if len(targets) == 1 or live:
                auxiliary.add(live)
    for group in by_base.values():
        for pair in combinations(group, 2):
            options = frozenset(q for q in pair if avoid(q, (T,S)))
            if options:
                auxiliary.add(options)
    return ordinary, auxiliary


def choice(menus):
    if not menus:
        return True
    menu, *rest = menus
    for q in menu:
        if choice([tuple(p for p in later if not hit(p,q)) for later in rest]):
            return True
    return False


def blockable(menu, outside):
    # A necessary condition for an inclusion-minimal bad list.
    # Dropping this row permits a selection. Such a selection must block
    # each option here. Drop all avoidance constraints between its terms.
    total = (1 << len(menu)) - 1
    possible = {0}
    for alternatives in outside:
        masks = {sum(1 << j for j,q in enumerate(menu) if hit(q,b))
                 for b in alternatives}
        possible = {old | mask for old in possible for mask in masks}
        if total in possible:
            return True
    return total in possible


def reduce_lists(lists):
    while all(lists):
        unions = [set().union(*domain) for domain in lists]
        reduced = [{m for m in domain
                    if blockable(m, unions[:i] + unions[i+1:])}
                   for i,domain in enumerate(lists)]
        if reduced == lists:
            return lists
        lists = reduced
    return []

def run():
    counts = [[0]*4 for _ in range(7)]
    for rows, free in owner_lists():
        n = len(rows)
        counts[n][0] += 1
        # Merge tips outside the rows and fixed points into two new
        # symbols, keeping the two tips of the possible book distinct.
        ground = frozenset(range(free+2))
        options = [menus(v, (U,)+rows[:i]+rows[i+1:], ground)
                   for i,v in enumerate(rows)]
        for special in range(-1,n):
            counts[n][1] += 1
            lists = [d[int(i == special)] for i,d in enumerate(options)]
            if not all(lists):
                continue
            if n:
                lists = reduce_lists(lists)
                if not lists:
                    continue
            counts[n][2] += 1
            for profile in product(*lists):
                counts[n][3] += 1
                if not choice(profile):
                    raise AssertionError((rows, profile))

    print('cores: rows owners positions surviving profiles')
    for n, line in enumerate(counts):
        print('cores:', n, *line)


if __name__ == '__main__':
    run()
