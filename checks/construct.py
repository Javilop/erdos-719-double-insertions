"""Construct a face cover as in Theorem 2 of the accompanying article.

Input: iterables of distinct four-sets of integers and a maximum packing.
Maximality by size is a hypothesis, not a result of this procedure.
All output faces, the budget and the cover are checked by inclusion.
"""
from collections import deque
from itertools import combinations


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def key(a):
    return tuple(sorted(a))


def only(a):
    check(len(a) == 1, "expected one point")
    return next(iter(a))


def meet(a, b):
    return len(a & b) >= 3


def faces(row):
    return {row - {x} for x in row}


def pair_pay(rows):
    a = sorted(rows, key=key)
    pay = {s & t for s, t in zip(a[::2], a[1::2])}
    if len(a) % 2:
        pay.add(a[-1] - {min(a[-1])})
    return pay


def regular(v, alts, packing, family, cheap):
    """Return payments, whether this is auxiliary, and savings from 3."""
    holes = {only(v - p) for p in alts}
    tips = {only(p - v) for p in alts}
    check(len(alts) >= 2, "outside W we need at least two private members")
    check(not cheap or len(holes) == 3, "the discount needs three marks")
    if len(holes) >= 2:
        z = v | {only(tips)}
        if len(holes) == 4:
            return pair_pay(z - {a} for a in z), False, 0
        if cheap:
            return pair_pay(alts | {v}), True, 1
        marked = {v - {b} for b in holes}
        if len(holes) == 3:
            return marked, False, 0
        if not any(z - {a} in family for a in v - holes):
            return marked, True, 1
        return marked | {z - (v - holes)}, True, 0

    h = v - holes
    if len(tips) >= 3:
        return {h}, True, 2
    forbidden = set()
    for b,c in combinations(sorted(h), 2):
        if (v - {b,c}) | tips in packing:
            forbidden.update((b,c))
    if not forbidden:
        return {h}, True, 2
    check(h - forbidden, "no safe omission at a double book")
    return faces(v) - {v - {min(h - forbidden)}}, True, 0


def assign(wants):
    """Alternating paths for a system of distinct representatives."""
    used = {}
    for start in sorted(wants):
        visit = {start}
        via = {}
        q = deque([start])
        target = None
        while q and target is None:
            v = q.popleft()
            for group in sorted(wants[v]):
                if group in via:
                    continue
                via[group] = v
                if group not in used:
                    target = group
                    break
                x = used[group]
                if x not in visit:
                    visit.add(x)
                    q.append(x)
        check(target is not None, "no distinct endpoints")
        inv = {v: g for g, v in used.items()}
        while True:
            x = via[target]
            used[target] = x
            if x == start:
                break
            target = inv[x]
    check(set(used.values()) == set(wants), "missing edge")
    return used


def prescribe(active, residual, owners, specified):
    """Each prescribed pair is a pair of points to delete separately."""
    if specified is not None:
        chosen = {frozenset(k): frozenset(v) for k,v in specified.items()}
        check(set(chosen) == active, "need a prescription at each active row")
        check(all(len(x) == 2 and x <= u for u,x in chosen.items()),
              "two distinct points of the row required")
        return chosen
    ordered = sorted(active, key=key)
    index = {v:i for i,v in enumerate(ordered)}
    edges = set()
    for t in residual:
        a = sorted(index[v] for v in owners[t] & active)
        if len(a) >= 2:
            edges.add(tuple(a[:2]))
    heads = assign({p: p for p in edges})
    chosen = {u:frozenset(sorted(u)[:2]) for u in active}
    for i,edge in heads.items():
        j = only(set(edge)-{i})
        chosen[ordered[i]] = ordered[i] - ordered[j]
    return chosen


def check_components(active, regular_rows, private, aux):
    """Full local collision graphs, independently of target selection."""
    for u in active:
        candidates = {v for v in regular_rows if len(u & v) == 2}
        if len(candidates & aux) <= 1:
            continue
        while candidates:
            start = candidates.pop()
            queue = [start]
            for v in queue:
                nxt = {w for w in candidates
                       if any(meet(p,q) for p in private[v] for q in private[w])}
                queue.extend(nxt)
                candidates -= nxt
            check(len(set(queue) & aux) <= 1, "two auxiliaries in a component")


def residual_members(family, paid):
    return {t for t in family if not faces(t) & paid}


def cover(family, packing, w, discard=(), discount=(), prescribed=None, stats=None):
    f, m, w, b, d = [set(map(frozenset, cols))
                      for cols in (family, packing, w, discard, discount)]
    check(all(len(t) == 4 for t in f), "need four-sets")
    check(b <= w <= m <= f and d <= m-w, "check W, B and discounts")
    index = {}
    for u in m:
        for face in faces(u):
            check(face not in index, "not a packing")
            index[face] = u
    owners = {t: {index[g] for g in faces(t) if g in index} for t in f}
    check(all(owners.values()), "packing does not even meet every member")
    private = {u: set() for u in m}
    for t in f-m:
        if len(owners[t]) == 1:
            private[only(owners[t])].add(t)
    check(all(meet(p,q) for ps in private.values() for p,q in combinations(ps,2)),
          "two avoiding private members")
    paid = {g for u in b for g in faces(u)}
    aux = set()
    savings = 0
    for v in m-w:
        cost, is_aux, gain = regular(v, private[v], m, f, v in d)
        check(len(cost) == 3-gain, "wrong local price")
        paid.update(cost)
        savings += gain
        if is_aux:
            aux.add(v)
    active = w-b
    check_components(active, m-w, private, aux)
    left = residual_members(f, paid)
    plan = prescribe(active, left, owners, prescribed)
    paid.update(u-{a} for u in active for a in plan[u])
    local = {u: [] for u in active}
    for t in residual_members(f, paid):
        q = owners[t] & w
        check(len(q) == 1 and q <= active, "a cross member has escaped")
        local[only(q)].append(t)

    for u, members in local.items():
        if members:
            common = set.intersection(*(set(t) for t in members))
            check(len(common) >= 3, "no common triple")
            paid.add(frozenset(sorted(common)[:3]))
    bound = 3*len(m)+len(b)-savings
    check(len(paid) <= bound, "budget exceeded")
    check(all(len(g) == 3 for g in paid), "payment size")
    check(not residual_members(f, paid), "missed a member")
    if stats is not None:
        stats.update(bound=bound, savings=savings, auxiliaries=len(aux),
                     late=sum(map(len, local.values())), active=len(active))
    return paid
