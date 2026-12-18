"""Direct checks of the hypotheses, the budget and the returned faces."""
from itertools import combinations
from random import Random
from construct import check, cover, key
from cores import choice, hit as contact, U, T, S


def hit(a, b):
    return sum(x in b for x in a) >= 3


def larger(f, r):
    # Include/exclude search on the actual family.
    def go(rows, left):
        while len(rows) >= left:
            if left == 1:
                return True
            first, *rows = rows
            if go([t for t in rows if not hit(first, t)], left-1):
                return True
        return False

    return go(sorted(f, key=key), r+1)


def direct(f, m, w, discount=(), **kw):
    stats = {}
    c = cover(f, m, w, discount=discount, stats=stats, **kw)
    check(len(c) <= 3*len(m)+len(kw.get("discard", ())), "budget")
    check(all(len(x) == 3 for x in c), "cardinality of face")
    check(all(any(x <= t for x in c) for t in f), "direct inclusion")
    check(len(c) <= stats["bound"], "budget with savings")
    return stats


def select_tests(f, m):
    # All choices of W and optional discounts giving at most one
    # auxiliary globally, with at most three active rows.
    p = {}
    marks = {}
    for u in m:
        p[u] = [t for t in f - m if hit(t, u)
                and all(not hit(t,v) for v in m-{u})]
        marks[u] = len({u - t for t in p[u]})
    for k in range(min(3,len(m))+1):
        for vertices in combinations(sorted(m,key=key), k):
            w = set(vertices)
            if any(len(p[u]) < 2 for u in m-w):
                continue
            count = sum(marks[u] <= 2 for u in m-w)
            if count > 1:
                continue
            yield w, set()
            if count == 0:
                for u in m-w:
                    if marks[u] == 3:
                        yield w, {u}


def six():
    ground = frozenset(range(6))
    rows = {ground - set(a) for a in combinations(ground, 2)}
    for m in range(1, 4):
        pack = {ground - {2*i, 2*i+1} for i in range(m)}
        big = [set(a) for a in combinations(rows, m+1)
               if all(not hit(u, v) for u, v in combinations(a, 2))]
        legal = tested = 0
        extra = sorted((t for t in rows - pack if any(hit(t,u) for u in pack)), key=key)
        for mask in range(1 << len(extra)):
            f = pack | {t for i,t in enumerate(extra) if (mask >> i) & 1}
            if any(q <= f for q in big):
                continue
            legal += 1
            cases = list(select_tests(f,pack))
            check(len(cases) >= 1, "W equal to M is always possible here")
            for w,d in cases:
                direct(f,pack,w,d)
                tested += 1
        print("six: packing", m, "maximum", legal, "covers", tested)


def sample():
    rng = Random(719)
    maximum = tested = saving = 0
    for n in range(7, 13):
        rows = [frozenset(x) for x in combinations(range(n), 4)]
        for _ in range(500):
            f = set(rng.sample(rows, 5+rng.randrange(11)))
            m = set()
            for u in sorted(f, key=key):
                if all(not hit(u,t) for t in m):
                    m.add(u)
            if larger(f,len(m)):
                continue
            maximum += 1
            # For larger packings, discard all but the first three
            # exceptional rows if necessary.
            strong = set()
            other = []
            for u in sorted(m, key=key):
                priv = [t for t in f-m if hit(t,u)
                        and not any(hit(t,v) for v in m-{u})]
                if len({u-t for t in priv}) >= 3:
                    strong.add(u)
                elif len(priv) >= 2:
                    other.append(u)
            for outside in [strong]+[strong|{v} for v in other]:
                w = m-outside
                b = set(sorted(w,key=key)[3:])
                result = direct(f,m,w,discard=b)
                tested += 1
                saving += int(result["savings"] > 0)
    print("sample: maximum",maximum,"covers",tested,"positive savings",saving)


def example(rows):
    return {frozenset(map(int,t)) for t in rows.split()}


def fails(op, reason):
    try:
        op()
    except ValueError as exc:
        check(reason in str(exc), f"unexpected diagnostic {exc}")
        return
    raise AssertionError(f"accepted: {reason}")


def examples():
    # A row with no private replacement, with a genuine support.
    v = only_set("1246")
    f = {U,v,T} | example("2468 1468 1268")
    check(not larger(f,2), "support maximum")
    stats = direct(f,{U,v},{U},prescribed={U:{2,3}})
    check(stats["late"] == 1, "late target")
    check(direct(f,{U,v},{U},{v})["savings"] == 1, "discount")

    # A connected simple cycle made of contacts with two owners each.
    n = 25
    cycle = [frozenset((0,1,2+i,2+((i+1) % (2*n)))) for i in range(2*n)]
    rows = set(cycle[::2])
    direct(set(cycle),rows,rows)

    # In a book, two tips and no mate suffice for the base payment.
    d = example("0123 0124 0125")
    check(direct(d,{U},set())["savings"] == 2, "double book")
    # With a mate the safe deletion is forced. Here the two tips are 4,5.
    mate = only_set("2345")
    check(direct(d|{mate},{U,mate},{mate})["savings"] == 0, "mate")

    # Two short rows can prevent the two insertions.
    a,b = only_set("2346"), only_set("0256")
    pa = example("2467 2367")
    pb = example("2567 0267")
    m = {U,a,b}
    fam = m | {T,S} | pa | pb
    check(not larger(fam,3), "control maximum")
    for v,ps in ((a,pa),(b,pb)):
        check(ps == {q for q in fam-m if {w for w in m if hit(w,q)} == {v}},
              "control private members")
        check(all(not contact(q,T) and not contact(q,S) for q in ps),
              "control options should all be live")
    check(not choice([pa,pb]), "false two-short selection")
    check(choice([pa | example("3467"),pb]), "restored option")
    direct(fam,m,m)
    fails(lambda: cover(fam,m,{U}), "two auxiliaries")
    fails(lambda: cover(fam,m,set()), "at least two private")
    fails(lambda: cover(fam,m,m,prescribed={}), "prescription")
    fails(lambda: cover(fam,m,m,prescribed={u:{9,8} for u in m}), "points")
    fails(lambda: cover(fam,m,m,prescribed={u:{2,3} if u == U else
                    ({3,4} if u == a else {0,5}) for u in m}), "cross member")
    fails(lambda: cover(fam,m,m,discount=m), "discounts")
    fails(lambda: cover(fam,m | {T},m), "not a packing")
    fails(lambda: cover(fam,{U},{U}), "does not even meet")
    fails(lambda: cover(fam|{frozenset({0})},m,m), "four-sets")
    fails(lambda: cover({U,T,S},{U},{U}), "two avoiding")
    print("examples: supported row, 25-cycle, two books, two-short obstruction")
    print("negative controls: 10 rejected inputs, unselectable pair, repaired pair")


def only_set(s):
    return frozenset(map(int,s))


if __name__ == "__main__":
    examples()
    six()
    sample()
