"""Own transcription of Theorems 1 and 2 of vjnkh3 (double insertions), §§3-11.

For each generated input, run either checks a cover with at most 3m+|B|-s
faces or checks an explicit larger packing, skips an unsupported instance
(including some t2 prescriptions), or raises Gap. This is a stress test.
Record the Python version for the pseudorandom numbers and set iterations.
Usage: thm.py t1|t2 N seed [noforbid]
"""
import sys, random
if not __debug__:
    raise SystemExit("Run without -O")
from itertools import combinations, product
from collections import Counter, defaultdict

fs = frozenset
def touch(a, b): return len(a & b) >= 3
def faces(X): return [X - {p} for p in X]
class Gap(Exception): pass
class Skip(Exception): pass
class Bigger(Exception): pass

STATS = Counter()
NOFORBID = 'noforbid' in sys.argv  # teeth test: skip the forbidden-pair purchase of §4

def packing_ok(K, F):
    return all(x in F and len(x) == 4 for x in K) and len(set(K)) == len(K) and \
        all(not touch(a, b) for a, b in combinations(K, 2))

def certificate(K, F, m, tag):
    K = list(K)
    if len(K) != m + 1 or not packing_ok(K, F):
        raise Gap('bad certificate ' + tag + ' ' + str([''.join(map(str, sorted(x))) for x in K]))
    STATS['bigger:' + tag] += 1
    raise Bigger(tag)

def select(lists):
    """Brute force: one option per list, pairwise avoiding."""
    lists = sorted(lists, key=len)
    def rec(i, ch):
        if i == len(lists): return list(ch)
        for q in lists[i]:
            if all(not touch(q, c) for c in ch):
                r = rec(i + 1, ch + [q])
                if r is not None: return r
        return None
    return rec(0, [])

def run(F, M, W, B=(), disc=(), presc=None, rng=None, mode='t1'):
    rng = rng or random.Random(0)
    F = set(F); M = list(M); W = set(W); B = set(B); disc = set(disc)
    m = len(M)
    assert packing_ok(M, F) and W <= set(M) and B <= W
    owners = {X: [V for V in M if touch(X, V)] for X in F}
    priv = defaultdict(list)
    for X in F:
        if X not in M and len(owners[X]) == 1:
            priv[owners[X][0]].append(X)
    # §3: private members of a row touch pairwise (else replace the row)
    for V in M:
        for P, Q in combinations(priv[V], 2):
            if not touch(P, Q):
                certificate([R for R in M if R != V] + [P, Q], F, m, 'sec3-private-pair')
    outside = [V for V in M if V not in W]
    buy = []          # with multiplicity, for the per-row accounting
    s = 0
    info = {}
    for V in outside:
        P = priv[V]
        if len(P) < 2: raise Skip('row outside W with <2 private members')
        mk = {V & X for X in P}
        if len(mk) >= 2:
            tips = {next(iter(X - V)) for X in P}
            if len(tips) != 1: raise Gap('sec3 common tip')
            y = next(iter(tips))
            dels = sorted(next(iter(V - f)) for f in mk)
            rest = sorted(V - set(dels))
            if len(mk) == 4:
                p1, p2, p3, p4 = dels
                buy += [V - {p1}, (V - {p2, p3}) | {y}, (V - {p4, p1}) | {y}]
                info[V] = ('ordinary', y, dels)
            elif len(mk) == 3:
                fifth = (V - {rest[0]}) | {y}
                if fifth in F: raise Gap('sec3 fifth member present')
                if V in disc:
                    d = dels[:]; rng.shuffle(d)
                    buy += [V - {d[0]}, (V - {d[1], d[2]}) | {y}]
                    s += 1
                    info[V] = ('discount', y, dels, d[0])
                else:
                    buy += [V - {p} for p in dels]
                    info[V] = ('ordinary', y, dels)
            else:
                buy += [V - {p} for p in dels]
                q3, q4 = rest
                if ((V - {q3}) | {y}) in F or ((V - {q4}) | {y}) in F:
                    buy.append((V - {q3, q4}) | {y})
                else:
                    s += 1
                info[V] = ('two', y, dels)
        else:
            H = next(iter(mk))
            Z = sorted(next(iter(X - H)) for X in P)
            buy.append(H)
            if len(Z) >= 3:
                s += 2; info[V] = ('book', H, Z, None)
            else:
                e, f = Z
                forb = [fs({b, c}) for b, c in combinations(sorted(H), 2)
                        if ((V - {b, c}) | {e, f}) in M]
                if len(forb) > 1: raise Gap('sec4 two forbidden pairs')
                if forb and not NOFORBID:
                    b, c = sorted(forb[0]); buy += [V - {b}, V - {c}]
                    info[V] = ('book', H, Z, forb[0])
                else:
                    s += 2; info[V] = ('book', H, Z, None)
    for V in B:
        buy += faces(V)
    active = [U for U in M if U in W and U not in B]
    def kind(V):
        t = info[V][0]
        return 'aux' if t in ('discount', 'two', 'book') else 'ord'
    naux = sum(kind(V) == 'aux' for V in outside)
    if mode == 't1' and naux > 1: raise Skip('t1: more than one exception')
    # prescriptions
    if presc is None:
        presc = prescribe_t1(F, M, W, owners, rng)
    pf = []
    for U in active:
        a, b = presc[U]
        assert a != b and a <= U and b <= U and len(a) == len(b) == 3
        pf += [a, b]
    bought = set(buy) | set(pf)
    # condition B
    for X in F:
        if sum(V in W for V in owners[X]) >= 2 and not any(f <= X for f in bought):
            if mode == 't1': raise Gap('sec11 condition B fails')
            raise Skip('condition B fails')
    # condition A, per active U
    comp = {}
    for U in active:
        verts = [V for V in outside if len(U & V) == 2]
        par = {V: V for V in verts}
        def find(v):
            while par[v] != v:
                par[v] = par[par[v]]; v = par[v]
            return v
        for V, V2 in combinations(verts, 2):
            if any(touch(p, q) for p in priv[V] for q in priv[V2]):
                par[find(V)] = find(V2)
        cnt = Counter(find(V) for V in verts if kind(V) == 'aux')
        if any(c > 1 for c in cnt.values()):
            if mode == 't1': raise Gap('t1: condition A fails')
            raise Skip('condition A fails')
        comp[U] = {V: find(V) for V in verts}
    def covered(X): return any(f <= X for f in bought)
    for V in M:
        if not covered(V): raise Gap('row uncovered after purchases')
    group = defaultdict(list)
    for X in sorted(F, key=lambda z: sorted(z)):
        if covered(X): continue
        ow = owners[X]
        inW = [V for V in ow if V in W]
        if not inW:
            no_owner_in_W(X, ow, priv, info, F, M, m, rng)
        elif len(inW) >= 2:
            raise Gap('member with two W owners uncovered')
        else:
            U = inW[0]
            if U in B: raise Gap('member at a B row uncovered')
            if X in M: raise Gap('row uncovered')
            group[U].append(X)
    extra = []
    for U in active:
        L = group[U]
        for X, Y in combinations(L, 2):
            if not touch(X, Y):
                two_insertions(U, X, Y, F, M, W, priv, info, comp[U], owners, m, rng)
        # the last face, §10
        dels = set()
        for X in L:
            if len(X & U) != 3: raise Gap('member at U does not touch U')
            dels.add(next(iter(U - X)))
        allowed = {next(iter(U - f)) for f in faces(U)} - {next(iter(U - f)) for f in presc[U]}
        if not dels <= allowed: raise Gap('uncovered member uses a prescribed deletion')
        if len(dels) == 1:
            extra.append(U - dels)
        elif len(dels) == 2:
            ys = {next(iter(X - U)) for X in L}
            if len(ys) != 1: raise Gap('last face: two tips')
            extra.append((U - dels) | ys)
        STATS['lastface:%d' % len(dels)] += 1
    cover = set(buy) | set(pf) | set(extra)
    for X in F:
        if not any(f <= X for f in cover): raise Gap('final cover misses a member')
    budget = 3 * m + len(B) - s
    if len(buy) + len(pf) + len(extra) > budget: raise Gap('budget exceeded (multiset)')
    STATS['cover'] += 1
    STATS['cover-saving>0'] += (budget < 3 * m)
    return cover, budget, s

def options_avoiding(V, X, priv):
    return [P for P in priv[V] if not touch(P, X)]

def no_owner_in_W(X, ow, priv, info, F, M, m, rng):
    """§5 'No owner in W': two touching private options or an isolated one."""
    if X in M: raise Gap('row with no W owner uncovered')
    lists = []
    nisol = 0
    for V in ow:
        opts = options_avoiding(V, X, priv)
        if len(opts) >= 2:
            pick = rng.sample(opts, 2)
            if not touch(*pick): raise Gap('sec5 options do not touch')
            lists.append(pick)
        elif len(opts) == 1:
            t = info[V]
            if not (t[0] == 'book' and len(t[2]) == 2): raise Gap('sec5 isolated option at non-book')
            lists.append(opts); nisol += 1
        else:
            raise Gap('sec5 owner without option')
    # §4: isolated options avoid one another and all other owners' private members
    for i, V in enumerate(ow):
        if len(lists[i]) == 1:
            q = lists[i][0]
            for V2 in ow:
                if V2 != V and any(touch(q, p) for p in priv[V2]):
                    raise Gap('sec4 isolated option touches another owner\'s private member')
    sel = select(lists)
    if sel is None: raise Gap('Lemma 2 of [two] failed in context')
    STATS['sec5-isolated'] += nisol
    certificate([R for R in M if R not in ow] + [X] + sel, F, m, 'sec5-one-insertion')

def recognise(V, L, A, shared, typ):
    """§6 list types, tested directly."""
    def live(q): return not touch(q, T0) and not touch(q, S0)
    if typ == 'book':
        if len(L) != 2: return False
        H = L[0] & L[1]
        e, f = next(iter(L[0] - H)), next(iter(L[1] - H))
        return (len(H) == 3 and H <= V and e not in V and f not in V and e != f
                and not H <= T0 and not H <= S0 and any(map(live, L)))
    tips = {next(iter(q - V)) for q in L if len(q - V) == 1}
    dels = {next(iter(V - q)) for q in L if len(V - q) == 1}
    if len(tips) != 1 or len(dels) != len(L) or tips & (V | A): return False
    if typ == 'ordinary': return len(L) == 3 and dels == V & A
    return len(L) == 2 and dels <= V & A and (not shared or any(map(live, L)))

T0 = S0 = None

def two_insertions(U, T, S, F, M, W, priv, info, compU, owners, m, rng):
    """§§5-10: T,S avoid each other, both uncovered with the single W-owner U."""
    global T0, S0
    T0, S0 = T, S
    STATS['two-insertions'] += 1
    def live(q): return not touch(q, T) and not touch(q, S)
    Vs = [V for V in M if V != U and (touch(V, T) or touch(V, S))]
    lists, types = {}, {}
    for V in Vs:
        if V in W: raise Gap('owner of T,S in W')
        if len(U & V) != 2: raise Gap('sec7 |U∩V| != 2')
        A = T if touch(V, T) else S
        shared = touch(V, T) and touch(V, S)
        t = info[V]
        if t[0] == 'ordinary':
            y = t[1]
            L = [(V - {p}) | {y} for p in sorted(V & A)]
            typ = 'ordinary'
        elif t[0] == 'two':
            y = t[1]; L = [(V - {p}) | {y} for p in t[2]]
            # the paper claims liveness only at a shared row (§9)
            if shared and not all(map(live, L)): raise Gap('sec9 two marks shared: option not live')
            STATS['two-marks-dead-option'] += (not all(map(live, L)))
            typ = 'short'
        elif t[0] == 'discount':
            y = t[1]
            cand = [(V - {p}) | {y} for p in t[2] if p in A]
            cand = [q for q in cand if not touch(q, A)]
            if len(cand) < 2: raise Gap('sec9 discount: fewer than two options avoid A')
            if len(cand) == 3:
                lv = [q for q in cand if live(q)]
                if shared and not lv: raise Gap('sec9 discount shared: no live option')
                first = rng.choice(lv) if (shared and lv) else rng.choice(cand)
                second = rng.choice([q for q in cand if q != first])
                cand = [first, second]
            L = cand; typ = 'short'
        else:
            H, Z = t[1], t[2]
            pages = [H | {z} for z in Z]
            lv = [q for q in pages if live(q)]
            if not lv: raise Gap('sec9 book: all tips lost')
            if len(pages) > 2:
                first = rng.choice(lv)
                second = rng.choice([q for q in pages if q != first])
                pages = [first, second]
            L = pages; typ = 'book'
        if not recognise(V, L, A, shared, typ): raise Gap('sec9 list not of a §6 type: ' + typ)
        for q in L:
            if q not in priv[V]: raise Gap('sec9 option not private')
        lists[V], types[V] = L, typ
        STATS['list:' + typ + (':shared' if shared else '')] += 1
    parts = defaultdict(list)
    for V in Vs: parts[compU[V]].append(V)
    chosen = []
    for key, part in parts.items():
        if sum(types[V] != 'ordinary' for V in part) > 1:
            raise Gap('two exceptional lists in one part')
        sel = select([[q for q in lists[V] if live(q)] for V in part])
        if sel is None: raise Gap('Lemma 3 failed in context')
        chosen += sel
    STATS['parts>1'] += len(parts) > 1
    certificate([R for R in M if R != U and R not in Vs] + [T, S] + chosen, F, m, 'sec10-two-insertions')

def prescribe_t1(F, M, W, owners, rng):
    """§11: assign each edge of the W graph to one endpoint (pseudoforest)."""
    Wl = [U for U in M if U in W]
    edges = set()
    for X in F:
        ow = [V for V in owners[X] if V in W]
        for a, b in combinations(ow, 2):
            edges.add(fs({a, b}))
    edges = list(edges)
    # bipartite matching edges -> endpoints, each vertex at most one edge
    match = {}
    def aug(e, seen):
        for v in e:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen):
                match[v] = e; return True
        return False
    for e in edges:
        if not aug(e, set()):
            raise Skip('W graph not a pseudoforest')
    presc = {}
    for U in Wl:
        if U in match:
            (o,) = [x for x in match[U] if x != U]
            D = U & o
            if len(D) != 2: raise Gap('sec11 |U∩U\'| != 2')
            presc[U] = tuple(D | {p} for p in sorted(U - D))
        else:
            fl = faces(U); rng.shuffle(fl)
            # prefer faces avoiding the planted targets so that hard cases appear
            fl.sort(key=lambda f: (f <= fs({1, 2, 3, 4})) + (f <= fs({0, 2, 3, 5})))
            presc[U] = (fl[0], fl[1])
    return presc

# ---------------------------------------------------------------- generator
def gen(rng, mode):
    n = rng.randint(9, 13)
    U, T, S = fs({0, 1, 2, 3}), fs({1, 2, 3, 4}), fs({0, 2, 3, 5})
    all4 = [fs(c) for c in combinations(range(n), 4)]
    cand = [v for v in all4 if not touch(v, U) and (touch(v, T) or touch(v, S))]
    rng.shuffle(cand)
    M = [U]
    k = rng.randint(0, 6)
    for v in cand:
        if len(M) >= 1 + k: break
        if all(not touch(v, w) for w in M): M.append(v)
    for _ in range(rng.randint(0, 3)):
        rest = [v for v in all4 if all(not touch(v, w) for w in M)]
        if not rest: break
        # sometimes a second W row sharing two points with U
        near = [v for v in rest if len(v & U) == 2]
        M.append(rng.choice(near if near and rng.random() < 0.5 else rest))
    F = set(M)
    if rng.random() < 0.95: F |= {T, S}
    outside_targets = [p for p in range(6, n)]
    for V in M:
        if V == U and rng.random() < 0.7: continue
        typ = rng.choices(['four', 'three', 'two', 'book2', 'book3', 'none'],
                          [2, 6, 2, 3, 2, 1])[0]
        outsideV = [p for p in range(n) if p not in V]
        A = T if touch(V, T) else (S if touch(V, S) else None)
        smart = A is not None and rng.random() < 0.8
        if typ.startswith('book'):
            pool = sorted(V & A) if smart else sorted(V)
            d = rng.choice(pool); H = V - {d}
            for z in rng.sample(outsideV, min(len(outsideV), int(typ[-1]))):
                F.add(H | {z})
        elif typ != 'none':
            ys = [p for p in outsideV if p >= 6] if smart else outsideV
            y = rng.choice(ys or outsideV)
            kk = {'four': 4, 'three': 3, 'two': 2}[typ]
            pool = sorted(V & A) if (smart and kk <= 3) else sorted(V)
            for p in rng.sample(pool, kk):
                F.add((V - {p}) | {y})
    for _ in range(rng.randint(0, 4)):
        a = rng.choice([0, 1, 0, 1, 2, 3]); z = rng.choice([p for p in range(4, n)])
        F.add((U - {a}) | {z})
    for _ in range(rng.randint(0, 4)):
        V, V2 = rng.sample(M, 2) if len(M) > 1 else (M[0], M[0])
        D = V & V2
        if len(D) == 2:
            F.add(D | {rng.choice(sorted(V - D)), rng.choice(sorted(V2 - D))})
    for _ in range(rng.randint(0, 2)):
        if rng.random() < 0.3: F.add(rng.choice(all4))
    # choose W
    owners = {X: [V for V in M if touch(X, V)] for X in F}
    priv = defaultdict(list)
    for X in F:
        if X not in M and len(owners[X]) == 1: priv[owners[X][0]].append(X)
    W = {U}
    exc = []
    for V in M[1:]:
        mk = {V & X for X in priv[V]}
        if len(priv[V]) < 2: W.add(V)
        elif len(mk) < 3: exc.append(V)
        elif rng.random() < 0.1: W.add(V)
    rng.shuffle(exc)
    keep = 1 if mode == 't1' else len(exc)
    for V in exc[keep:]: W.add(V)
    Bs, disc = set(), set()
    if mode == 't2':
        for V in M:
            if V in W and V != U and rng.random() < 0.3: Bs.add(V)
            if V not in W and len({V & X for X in priv[V]}) == 3 and rng.random() < 0.4: disc.add(V)
    return F, M, W, Bs, disc

def nu(F):
    """Exact packing number by branching on the first member."""
    F = sorted(F, key=lambda z: sorted(z))
    best = [0]
    def rec(cands, size):
        if size + len(cands) <= best[0]: return
        if not cands:
            best[0] = max(best[0], size); return
        x, rest = cands[0], cands[1:]
        rec([y for y in rest if not touch(x, y)], size + 1)
        rec(rest, size)
    rec(F, 0)
    return best[0]

def main():
    if len(sys.argv) not in (4, 5) or sys.argv[1] not in ('t1', 't2') or (len(sys.argv)==5 and (sys.argv[1]!='t2' or sys.argv[4]!='noforbid')):
        raise SystemExit("Usage: thm.py t1|t2 N seed [noforbid (t2 only)]")
    mode, N, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    if N < 1:
        raise SystemExit('The number of trials must be positive')
    rng = random.Random(seed)
    gaps = 0
    for i in range(N):
        F, M, W, Bs, disc = gen(rng, mode)
        try:
            run(F, M, W, Bs, disc, None, rng, mode)
            if nu(F) == len(M): STATS['cover-with-M-maximum'] += 1
            else: STATS['cover-with-M-not-maximum'] += 1
        except Skip as e:
            STATS['skip:' + str(e)] += 1
        except Bigger:
            pass
        except Gap as e:
            gaps += 1; STATS['GAP:' + str(e)] += 1
            if gaps <= 5:
                print('GAP', e, sorted(''.join(map(str, sorted(x))) for x in F),
                      [''.join(map(str, sorted(x))) for x in M],
                      sorted(''.join(map(str, sorted(x))) for x in W), flush=True)
    for k, v in sorted(STATS.items()): print(k, v)
    print('GAPS', gaps)
    checked = STATS['cover'] + sum(v for k, v in STATS.items() if k.startswith('bigger:'))
    skipped = sum(v for k, v in STATS.items() if k.startswith('skip:'))
    print('DRAWS', N, 'CHECKED', checked, 'SKIPPED', skipped)
    if not checked or checked + skipped + gaps != N:
        raise SystemExit('Missing trials or no checked instances')
    if not NOFORBID and gaps:
        raise SystemExit('Unexpected gap')
    if NOFORBID and not gaps:
        raise SystemExit('Control failed to expose a gap')

if __name__ == '__main__':
    main()
