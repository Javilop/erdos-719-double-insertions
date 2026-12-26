"""Independent exhaustive check of Lemma 3 of vjnkh3 (double insertions).

Own method, written from the paper text only (sections 6-8):
  * rows: one per displayed triple (124,134,234 | 025,035,235), fourth point
    from the fixed points or new names in order of first use; 2345 counts once;
  * tips: fixed points, row points and two fresh names (the paper's Section 8
    merging argument, re-derived in the guide);
  * reduction: a bad instance stays bad if each list's live set is replaced by
    an inclusion-minimal live set from the same domain (fewer options only make
    selection harder).  So only products of inclusion-minimal live sets need a
    direct test.  This differs from the paper's blockability filter.
Usage: lemma3_min.py [workers] [fresh names, default 2]
"""
import sys
from itertools import combinations, product
from multiprocessing import Pool

def bits(s):
    m = 0
    for c in s:
        m |= 1 << int(c)
    return m

U, T, S = bits('0123'), bits('1234'), bits('0235')
pc = int.bit_count
if not __debug__:
    raise SystemExit('Run without -O')
FRESH = int(sys.argv[2]) if len(sys.argv) > 2 else 2
if FRESH not in (2, 3) or len(sys.argv) > 3:
    raise SystemExit('Use 2 or 3 fresh names')
def touch(a, b): return pc(a & b) >= 3
def live(q): return not touch(q, T) and not touch(q, S)
TRIPLES = [bits('124'), bits('134'), bits('234'), bits('025'), bits('035'), bits('235')]
SHARED = bits('2345')

def row_sets():
    """All packings of rows avoiding U, touching T or S, new points canonical."""
    out = []
    def rec(slot, rows, nxt):
        if slot == 6:
            out.append((tuple(rows), nxt)); return
        rec(slot + 1, rows, nxt)
        tri = TRIPLES[slot]
        for x in range(nxt + 1):
            xb = 1 << x
            if xb & tri: continue
            v = tri | xb
            if pc(v) != 4 or touch(v, U) or not (touch(v, T) or touch(v, S)):
                continue
            if v == SHARED and slot != 2:
                continue  # 2345 is placed once, at 234
            if any(touch(v, w) for w in rows):
                continue
            # the triple of this slot must be the one this row contains
            rec(slot + 1, rows + [v], max(nxt, x + 1) if x >= 6 else nxt)
    rec(0, [], 6)
    # Row positions are fixed, including 2345 at 234.
    assert len({frozenset(rows) for rows, _ in out}) == len(out)
    return out

def domains(v, rows, ground):
    """Return (ordinary, exceptional) sets of live-option frozensets at row v."""
    A = T if touch(v, T) else S
    shared = touch(v, T) and touch(v, S)
    others = [U] + [w for w in rows if w != v]
    def legal(q): return not any(touch(q, w) for w in others)
    inter = [p for p in range(32) if (v & A) >> p & 1]
    assert len(inter) == 3
    ordinary, exc = set(), set()
    for y in ground:
        yb = 1 << y
        if yb & (v | A): continue
        opts = {p: (v & ~(1 << p)) | yb for p in inter}
        good = [p for p in inter if legal(opts[p])]
        if len(good) == 3:
            ordinary.add(frozenset(q for q in opts.values() if live(q)))
        for p1, p2 in combinations(good, 2):
            L = frozenset(q for q in (opts[p1], opts[p2]) if live(q))
            if shared and not L: continue
            exc.add(L)
    for d in range(32):
        if not (v >> d & 1): continue
        H = v & ~(1 << d)
        if (H & T) == H or (H & S) == H: continue
        pages = [H | (1 << z) for z in ground if not (v >> z & 1)]
        pages = [q for q in pages if legal(q)]
        for q1, q2 in combinations(pages, 2):
            L = frozenset(q for q in (q1, q2) if live(q))
            if L: exc.add(L)
    return ordinary, exc

def minimal(dom):
    dom = sorted(set(dom), key=len)
    keep = []
    for L in dom:
        if not any(K <= L for K in keep):
            keep.append(L)
    return keep

def selectable(lists):
    lists = sorted(lists, key=len)
    def rec(i, chosen):
        if i == len(lists): return True
        for q in lists[i]:
            if all(not touch(q, c) for c in chosen):
                if rec(i + 1, chosen + [q]): return True
        return False
    return rec(0, [])

def work(item):
    rows, nxt = item
    ground = list(range(nxt + FRESH))  # fixed, row points, FRESH fresh names
    doms = [domains(v, rows, ground) for v in rows]
    stats = [0, 0, 0]  # cases, products, empty-list failures
    for special in [-1] + list(range(len(rows))):
        lists = []
        for i, (o, e) in enumerate(doms):
            d = e if i == special else o
            lists.append(minimal(d))
        if special >= 0 and not lists[special]:
            continue  # no exceptional list possible at this row
        if any(not d for d in lists):
            # some row has no list of the required kind: vacuous
            continue
        stats[0] += 1
        if any(frozenset() in d for d in lists):
            stats[2] += 1
            return ('BAD-empty', rows, special, stats)
        for prof in product(*lists):
            stats[1] += 1
            if not selectable(prof):
                return ('BAD', rows, special, [sorted(L) for L in prof])
    return ('ok', len(rows), stats, FRESH)

if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    if not 1 <= W <= 32:
        raise SystemExit('Specify between 1 and 32 workers')
    items = row_sets()
    from collections import Counter
    byn = Counter(len(r) for r, _ in items)
    print('fresh names', FRESH)
    print('row sets by size', sorted(byn.items()), flush=True)
    tot = Counter(); prods = Counter()
    with Pool(W) as pool:
        for res in pool.imap_unordered(work, items, chunksize=4):
            if res[0] != 'ok':
                print('COUNTEREXAMPLE', res, flush=True); sys.exit(1)
            _, n, st, fr = res
            assert fr == FRESH
            tot[n] += st[0]; prods[n] += st[1]
    print('cases by rows', sorted(tot.items()))
    print('products by rows', sorted(prods.items()))
    expected = {2: [1, 120, 3348, 55752, 610642, 3997212, 11431146],
                3: [1, 175, 6719, 144474, 1931747, 14932733, 50040108]}
    for counter, values in ((byn, [1, 11, 49, 130, 207, 189, 77]),
                            (tot, [1, 22, 147, 520, 1035, 1134, 539]),
                            (prods, expected[FRESH])):
        if sorted(counter.items()) != list(enumerate(values)):
            raise SystemExit('Unexpected counts')
    if selectable([[bits('2467'), bits('2367')], [bits('2567'), bits('0267')]]):
        raise SystemExit('The two-short-list obstruction must be rejected')
    print('TOTAL', sum(prods.values()))
    print('PASS: every product of inclusion-minimal live sets admits a selection')
