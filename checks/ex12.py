"""Section 9 correction example and Section 12 examples of vjnkh3, checked exactly."""
import random
from itertools import combinations
from thm import STATS, faces, fs, nu, run, select, touch

def F_(*xs): return [fs(int(c) for c in x) if len(x) == 4 else None for x in xs]
def st(X): return ''.join(map(str, sorted(X)))

def tau(F):
    """Exact triple cover number (small families)."""
    F = list(F)
    for k in range(0, len(F) + 1):
        def rec(i, left, chosen):
            if not left: return True
            if chosen == k: return False
            X = left[0]
            for f in faces(X):
                if rec(i, [Y for Y in left if not f <= Y], chosen + 1): return True
            return False
        if rec(0, F, 0): return k

print('-- Section 9 correction: U=0123, T=1234, S=0235, V=0245, H=245, tips 1,3,6')
U, T, S, V = F_('0123', '1234', '0235', '0245')
H = fs({2, 4, 5})
for z in (1, 3, 6):
    P = H | {z}
    assert (touch(P, T), touch(P, S), touch(P, U)) == (z != 6, z == 3, False)
    print(' page', st(P), 'touches T', touch(P, T), 'touches S', touch(P, S), 'touches U', touch(P, U))
assert not touch(V, T) and touch(V, S) and len(U & V) == 2
print(' V touches T', touch(V, T), 'V touches S', touch(V, S), '|U∩V| =', len(U & V))

print('-- Empty row with support')
M = F_('0123', '1246'); F = set(M) | set(F_('1234', '2468', '1468', '1268'))
print(' nu', nu(F), 'tau', tau(F))
presc = {M[0]: (fs({0, 1, 3}), fs({0, 1, 2}))}
cover, budget, s = run(F, M, {M[0]}, presc=presc, mode='t1')
assert (nu(F), tau(F), len(cover), budget) == (2, 3, 6, 6)
print(' cover', sorted(map(st, cover)), 'budget', budget)

print('-- Cycle examples')
for a in (3, 4, 5):
    n = 2 * a; p, q = n, n + 1
    F = {fs({i, (i + 1) % n, p, q}) for i in range(n)}
    M = [fs({i, i + 1, p, q}) for i in range(0, n, 2)]
    STATS.clear()
    cover, budget, s = run(F, M, set(M), mode='t1', rng=random.Random(1))
    assert (nu(F), tau(F), len(cover), budget) == (a, a, 2*a, 3*a)
    print(' a=%d nu=%d tau=%d cover=%d budget=%d' % (a, nu(F), tau(F), len(cover), budget))

print('-- Two short lists can conflict')
M = F_('0123', '2346', '0256'); T, S = F_('1234', '0235')
opts = F_('2467', '2367', '2567', '0267')
F = set(M) | {T, S} | set(opts)
print(' nu', nu(F), 'tau', tau(F))
print(' all options live:', all(not touch(o, T) and not touch(o, S) for o in opts),
      ' all contain 267:', all({2, 6, 7} <= o for o in opts))
print(' selection exists:', select([opts[:2], opts[2:]]) is not None)
cover, budget, s = run(F, M, set(M), mode='t1', rng=random.Random(2))
assert (nu(F), tau(F), len(cover), budget) == (3, 4, 8, 9)
assert all(not touch(o, T) and not touch(o, S) and {2, 6, 7} <= o for o in opts)
assert select([opts[:2], opts[2:]]) is None
print(' Theorem 1 with W=M: cover', len(cover), 'budget', budget)

# Force the §4 control without relying on pseudorandom trials.
import thm
M = F_('0123', '1245')
F = set(M) | set(F_('1234', '0235', '0245', '2345'))
presc = {M[0]: (fs({0, 1, 3}), fs({0, 1, 2}))}
thm.NOFORBID = False
cover, budget, s = run(F, M, {M[0]}, presc=presc, mode='t2')
thm.NOFORBID = True
try:
    run(F, M, {M[0]}, presc=presc, mode='t2')
except thm.Gap as err:
    assert str(err) == 'sec9 book: all tips lost'
    print('§4 negative control detected', err)
else:
    raise SystemExit('Missing §4 control failure')
finally:
    thm.NOFORBID = False
print('PASS')
