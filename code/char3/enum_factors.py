"""Factor-based enumeration over F_3 of all g (monic, g(0)!=0, deg g <= n) with g g* | (x^n-1)^2,
for n in [n1,n2]; checks
   dim Hull (via phi, and via G G^T when n<=NGEN)  ==  (1/2) sum_p deg p * min(mu_p, 2*3^e - mu_p),
mu_p = v_p(g)+v_p(g*), 3^e || n;  and  LCD <=> mu_p in {0, 2*3^e} for all p.
If more than CAP candidates for some n, a random sample of CAP is tested.
Usage: python enum_factors.py n1 n2 CAP NGEN
"""
import sys, random, itertools
sys.argv = [sys.argv[0], "3"] + sys.argv[1:]
from hull3 import pmul, pdivmod, recip, hull_phi, hull_gen, trim
import sympy
from sympy import Poly, symbols, GF
X = symbols('x')

def monic(a):
    from hull3 import INV, MUL
    iv = INV[a[-1]]; return [MUL[iv][c] for c in a]

def factors(m):
    f = Poly(X**m - 1, X, modulus=3)
    out = []
    for fac, mult in f.factor_list()[1]:
        c = [int(v) % 3 for v in reversed(fac.all_coeffs())]
        out.append(monic(c))
    return out

n1, n2, CAP, NGEN = map(int, sys.argv[2:6])
random.seed(1)
summary = []
for n in range(n1, n2 + 1):
    e = 0; m = n
    while m % 3 == 0: m //= 3; e += 1
    t = 3 ** e
    P = factors(m)
    idx = {tuple(p): i for i, p in enumerate(P)}
    star = [idx[tuple(monic(recip(p)))] for p in P]
    ranges = [range(0, 2 * t + 1)] * len(P)
    cands = []
    for a in itertools.product(*ranges):
        if any(a[i] + a[star[i]] > 2 * t for i in range(len(P))): continue
        d = sum(a[i] * (len(P[i]) - 1) for i in range(len(P)))
        if d == 0 or d > n: continue
        cands.append(a)
    tested = cands if len(cands) <= CAP else random.sample(cands, CAP)
    bad = nl = 0
    for a in tested:
        g = [1]
        for i, ai in enumerate(a):
            for _ in range(ai): g = pmul(g, P[i])
        mu = [a[i] + a[star[i]] for i in range(len(P))]
        pred2 = sum((len(P[i]) - 1) * min(mu[i], 2 * t - mu[i]) for i in range(len(P)))
        assert pred2 % 2 == 0
        pred = pred2 // 2
        h = hull_phi(g, n)
        if n <= NGEN: assert h == hull_gen(g, n), (n, g)
        lcd_pred = all(x in (0, 2 * t) for x in mu)
        nl += h > 0
        if h != pred or (h == 0) != lcd_pred:
            bad += 1; print("MISMATCH", n, a, h, pred)
    summary.append((n, len(cands), len(tested), nl, bad))
    print(f"n={n:3d} m={m} e={e} #irr={len(P)} codes={len(cands)} tested={len(tested)} nonLCD={nl} mismatches={bad}", flush=True)
print("TOTAL tested", sum(s[2] for s in summary), "mismatches", sum(s[4] for s in summary))
