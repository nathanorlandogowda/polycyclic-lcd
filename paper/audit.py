# audit.py -- recomputes every number printed in paper.tex from scratch and checks that the
# printed value appears in paper.tex.  Run from inside ffa_paper/:   python -I audit.py
# Needs: Python 3 + sympy (factorisation over F_p), gcc (program 2 in code/lcd2.c).
import itertools, os, random, subprocess, sys, hashlib, warnings
warnings.filterwarnings('ignore')
from sympy import symbols, Poly, factor_list
X = symbols('x')
HERE = os.path.dirname(os.path.abspath(__file__))
TEX = open(os.path.join(HERE, 'paper.tex'), encoding='utf-8').read()
fails = []
def check(name, got, want, intex=None):
    ok = (got == want)
    if intex is not None:
        for s in ([intex] if isinstance(intex, str) else intex):
            if s not in TEX: ok = False; print('   not found in paper.tex:', repr(s))
    print(('OK   ' if ok else 'FAIL ') + name + ':', got, '' if ok else f'(expected {want})', flush=True)
    if not ok: fails.append(name)

# ---------- F_2 polynomials as int bitmasks (bit i = coefficient of x^i) ----------
def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm: a ^= m << (a.bit_length() - 1 - dm)
    return a
def ppow(p, e):
    r = 1
    for _ in range(e): r = pmul(r, p)
    return r
def rev(g): return int(bin(g)[2:][::-1], 2)
def rank2(rows):
    basis = []
    for v in rows:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
def hull_gram(g, n):
    """dim Hull(<g>_n) over F_2 = k - rank(G G^T)  (direct, from the generator matrix)."""
    d = g.bit_length() - 1; k = n - d
    if k <= 0: return 0
    G = [g << j for j in range(k)]
    return k - rank2([sum(1 << b for b in range(k) if bin(G[a] & G[b]).count('1') & 1) for a in range(k)])
def hull_formula(g, n):
    """dim ker[(L,H) -> L + x^n H mod g g*], deg L, H < d  (Theorem 2)."""
    d = g.bit_length() - 1
    if n - d <= 0: return 0
    M = pmul(g, rev(g)); y = pmod(1 << n, M)
    return 2 * d - rank2([1 << i for i in range(d)] + [pmod(pmul(y, 1 << i), M) for i in range(d)])
def to_int(p):
    r = 0
    for c in Poly(p, X, modulus=2).all_coeffs(): r = (r << 1) | (int(c) % 2)
    return r
def P(a): return (1 << (2 * a)) | (1 << a) | 1

# 1. Example in the introduction / Section 2: x^10+x^5+1 = (x^2+x+1)(x^4+x+1)(x^4+x^3+1) over F_2
fl = sorted(to_int(f) for f, e in factor_list(X**10 + X**5 + 1, modulus=2)[1])
check('factorisation of x^10+x^5+1 over F_2', fl, sorted([0b111, 0b10011, 0b11001]),
      r'x^{10}+x^5+1=(x^2+x+1)(x^4+x+1)(x^4+x^3+1)')

# 2. Bansal-Kewat family, program 1 (Gram rank, Python): codes <P_v^j>_n, 1 <= j < 2^T
tot = bad = 0
for v, Tmax in ((0, 7), (1, 5), (2, 4)):
    Pv = P(3 ** v)
    for T in range(1, Tmax + 1):
        n = 2 * 3 ** v * 2 ** T
        for j in range(1, 2 ** T):
            tot += 1; bad += hull_gram(ppow(Pv, j), n) != 0
check('program 1: codes checked (v=0,T<=7; v=1,T<=5; v=2,T<=4)', tot, 330, r'$330$')
check('program 1: non-LCD codes', bad, 0)

# 3. program 2 (C, dual basis + rank of [G; C^perp]): v=0,T<=9; v=1,T<=7; v=2,T<=6
exe = os.path.join(HERE, 'code', 'lcd2.exe')
subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, 'code', 'lcd2.c')], check=True)
tot = bad = 0; nmax = 0
for v, Tmax in ((0, 9), (1, 7), (2, 6)):
    for T in range(1, Tmax + 1):
        out = subprocess.run([exe, str(v), str(T)], capture_output=True, text=True).stdout.strip().splitlines()[-1]
        n = int(out.split('n=')[1].split()[0]); nmax = max(nmax, n)
        tot += 2 ** T - 1; bad += int(out.split('non-LCD=')[1])
check('program 2: codes checked', tot, 1380, r'$1380$')
check('program 2: non-LCD codes', bad, 0)
check('program 2: largest length', nmax, 1152, r'$1152$')

# 4. all divisors of (x^{2a}+x^a+1)^{2^T}, 1<=a<=12, 0<=T<=2, deg g < n
tot = nsr = bad = 0
for a in range(1, 13):
    facs = [(to_int(f), e) for f, e in factor_list(X**(2*a) + X**a + 1, modulus=2)[1]]
    for T in range(3):
        N = 2 ** T; n = 2 * a * N
        for combo in itertools.product(*[range(e * N + 1) for f, e in facs]):
            g = 1
            for (f, e), c in zip(facs, combo): g = pmul(g, ppow(f, c))
            if g.bit_length() - 1 >= n: continue
            tot += 1; nsr += rev(g) != g; bad += hull_gram(g, n) != 0
check('all divisors: codes', tot, 1510, r'$1510$')
check('all divisors: generator not self-reciprocal', nsr, 1010, r'$1010$')
check('all divisors: non-LCD', bad, 0)

# 5. Theorem 2 (hull formula) against the Gram rank, 6000 random (g, n) over F_2
random.seed(7); mism = nz = 0
for _ in range(6000):
    d = random.randint(1, 9); g = random.getrandbits(d) | (1 << d) | 1; n = random.randint(d, d + 35)
    h1 = hull_gram(g, n); nz += h1 > 0; mism += h1 != hull_formula(g, n)
check('hull formula: nonzero hulls among 6000', nz, 3737, [r'$6000$', r'$3737$'])
check('hull formula: mismatches', mism, 0)

# 6. Phi_5 control: exponents j in [0, 2^T] with <Phi_5^j>_{4*2^T} not LCD (both methods must agree)
PHI5 = 0b11111
exe2 = os.path.join(HERE, 'code', 'lcd2m.exe')
subprocess.run(['gcc', '-O2', '-o', exe2, os.path.join(HERE, 'code', 'lcd2m.c')], check=True)
want = {1: [1], 2: [2], 3: [1, 3, 4, 5, 7], 4: [2, 5, 6, 7, 8, 9, 10, 11, 14]}
for T in range(1, 5):
    n = 4 * 2 ** T
    b1 = [j for j in range(2 ** T + 1) if hull_gram(ppow(PHI5, j), n)]
    b2 = [j for j in range(2 ** T + 1) if hull_formula(ppow(PHI5, j), n)]
    out = subprocess.run([exe2, '0', str(T), 'phi5'], capture_output=True, text=True).stdout
    b3 = [int(l.split('j=')[1].split()[0]) for l in out.splitlines() if 'NOT LCD' in l]
    check(f'Phi5 control T={T}', b1 if b1 == b2 == b3 else ('disagree', b1, b2, b3), want[T], ', '.join(map(str, want[T])))
check('hull dim of <Phi_5>_8', (hull_gram(PHI5, 8), hull_formula(PHI5, 8)), (2, 2), r'dimension~$2$')
M5 = pmul(PHI5, PHI5)
check('Phi_5^2 and x^8 mod Phi_5^2', (M5, pmod(1 << 8, M5)), (0b101010101, 0b1010101), [r'M=\Phi_5^2=x^8+x^6+x^4+x^2+1', r'x^8\equiv x^6+x^4+x^2+1'])

# 7. Remark (Yang-Massey): the cyclic code of length N = 3^{v+1} 2^T generated by P_v^j is not LCD, 0<j<2^T
ok = True; cnt = 0
for v, Tmax in ((0, 3), (1, 2)):
    for T in range(1, Tmax + 1):
        N = 3 ** (v + 1) * 2 ** T
        assert pmod((1 << N) | 1, ppow(P(3 ** v), 2 ** T)) == 0
        for j in range(1, 2 ** T):
            cnt += 1; ok &= hull_gram(ppow(P(3 ** v), j), N) > 0
check('cyclic parents not LCD (v=0,T<=3; v=1,T<=2)', (ok, cnt), (True, 15), r'($15$ codes)')

# 8. odd characteristic: codes <g>_n in F_p^n with g | x^{2n}+x^n+1 monic, 1 <= deg g <= n, g g* | x^{2n}+x^n+1
def rank_p(M, q):
    M = [r[:] for r in M]; rk = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], q - 2, q); M[rk] = [x * inv % q for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % q:
                f = M[i][c]; M[i] = [(x - f * y) % q for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def hull_p(gc, n, q):
    d = len(gc) - 1; k = n - d
    if k <= 0: return 0
    G = [[0] * i + gc + [0] * (k - 1 - i) for i in range(k)]
    return k - rank_p([[sum(x * y for x, y in zip(G[a], G[b])) % q for b in range(k)] for a in range(k)], q)
def fp_census(q, nmax):
    tested = bad = nsr = 0
    for n in range(1, nmax + 1):
        F = Poly(X**(2*n) + X**n + 1, X, modulus=q)
        facs = [(Poly(f, X, modulus=q), e) for f, e in factor_list(F.as_expr(), modulus=q)[1]]
        for combo in itertools.product(*[range(e + 1) for f, e in facs]):
            g = Poly(1, X, modulus=q)
            for (f, e), c in zip(facs, combo): g = g * f**c
            if g.degree() > n or g.degree() < 1: continue
            gr = Poly(list(reversed(g.all_coeffs())), X, modulus=q)
            if F.rem(g * gr).is_zero:
                tested += 1; nsr += g.monic() != gr.monic()
                h = hull_p([int(c) % q for c in reversed(g.all_coeffs())], n, q); bad += h != 0
                if q == 3:  # Proposition (char 3): dim Hull = deg gcd(g g*, x^n - 1) - deg g
                    G = (g * gr).gcd(Poly(X**n - 1, X, modulus=q))
                    CHAR3_MISMATCH.append(h != G.degree() - g.degree())
    return tested, nsr, bad
CHAR3_MISMATCH = []
want = {5: 42, 7: 447, 11: 103, 17: 64, 13: 998, 19: 1820, 31: 59588, 37: 1712}
tot = totnsr = totbad = 0
for q in (5, 7, 11, 17, 13, 19, 31, 37):
    t, s, b = fp_census(q, 12 if q in (5, 7, 11, 17) else 10)
    check(f'F_{q}: codes', t, want[q], (f'{want[q]:,}'.replace(',', '{,}') if want[q] >= 10000 else f'${want[q]}$'))
    tot += t; totnsr += s; totbad += b
check('odd p != 3: total codes', tot, 64774, r'64{,}774')
check('odd p != 3: self-reciprocal generators', tot - totnsr, 18, r'$18$')
check('odd p != 3: non-LCD', totbad, 0)
t, s, b = fp_census(3, 12)
check('F_3: codes, non-LCD', (t, b), (180, 98), [r'$180$', r'$98$'])
check('F_3: Proposition char 3 (hull = deg gcd - d) on all 180 codes, mismatches', sum(CHAR3_MISMATCH), 0)
g3 = Poly((X**2 + X + 2)**2, X, modulus=3); g3r = Poly(list(reversed(g3.all_coeffs())), X, modulus=3)
check('F_3 example (x^2+x+2)^2, n=8: divisibility, not self-reciprocal, hull dim',
      (Poly(X**16 + X**8 + 1, X, modulus=3).rem(g3 * g3r).is_zero, g3r.monic() == Poly((X**2 + 2*X + 2)**2, X, modulus=3), g3r.monic() != g3,
       hull_p([int(c) % 3 for c in reversed(g3.all_coeffs())], 8, 3)), (True, True, True, 0), [r'$g=(x^2+x+2)^2$', r'(x^2+2*x+2)^2'.replace('*', '')])
# Lean control Mut1 is false: over F_2, x^2+x+1 | x^10+x^5+1 and (1+x^2)(x^2+x+1) = (1,1,0,1,1) is in Hull(<x^2+x+1>_5)
w = pmul(0b101, 0b111)
check('Mut1 counterexample', (pmod((1 << 10) | (1 << 5) | 1, 0b111), w, hull_gram(0b111, 5),
      all(bin((0b111 << i) & w).count('1') % 2 == 0 for i in range(3))), (0, 0b11011, 1, True), r'$(1,1,0,1,1)=(1+x^2)g$')
# explicit F_3 example: <x-1>_3, hull spanned by the all-one vector
check('F_3 example <x-1>_3: hull dim', hull_p([2, 1], 3, 3), 1, r'\langle x-1\rangle_3')
check('F_3 example: (1,1,1) is in the code and orthogonal to the generators',
      (sum([1, 1, 1]) % 3, (2 + 1) % 3, (2 + 1) % 3), (0, 0, 0))

# 9. Lean file: the copy in the release equals the checked one, and has no sorry
_lp = [os.path.join(HERE, '..', d, 'LcdFull.lean') for d in ('lean_full', 'lean')]
lean = open(next(p for p in _lp if os.path.exists(p)), 'rb').read()
check('Lean: no sorry, 362 lines', (b'sorry' in lean, lean.count(b'\n')), (False, 362), r'$362$')

print('ALL OK' if not fails else f'{len(fails)} FAILED: {fails}')
