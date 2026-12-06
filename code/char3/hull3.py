"""Hull dimension of <g>_n over GF(q), q in {3,9}, under g g* | (x^n-1)^2.
Two independent computations:
  (A) dim ker phi, phi(L,H) = L + x^n H mod M   (Theorem hull of the paper)
  (B) k - rank(G G^T), G the k x n generator matrix of <g>_n (rows x^i g)
Prediction tested: dim Hull = max(0, deg gcd(g g*, x^n - 1) - deg g).
Usage: python hull3.py q nmax dmax      (brute force over all monic g, deg<=dmax)
"""
import sys, itertools

q = int(sys.argv[1]) if len(sys.argv) > 1 else 3
p = 3
if q == 3:
    ADD = [[(a + b) % 3 for b in range(3)] for a in range(3)]
    MUL = [[(a * b) % 3 for b in range(3)] for a in range(3)]
else:  # GF(9) = F3[i]/(i^2+1), element a+3b <-> a+b i
    def dec(z): return z % 3, z // 3
    def enc(a, b): return a % 3 + 3 * (b % 3)
    ADD = [[enc(dec(x)[0] + dec(y)[0], dec(x)[1] + dec(y)[1]) for y in range(9)] for x in range(9)]
    MUL = [[enc(dec(x)[0] * dec(y)[0] - dec(x)[1] * dec(y)[1],
                dec(x)[0] * dec(y)[1] + dec(x)[1] * dec(y)[0]) for y in range(9)] for x in range(9)]
NEG = [next(y for y in range(q) if ADD[x][y] == 0) for x in range(q)]
INV = [None] + [next(y for y in range(q) if MUL[x][y] == 1) for x in range(1, q)]

def trim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a

def pmul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = ADD[r[i + j]][MUL[x][y]]
    return trim(r)

def pdivmod(a, b):
    a = trim(a); b = trim(b)
    if len(a) < len(b): return [], a
    a = a[:]; qd = [0] * (len(a) - len(b) + 1); il = INV[b[-1]]
    for i in range(len(a) - len(b), -1, -1):
        c = MUL[a[i + len(b) - 1]][il]
        if c:
            qd[i] = c
            for j, y in enumerate(b):
                a[i + j] = ADD[a[i + j]][NEG[MUL[c][y]]]
    return trim(qd), trim(a)

def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, pdivmod(a, b)[1]
    return a

def rank(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = INV[rows[rk][c]]
        rows[rk] = [MUL[iv][x] for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = NEG[rows[i][c]]
                rows[i] = [ADD[x][MUL[f][y]] for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def recip(g):  # x^d g(1/x)
    return trim(g[::-1])

def hull_phi(g, n):
    d = len(g) - 1
    if d == 0: return 0
    M = pmul(g, recip(g))
    cols = []
    for e in list(range(d)) + list(range(n, n + d)):
        r = pdivmod([0] * e + [1], M)[1]
        cols.append(r + [0] * (2 * d - len(r)))
    return 2 * d - rank(cols)

def hull_gen(g, n):
    d = len(g) - 1; k = n - d
    if k == 0: return 0
    G = [[0] * i + g + [0] * (n - d - i) for i in range(k)]
    GG = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            s = 0
            for a, b in zip(G[i], G[j]):
                s = ADD[s][MUL[a][b]]
            GG[i][j] = s
    return k - rank(GG)

def predict(g, n):
    d = len(g) - 1
    M = pmul(g, recip(g)); u = [NEG[1]] + [0] * (n - 1) + [1]
    g0 = len(pgcd(M, u)) - 1
    return max(0, g0 - d), g0

if __name__ == "__main__":
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    dmax = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    tot = bad = nonlcd = 0
    for n in range(1, nmax + 1):
        u = [NEG[1]] + [0] * (n - 1) + [1]; u2 = pmul(u, u)
        for d in range(1, min(n, dmax) + 1):
            for low in itertools.product(range(q), repeat=d):
                if low[0] == 0: continue
                g = list(low) + [1]
                M = pmul(g, recip(g))
                if pdivmod(u2, M)[1]: continue
                h1 = hull_phi(g, n); h2 = hull_gen(g, n); pr, g0 = predict(g, n)
                tot += 1; nonlcd += (h1 > 0)
                if not (h1 == h2 == pr):
                    bad += 1
                    if bad <= 20: print("MISMATCH", n, g, h1, h2, pr, g0)
    print(f"q={q} n<={nmax} d<={dmax}: codes={tot} nonLCD={nonlcd} mismatches={bad}")
