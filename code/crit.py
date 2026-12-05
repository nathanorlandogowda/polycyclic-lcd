# (1) hull dimension via the 2d x 2d criterion vs direct Gram computation (GF(2), polys as int bitmasks)
# (2) all monic divisors g of f=(x^{2a}+x^a+1)^{2^T}: which are LCD, split by self-reciprocal or not
import sys, itertools
from sympy import Poly, symbols, factor_list, GF
X=symbols('x')
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def pmod(a,m):
    dm=m.bit_length()-1
    while a and a.bit_length()-1>=dm: a^=m<<(a.bit_length()-1-dm)
    return a
def rank2(rows):
    basis=[]
    for v in rows:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def hull_direct(g,n):
    d=g.bit_length()-1; k=n-d
    if k<=0: return 0
    G=[g<<j for j in range(k)]
    M=[]
    for a in range(k):
        row=0
        for b in range(k):
            if bin(G[a]&G[b]).count('1')&1: row|=1<<b
        M.append(row)
    return k-rank2(M)
def hull_crit(g,n):
    # dim ker of (L,H) -> L + x^n H mod g^2, deg L,H < d
    d=g.bit_length()-1
    if n-d<=0: return 0
    g2=pmul(g,g); y=pmod(1<<n,g2)
    cols=[1<<i for i in range(d)]+[pmod(pmul(y,1<<i),g2) for i in range(d)]
    return 2*d-rank2(cols)
def rev(g):
    d=g.bit_length()-1; return int(bin(g)[2:][::-1],2)
def to_int(p):
    c=Poly(p,X,modulus=2).all_coeffs(); r=0
    for ci in c: r=(r<<1)|(int(ci)%2)
    return r
mode=sys.argv[1] if __name__=="__main__" else ""
if mode=='val':
    import random
    random.seed(1); bad=0; tot=0
    for _ in range(3000):
        d=random.randint(1,8); g=random.getrandbits(d)|(1<<d)|1
        n=random.randint(d,d+30)
        h1=hull_direct(g,n); h2=hull_crit(g,n) if rev(g)==g else None
        if h2 is not None:
            tot+=1
            if h1!=h2: bad+=1; print('MISMATCH',bin(g),n,h1,h2)
    print('self-reciprocal random tests',tot,'mismatches',bad)
elif mode=="div":
    for a in range(1,13):
        P=X**(2*a)+X**a+1
        fl=factor_list(P,modulus=2)[1]
        facs=[(to_int(f),e) for f,e in fl]
        for T in range(0,3):
            N=2**T; n=2*a*N
            exps=[e*N for f,e in facs]
            sr_bad=0; sr_tot=0; nsr=[]
            for combo in itertools.product(*[range(E+1) for E in exps]):
                g=1
                for (f,e),c in zip(facs,combo):
                    for _ in range(c): g=pmul(g,f)
                if g.bit_length()-1>=n: continue
                h=hull_direct(g,n)
                if rev(g)==g:
                    sr_tot+=1; sr_bad+= (h!=0)
                else: nsr.append(h)
            print(f'a={a} T={T} n={n} factors={[ (bin(f)[2:],e) for f,e in facs]} selfrec divisors {sr_tot} nonLCD {sr_bad} | non-selfrec {len(nsr)} nonLCD {sum(1 for h in nsr if h)}',flush=True)
