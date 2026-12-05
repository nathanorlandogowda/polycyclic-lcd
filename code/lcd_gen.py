# general: p self-reciprocal irreducible over F2, f=p^(2^T); test every ideal <p^i> for Euclidean LCD
import sys
sys.path.insert(0,"."); from lcd import pmul, rank2
def is_lcd(g,n):
    dg=g.bit_length()-1; k=n-dg
    if k<=0: return True
    G=[g<<j for j in range(k)]
    M=[]
    for a in range(k):
        row=0
        for b in range(k):
            if bin(G[a]&G[b]).count('1')&1: row|=1<<b
        M.append(row)
    return rank2(M)==k
def ppow(p,e):
    r=1
    for _ in range(e): r=pmul(r,p)
    return r
polys={'Phi9 (x^6+x^3+1)':0b1001001,'Phi27':(1<<18)|(1<<9)|1,'x^4+x^3+x^2+x+1':0b11111,'x^2+x+1':0b111,
       'x^6+x^5+x^4+x^2+1? (not irr check)':0}
for name,p in polys.items():
    if not p: continue
    d=p.bit_length()-1
    for T in range(0,5):
        N=2**T; n=d*N
        if n>400: break
        bad=[i for i in range(N+1) if not is_lcd(ppow(p,i),n)]
        print(name,'T',T,'n',n,'non-LCD exponents i:',bad,flush=True)
