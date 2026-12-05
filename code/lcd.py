# polycyclic codes in F2[x]/<f>, f=(x^2+x+1)^(2^eta) = x^(2^(eta+1))+x^(2^eta)+1 ; ideals gen by g=(x^2+x+1)^i
# LCD (Euclidean) iff G G^T invertible over GF(2), G rows = x^j g, j<n-deg g
import sys
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def rank2(rows):
    rows=list(rows); r=0; piv={}
    basis=[]
    for v in rows:
        for b in basis:
            v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def lcd_check(eta):
    n=2**(eta+1); res=[]
    for i in range(0,2**eta+1):
        g=1
        for _ in range(i): g=pmul(g,0b111)
        k=n-2*i
        if k==0: continue
        G=[g<<j for j in range(k)]
        # Gram matrix entries <x^a g, x^b g> = parity of popcount(g<<a & g<<b)
        M=[]
        for a in range(k):
            row=0
            for b in range(k):
                if bin(G[a]&G[b]).count('1')&1: row|=1<<b
            M.append(row)
        r=rank2(M)
        res.append((i,k,r==k))
    return res
if __name__=="__main__":
 for eta in range(1,int(sys.argv[1])+1):
     R=lcd_check(eta)
     bad=[(i,k) for i,k,ok in R if not ok]
     print('eta',eta,'n',2**(eta+1),'codes',len(R),'non-LCD',bad,flush=True)
