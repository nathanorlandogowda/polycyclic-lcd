# Exact criterion for general g (g(0)=1): dim Hull(<g>_n) = dim ker[(L,H) -> L + x^n H mod g*g^rev], deg L,H < d
import sys, random
sys.path.insert(0,'.')
from crit import pmul, pmod, rank2, hull_direct, rev
def hull_crit_gen(g,n):
    d=g.bit_length()-1
    if n-d<=0: return 0
    m=pmul(g,rev(g)); y=pmod(1<<n,m)
    cols=[1<<i for i in range(d)]+[pmod(pmul(y,1<<i),m) for i in range(d)]
    return 2*d-rank2(cols)
random.seed(7); bad=0; tot=0; nz=0
for _ in range(6000):
    d=random.randint(1,9); g=random.getrandbits(d)|(1<<d)|1
    n=random.randint(d,d+35)
    h1=hull_direct(g,n); h2=hull_crit_gen(g,n); tot+=1; nz+=(h1>0)
    if h1!=h2: bad+=1; print('MISMATCH',bin(g),n,h1,h2)
print('random g (g(0)=1):',tot,'tests,',nz,'with nonzero hull, mismatches',bad)
