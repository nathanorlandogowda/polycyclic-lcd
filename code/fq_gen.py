# Over F_p (p = 2 mod 3): every monic g | x^{2n}+x^n+1 with g*g^rev | x^{2n}+x^n+1 and deg g <= n gives an LCD code in F_p^n.
import itertools, warnings; warnings.filterwarnings('ignore')
from sympy import symbols, Poly, factor_list
X=symbols('x')
def rank(M,q):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(rk,len(M)) if M[i][c]%q),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; inv=pow(M[rk][c],q-2,q); M[rk]=[x*inv%q for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]%q:
                f=M[i][c]; M[i]=[(x-f*y)%q for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def lcd(gc,n,q):  # gc low->high coeffs
    d=len(gc)-1; k=n-d
    if k<=0: return True
    G=[[0]*i+gc+[0]*(k-1-i) for i in range(k)]
    Gram=[[sum(x*y for x,y in zip(G[a],G[b]))%q for b in range(k)] for a in range(k)]
    return rank(Gram,q)==k
for q in (5,11,17,3,7):
    tested=0; bad=0; nsr=0
    for n in range(1,13):
        F=Poly(X**(2*n)+X**n+1,X,modulus=q)
        fl=factor_list(F.as_expr(),modulus=q)[1]
        facs=[(Poly(f,X,modulus=q),e) for f,e in fl]
        for combo in itertools.product(*[range(e+1) for f,e in facs]):
            g=Poly(1,X,modulus=q)
            for (f,e),c in zip(facs,combo): g=g*f**c
            if g.degree()>n or g.degree()<1: continue
            gr=Poly(list(reversed(g.all_coeffs())),X,modulus=q)
            if F.rem(g*gr).is_zero:
                gc=[int(c)%q for c in reversed(g.all_coeffs())]
                ok=lcd(gc,n,q); tested+=1; bad+=(not ok)
                if (g.monic()!=gr.monic()): nsr+=1
    print('q',q,'q%3',q%3,'codes with g*g^rev | x^2n+x^n+1 (n<=12):',tested,'non-self-reciprocal among them',nsr,'non-LCD',bad,flush=True)
