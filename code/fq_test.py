# Over F_q (q prime): C = {a g : deg a < n-d} in F_q^n, LCD iff Gram G G^T invertible mod q.
import sys
def pmul(a,b,q):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%q
    return r
def rank(M,q):
    M=[r[:] for r in M]; rk=0; cols=len(M[0]) if M else 0
    for c in range(cols):
        p=next((i for i in range(rk,len(M)) if M[i][c]%q),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; inv=pow(M[rk][c],q-2,q)
        M[rk]=[x*inv%q for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]:
                f=M[i][c]; M[i]=[(x-f*y)%q for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def lcd(g,n,q):
    d=len(g)-1; k=n-d
    G=[[0]*i+g+[0]*(n-d-1-i) for i in range(k)]
    Gram=[[sum(x*y for x,y in zip(G[a],G[b]))%q for b in range(k)] for a in range(k)]
    return rank(Gram,q)==k
for q in (2,5,11,3,7,13):
    res=[]
    for s in (1,2):
        n=q**s
        w=[1,1,1]
        g=[1]
        for j in range(1,n//2+1):
            g=pmul(g,w,q)
            if 2*len(g)-2>2*n: break
            res.append((n,j,lcd(g,n,q)))
    bad=[(n,j) for n,j,ok in res if not ok]
    print('q',q,'q mod 3',q%3,'codes',len(res),'non-LCD (n,j):',bad[:12],flush=True)
