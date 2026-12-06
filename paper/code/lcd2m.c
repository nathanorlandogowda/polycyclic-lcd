// Independent check: C=<P^j> in F2[x]/<P^L>, L=2^T, P=x^(2*3^v)+x^(3^v)+1.
// Method: compute a basis of C^perp by nullspace (RREF of G), then rank([G;Cperp]) must equal n  (<=> C ∩ C^perp = 0).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 1200
#define W ((MAXN+63)/64)
typedef struct{uint64_t w[W];} row;
static int getb(row*r,int i){return (r->w[i>>6]>>(i&63))&1;}
static void setb(row*r,int i){r->w[i>>6]|=1ULL<<(i&63);}
static void xr(row*a,row*b){for(int i=0;i<W;i++)a->w[i]^=b->w[i];}
static int rankof(row*M,int m,int n){ row*A=malloc(sizeof(row)*m); memcpy(A,M,sizeof(row)*m); int r=0;
  for(int c=0;c<n&&r<m;c++){int p=-1;for(int i=r;i<m;i++)if(getb(&A[i],c)){p=i;break;} if(p<0)continue;
    row t=A[p];A[p]=A[r];A[r]=t; for(int i=0;i<m;i++)if(i!=r&&getb(&A[i],c))xr(&A[i],&A[r]); r++;} free(A); return r;}
int main(int argc,char**argv){
  int v=atoi(argv[1]),T=atoi(argv[2]); int t3=1; for(int i=0;i<v;i++)t3*=3; int m=2*t3, L=1<<T, n=m*L;
  if(n>MAXN){printf("too big\n");return 0;}
  // P as bit array
  static int P[MAXN+1],g[MAXN+1],tmp[MAXN+1]; memset(P,0,sizeof P); P[0]=P[t3]=P[2*t3]=1; if(argc>3){memset(P,0,sizeof P);P[0]=P[1]=P[2]=P[3]=P[4]=1;m=4;n=m*L;}
  int bad=0;
  for(int j=1;j<L;j++){
    memset(g,0,sizeof g); g[0]=1; int dg=0;
    for(int e=0;e<j;e++){ memset(tmp,0,sizeof tmp); for(int a=0;a<=dg;a++)if(g[a])for(int b=0;b<=m;b++)if(P[b])tmp[a+b]^=1; dg+=m; memcpy(g,tmp,sizeof g);}
    int k=n-dg; row*G=calloc(k,sizeof(row));
    for(int r=0;r<k;r++)for(int a=0;a<=dg;a++)if(g[a])setb(&G[r],a+r);
    // RREF of G to get pivots, then nullspace basis
    row*A=malloc(sizeof(row)*k); memcpy(A,G,sizeof(row)*k); int piv[MAXN]; int r=0;
    for(int c=0;c<n&&r<k;c++){int p=-1;for(int i=r;i<k;i++)if(getb(&A[i],c)){p=i;break;} if(p<0)continue;
      row t=A[p];A[p]=A[r];A[r]=t; for(int i=0;i<k;i++)if(i!=r&&getb(&A[i],c))xr(&A[i],&A[r]); piv[r++]=c;}
    int isp[MAXN]={0}; for(int i=0;i<r;i++)isp[piv[i]]=1;
    int nd=n-r; row*Mx=calloc(k+nd,sizeof(row)); memcpy(Mx,G,sizeof(row)*k); int q=k;
    for(int f=0;f<n;f++) if(!isp[f]){ row h; memset(&h,0,sizeof h); setb(&h,f); for(int i=0;i<r;i++) if(getb(&A[i],f)) setb(&h,piv[i]); Mx[q++]=h; }
    // sanity: every dual vector orthogonal to every row of G
    for(int a=k;a<q;a++)for(int b=0;b<k;b++){int s=0;for(int i=0;i<W;i++)s^=__builtin_popcountll(Mx[a].w[i]&G[b].w[i])&1; if(s){printf("dual error\n");return 1;}}
    int rk=rankof(Mx,q,n);
    if(rk!=n){bad++; printf("v=%d T=%d j=%d NOT LCD (hull dim %d)\n",v,T,j,n-rk);}
    free(G);free(A);free(Mx);
  }
  printf("v=%d T=%d n=%d codes j=1..%d checked, non-LCD=%d\n",v,T,n,L-1,bad); return 0;}
