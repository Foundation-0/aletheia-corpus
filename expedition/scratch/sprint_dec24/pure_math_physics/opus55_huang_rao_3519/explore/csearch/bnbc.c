// exploration engine (NOT a certificate): exists maximal intersecting F ⊆ C([n],k), shifted on outside points,
// with deg_i >= t for all i in T={0..k+1}?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32;
int n,k,t,Tn,N;
u32 *mask; int **dis,*ndis; int **lft,*nlft,**rgt,*nrgt; int **cont,*ncont;
signed char *val; int *trail,tp; int *ub,*inc; int *cntfree; // cntfree[A]=#partners not out
long long nodes=0;
int *queue_a; signed char *queue_v; int qh,qt;
static int popc(u32 x){return __builtin_popcount(x);}
static void setv(int a,int v){
  val[a]=v; trail[tp++]=a;
  for(int i=0;i<Tn;i++) if(mask[a]>>i&1){ if(v==1) inc[i]++; else ub[i]--; }
  if(v==-1) for(int j=0;j<ndis[a];j++) cntfree[dis[a][j]]--;
}
static void unset(int a){
  int v=val[a];
  for(int i=0;i<Tn;i++) if(mask[a]>>i&1){ if(v==1) inc[i]--; else ub[i]++; }
  if(v==-1) for(int j=0;j<ndis[a];j++) cntfree[dis[a][j]]++;
  val[a]=0;
}
static void push(int a,int v){queue_a[qt]=a;queue_v[qt]=v;qt++;}
static int propagate(){
  while(qh<qt){
    int a=queue_a[qh],v=queue_v[qh];qh++;
    if(val[a]==v) continue;
    if(val[a]==-v) return 0;
    setv(a,v);
    if(v==1){
      for(int j=0;j<ndis[a];j++){int b=dis[a][j]; if(val[b]==1) return 0; if(val[b]==0) push(b,-1);}
      for(int j=0;j<nlft[a];j++) push(lft[a][j],1);
    } else {
      for(int j=0;j<nrgt[a];j++) push(rgt[a][j],-1);
      // maximality: a is out => needs some partner in
      // check partners of a's partners: for each partner b of a, cntfree changed for b's... handled below
      for(int j=0;j<ndis[a];j++){int b=dis[a][j];
        if(cntfree[b]==0){ if(val[b]==-1) return 0; if(val[b]==0) push(b,1);} 
        else if(cntfree[b]==1 && val[b]==-1){ // unique non-out partner must be in
          for(int l=0;l<ndis[b];l++){int c=dis[b][l]; if(val[c]!=-1){ push(c,1); break;}}
        }
      }
      if(cntfree[a]==0) return 0;
      if(cntfree[a]==1){ for(int l=0;l<ndis[a];l++){int c=dis[a][l]; if(val[c]!=-1){push(c,1);break;}} }
    }
  }
  for(int i=0;i<Tn;i++) if(ub[i]<t) return 0;
  return 1;
}
static void undo(int mark){ while(tp>mark) unset(trail[--tp]); }
int found=0;
static int dfs(){
  nodes++;
  if((nodes&((1<<22)-1))==0){fprintf(stderr,"nodes=%lld depth=%d\n",nodes,tp);}
  int bi=-1,bs=1<<30;
  for(int i=0;i<Tn;i++){ if(inc[i]>=t) continue; int s=ub[i]-t; if(s<bs){bs=s;bi=i;} }
  if(bi<0){found=1;return 1;}
  int best=-1,bsc=-1;
  for(int j=0;j<ncont[bi];j++){int a=cont[bi][j]; if(val[a]) continue;
    int sc=popc(mask[a]&((1u<<Tn)-1))*100000-ndis[a]; if(sc>bsc){bsc=sc;best=a;}}
  for(int v=1;v>=-1;v-=2){
    int mark=tp; qh=qt=0; push(best,v);
    if(propagate()){ if(dfs()) return 1; }
    undo(mark);
  }
  return 0;
}
int main(int argc,char**argv){
  k=atoi(argv[1]); n=atoi(argv[2]); t=atoi(argv[3]); Tn=k+2;
  // enumerate k-subsets
  int cap=1; for(int i=0;i<k;i++) cap=cap*(n-i)/(i+1); N=cap;
  mask=malloc(N*sizeof(u32)); int c=0;
  int *idx=malloc(sizeof(int)<<n); memset(idx,-1,sizeof(int)<<n);
  for(u32 m=0;m<(1u<<n);m++) if(popc(m)==k){mask[c]=m; idx[m]=c; c++;}
  dis=malloc(N*sizeof(int*)); ndis=calloc(N,sizeof(int));
  for(int a=0;a<N;a++){ dis[a]=malloc(N*sizeof(int)); for(int b=0;b<N;b++) if(!(mask[a]&mask[b])) dis[a][ndis[a]++]=b; dis[a]=realloc(dis[a],(ndis[a]+1)*sizeof(int)); }
  lft=malloc(N*sizeof(int*)); nlft=calloc(N,sizeof(int)); rgt=malloc(N*sizeof(int*)); nrgt=calloc(N,sizeof(int));
  for(int a=0;a<N;a++){ lft[a]=malloc(n*n*sizeof(int)); rgt[a]=malloc(n*n*sizeof(int)); }
  for(int a=0;a<N;a++) for(int j=Tn;j<n;j++) if(mask[a]>>j&1) for(int i=Tn;i<j;i++) if(!(mask[a]>>i&1)){
     int b=idx[mask[a]^(1u<<j)^(1u<<i)]; lft[a][nlft[a]++]=b; rgt[b][nrgt[b]++]=a; }
  cont=malloc(Tn*sizeof(int*)); ncont=calloc(Tn,sizeof(int));
  for(int i=0;i<Tn;i++){cont[i]=malloc(N*sizeof(int)); for(int a=0;a<N;a++) if(mask[a]>>i&1) cont[i][ncont[i]++]=a;}
  val=calloc(N,1); trail=malloc(N*sizeof(int)); ub=malloc(Tn*sizeof(int)); inc=calloc(Tn,sizeof(int)); cntfree=malloc(N*sizeof(int));
  for(int i=0;i<Tn;i++) ub[i]=ncont[i];
  for(int a=0;a<N;a++) cntfree[a]=ndis[a];
  queue_a=malloc(64*N*sizeof(int)); queue_v=malloc(64*N);
  int r=0;
  if(argc>4){ // Sym(T) orbit split on the pattern of C(T,k)
    int ts[64],nts=0; for(int a=0;a<N;a++) if(mask[a]<(1u<<Tn)) ts[nts++]=a;
    // all perms of T
    int perm[16]; for(int i=0;i<Tn;i++) perm[i]=i;
    int np=1; for(int i=2;i<=Tn;i++) np*=i;
    int *pm=malloc((size_t)np*nts*sizeof(int)); // pm[p*nts+j] = index in ts of image of ts[j]
    int tsidx[1<<16]; for(int j=0;j<nts;j++) tsidx[mask[ts[j]]]=j;
    for(int p=0;p<np;p++){
      for(int j=0;j<nts;j++){ u32 m=0; for(int i=0;i<Tn;i++) if(mask[ts[j]]>>i&1) m|=1u<<perm[i]; pm[p*nts+j]=tsidx[m]; }
      // next permutation
      int i=Tn-2; while(i>=0&&perm[i]>perm[i+1]) i--; if(i<0) break; int j=Tn-1; while(perm[j]<perm[i]) j--; int tmp=perm[i];perm[i]=perm[j];perm[j]=tmp;
      for(int a=i+1,b=Tn-1;a<b;a++,b--){tmp=perm[a];perm[a]=perm[b];perm[b]=tmp;}
    }
    long norb=0; long long totnodes=0;
    for(unsigned long pat=0;pat<(1ul<<nts);pat++){
      int canon=1;
      for(int p=1;p<np&&canon;p++){ unsigned long q=0; for(int j=0;j<nts;j++) if(pat>>j&1) q|=1ul<<pm[p*nts+j]; if(q<pat) canon=0; }
      if(!canon) continue;
      norb++;
      qh=qt=0; for(int j=0;j<nts;j++) push(ts[j],(pat>>j&1)?1:-1);
      int ok=propagate();
      if(ok && dfs()){ r=1; printf("FEASIBLE at pattern %lu\n",pat); break; }
      undo(0);
    }
    printf("orbits=%ld\n",norb);
  } else r=dfs();
  printf("k=%d n=%d t=%d feasible=%d nodes=%lld\n",k,n,t,r,nodes);
  if(r){ for(int a=0;a<N;a++) if(val[a]==1){printf("{");for(int i=0;i<n;i++) if(mask[a]>>i&1) printf("%d,",i); printf("}");} printf("\n");}
  return 0;
}
