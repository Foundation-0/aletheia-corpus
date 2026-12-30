// exploration engine (NOT a certificate): junta model on S = T ∪ P, |T|=k+2, |P|=2k-1, far points N'=n-3k-1.
// variables U ⊆ S, |U|<=k, k-|U|<=N'. weight C(N',k-|U|). find maximal "intersecting" 𝒰 (conflict: U1∩U2=∅ and (k-u1)+(k-u2)<=N')
// shifted (P ordered, far->P shifts), with sum_{U∋i} w(U) >= t for all i in T.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32; typedef long long ll;
int n,k,Tn,Pn,Sn,Np,N; ll t;
u32 *mask; ll *w; int **dis,*ndis,**lft,*nlft,**rgt,*nrgt,**cont,*ncont;
signed char *val; int *trail,tp; ll *ub,*inc; int *cntfree; long long nodes=0;
int *qa; signed char *qv; int qh,qt;
static ll C(ll a,ll b){ if(b<0||a<b) return 0; ll r=1; for(ll i=0;i<b;i++) r=r*(a-i)/(i+1); return r; }
static int popc(u32 x){return __builtin_popcount(x);}
static void setv(int a,int v){ val[a]=v; trail[tp++]=a;
  for(int i=0;i<Tn;i++) if(mask[a]>>i&1){ if(v==1) inc[i]+=w[a]; else ub[i]-=w[a]; }
  if(v==-1) for(int j=0;j<ndis[a];j++) cntfree[dis[a][j]]--; }
static void unset(int a){ int v=val[a];
  for(int i=0;i<Tn;i++) if(mask[a]>>i&1){ if(v==1) inc[i]-=w[a]; else ub[i]+=w[a]; }
  if(v==-1) for(int j=0;j<ndis[a];j++) cntfree[dis[a][j]]++;
  val[a]=0; }
static void push(int a,int v){qa[qt]=a;qv[qt]=v;qt++;}
static int propagate(){
  while(qh<qt){ int a=qa[qh],v=qv[qh];qh++;
    if(val[a]==v) continue; if(val[a]==-v) return 0; setv(a,v);
    if(v==1){ for(int j=0;j<ndis[a];j++){int b=dis[a][j]; if(val[b]==1) return 0; if(val[b]==0) push(b,-1);}
              for(int j=0;j<nlft[a];j++) push(lft[a][j],1); }
    else { for(int j=0;j<nrgt[a];j++) push(rgt[a][j],-1);
      for(int j=0;j<ndis[a];j++){int b=dis[a][j];
        if(cntfree[b]==0){ if(val[b]==-1) return 0; if(val[b]==0) push(b,1);} 
        else if(cntfree[b]==1 && val[b]==-1){ for(int l=0;l<ndis[b];l++){int c=dis[b][l]; if(val[c]!=-1){push(c,1);break;}} } }
      if(cntfree[a]==0) return 0;
      if(cntfree[a]==1){ for(int l=0;l<ndis[a];l++){int c=dis[a][l]; if(val[c]!=-1){push(c,1);break;}} } } }
  for(int i=0;i<Tn;i++) if(ub[i]<t) return 0;
  return 1; }
static void undo(int mark){ while(tp>mark) unset(trail[--tp]); }
static int dfs(){ nodes++;
  int bi=-1; ll bs=0; for(int i=0;i<Tn;i++){ if(inc[i]>=t) continue; ll s=ub[i]-t; if(bi<0||s<bs){bs=s;bi=i;} }
  if(bi<0) return 1;
  int best=-1; ll bsc=-1;
  for(int j=0;j<ncont[bi];j++){int a=cont[bi][j]; if(val[a]) continue;
    ll sc=w[a]*16+popc(mask[a]&((1u<<Tn)-1)); if(sc>bsc){bsc=sc;best=a;}}
  for(int v=1;v>=-1;v-=2){ int mark=tp; qh=qt=0; push(best,v); if(propagate()){ if(dfs()) return 1; } undo(mark); }
  return 0; }
int main(int argc,char**argv){
  k=atoi(argv[1]); n=atoi(argv[2]); Tn=k+2; Pn=2*k-1; Sn=Tn+Pn; Np=n-Sn;
  if(Np<0){printf("n too small for junta model\n");return 1;}
  t=C(n-2,k-2)+1; if(argc>3 && atoll(argv[3])>0) t=atoll(argv[3]);
  int capN=0; for(u32 m=0;m<(1u<<Sn);m++){int u=popc(m); if(u<=k && k-u<=Np) capN++;}
  N=capN; mask=malloc(N*sizeof(u32)); w=malloc(N*sizeof(ll));
  int *idx=malloc(sizeof(int)<<Sn); memset(idx,-1,sizeof(int)<<Sn); int c=0;
  for(u32 m=0;m<(1u<<Sn);m++){int u=popc(m); if(u<=k && k-u<=Np){mask[c]=m; w[c]=C(Np,k-u); idx[m]=c; c++;}}
  dis=malloc(N*sizeof(int*)); ndis=calloc(N,sizeof(int));
  for(int a=0;a<N;a++){ int *tmp=malloc(N*sizeof(int)); int ua=popc(mask[a]);
    for(int b=0;b<N;b++) if(!(mask[a]&mask[b]) && (k-ua)+(k-popc(mask[b]))<=Np) tmp[ndis[a]++]=b;
    dis[a]=realloc(tmp,(ndis[a]+1)*sizeof(int)); }
  lft=malloc(N*sizeof(int*)); nlft=calloc(N,sizeof(int)); rgt=malloc(N*sizeof(int*)); nrgt=calloc(N,sizeof(int));
  for(int a=0;a<N;a++){lft[a]=malloc((Sn*Sn+Sn)*sizeof(int));}
  int *rc=calloc(N,sizeof(int));
  for(int a=0;a<N;a++){ u32 m=mask[a];
    for(int j=Tn;j<Sn;j++) if(m>>j&1) for(int i=Tn;i<j;i++) if(!(m>>i&1)){ lft[a][nlft[a]++]=idx[m^(1u<<j)^(1u<<i)]; }
    if(popc(m)<k) for(int s=Tn;s<Sn;s++) if(!(m>>s&1)){ int b=idx[m|(1u<<s)]; if(b>=0) lft[a][nlft[a]++]=b; } }
  for(int a=0;a<N;a++) for(int j=0;j<nlft[a];j++) rc[lft[a][j]]++;
  for(int b=0;b<N;b++){rgt[b]=malloc((rc[b]+1)*sizeof(int));}
  for(int a=0;a<N;a++) for(int j=0;j<nlft[a];j++){int b=lft[a][j]; rgt[b][nrgt[b]++]=a;}
  cont=malloc(Tn*sizeof(int*)); ncont=calloc(Tn,sizeof(int));
  for(int i=0;i<Tn;i++){cont[i]=malloc(N*sizeof(int)); for(int a=0;a<N;a++) if(mask[a]>>i&1) cont[i][ncont[i]++]=a;}
  val=calloc(N,1); trail=malloc(N*sizeof(int)); ub=calloc(Tn,sizeof(ll)); inc=calloc(Tn,sizeof(ll)); cntfree=malloc(N*sizeof(int));
  for(int i=0;i<Tn;i++) for(int j=0;j<ncont[i];j++) ub[i]+=w[cont[i][j]];
  for(int a=0;a<N;a++) cntfree[a]=ndis[a];
  qa=malloc((size_t)64*N*sizeof(int)); qv=malloc((size_t)64*N);
  // orbit split on pattern of C(T,k)
  int ts[64],nts=0; for(int a=0;a<N;a++) if(mask[a]<(1u<<Tn) && popc(mask[a])==k) ts[nts++]=a;
  int perm[16]; for(int i=0;i<Tn;i++) perm[i]=i; int np=1; for(int i=2;i<=Tn;i++) np*=i;
  int *pm=malloc((size_t)np*nts*sizeof(int)); static int tsidx[1<<12]; for(int j=0;j<nts;j++) tsidx[mask[ts[j]]]=j;
  for(int p=0;p<np;p++){ for(int j=0;j<nts;j++){ u32 m=0; for(int i=0;i<Tn;i++) if(mask[ts[j]]>>i&1) m|=1u<<perm[i]; pm[p*nts+j]=tsidx[m]; }
    int i=Tn-2; while(i>=0&&perm[i]>perm[i+1]) i--; if(i<0) break; int j=Tn-1; while(perm[j]<perm[i]) j--; int tmp=perm[i];perm[i]=perm[j];perm[j]=tmp;
    for(int a=i+1,b=Tn-1;a<b;a++,b--){tmp=perm[a];perm[a]=perm[b];perm[b]=tmp;} }
  long norb=0; int r=0;
  for(unsigned long pat=0;pat<(1ul<<nts);pat++){ int canon=1;
    for(int p=1;p<np&&canon;p++){ unsigned long q=0; for(int j=0;j<nts;j++) if(pat>>j&1) q|=1ul<<pm[p*nts+j]; if(q<pat) canon=0; }
    if(!canon) continue; norb++;
    qh=qt=0; for(int j=0;j<nts;j++) push(ts[j],(pat>>j&1)?1:-1);
    if(propagate() && dfs()){ r=1; break; }
    undo(0); }
  printf("JUNTA k=%d n=%d N'=%d vars=%d t=%lld orbits=%ld feasible=%d nodes=%lld\n",k,n,Np,N,t,norb,r,nodes);
  if(r){ ll d[16]={0}; for(int a=0;a<N;a++) if(val[a]==1){ for(int i=0;i<Sn;i++) if(mask[a]>>i&1) d[i]+=w[a]; }
    printf("T-degrees:"); for(int i=0;i<Tn;i++) printf(" %lld",d[i]); printf("\n"); }
  return 0; }
