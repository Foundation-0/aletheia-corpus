/* Exact F(t) = min_n f(n,t) via the ruler model.
   f(n,t) = #distinct (min(v_p(n+x),K_p))_{p<t} over x=1..t, K_p = least k with p^k > t.
   (A position with v_p >= K_p is unique in the window for that p, hence a singleton
    label; capping at K_p therefore preserves the partition of positions by s_t-value.)
   DFS over primes p <= t/2 (increasing) choosing beta_p mod p^K_p (deduped patterns),
   partition refinement is monotone => prune when #classes >= best.
   Primes p in (t/2,t): completion cost is 0 if a singleton class exists in (t-p1,p1]
   (p1 = least prime > t/2), else 1 (pile all of them on x0=ceil(t/2)).
   Outputs F(t) and one optimal beta (residue per prime, for the CRT witness). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXT 80
int t, np, primes[40], K[40], pk[40];
int npat[40]; unsigned char *pat[40]; long *patb[40];
int best; long bestb[40], curb[40];
int nsmall; int p1;
static int vcap(long m,int p,int k){int v=0;while(v<k && m%p==0){m/=p;v++;}return v;}
long long nodes=0;
static int completion(const int *cls,int ncls){
  if(p1<0) return 0;
  int cnt[MAXT]; memset(cnt,0,sizeof cnt);
  for(int x=0;x<t;x++) cnt[cls[x]]++;
  for(int x=1;x<=t;x++){ if(x>t-p1 && x<=p1 && cnt[cls[x-1]]==1) return 0; }
  return 1;
}
static void dfs(int i,const int *cls,int ncls){
  nodes++;
  if(ncls>=best) return;
  if(i==nsmall){ int c=ncls+completion(cls,ncls); if(c<best){best=c; memcpy(bestb,curb,sizeof curb);} return; }
  int map[MAXT*8]; int ncl[MAXT];
  for(int j=0;j<npat[i];j++){
    unsigned char *v=pat[i]+(long)j*t;
    for(int q=0;q<ncls*8;q++) map[q]=-1;
    int c=0;
    for(int x=0;x<t;x++){int key=cls[x]*8+v[x]; if(map[key]<0) map[key]=c++; ncl[x]=map[key];}
    if(c>=best) continue;
    curb[i]=patb[i][j];
    dfs(i+1,ncl,c);
  }
}
int main(int argc,char**argv){
  t=atoi(argv[1]);
  np=0; for(int p=2;p<t;p++){int ok=1;for(int d=2;d*d<=p;d++) if(p%d==0){ok=0;break;} if(ok) primes[np++]=p;}
  nsmall=0; p1=-1;
  for(int i=0;i<np;i++){ if(2*primes[i]<=t) nsmall++; else if(p1<0) p1=primes[i]; }
  for(int i=0;i<nsmall;i++){
    int p=primes[i]; int k=0; long q=1; while(q<=t){q*=p;k++;} K[i]=k; pk[i]=q;
    pat[i]=malloc((size_t)q*t); patb[i]=malloc(sizeof(long)*q); npat[i]=0;
    for(long b=0;b<q;b++){
      unsigned char v[MAXT]; for(int x=1;x<=t;x++) v[x-1]=vcap(x+b,p,k);
      int dup=0;
      for(int j=0;j<npat[i]&&!dup;j++) if(!memcmp(pat[i]+(long)j*t,v,t)) dup=1;
      if(!dup && i==0){ /* reflection canonical: x->t+1-x */
        unsigned char r[MAXT]; for(int x=0;x<t;x++) r[x]=v[t-1-x];
        if(memcmp(r,v,t)<0){ /* keep only if reflected version not smaller; check reflected exists later */ dup=2; }
      }
      if(!dup){ memcpy(pat[i]+(long)npat[i]*t,v,t); patb[i][npat[i]]=b; npat[i]++; }
    }
  }
  best=t+1; int cls[MAXT]; for(int x=0;x<t;x++) cls[x]=0;
  if(t==1){printf("t=1 F=1\n");return 0;}
  dfs(0,cls,1);
  printf("t=%d F=%d nodes=%lld beta:",t,best,nodes);
  for(int i=0;i<nsmall;i++) printf(" %d:%ld/%d",primes[i],bestb[i],pk[i]);
  printf(" large_from=%d\n",p1);
  return 0;
}
