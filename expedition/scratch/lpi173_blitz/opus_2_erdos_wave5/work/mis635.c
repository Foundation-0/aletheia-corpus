#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
int N,T; u128 adj[130]; int best; u128 bestset;
static int pc(u128 x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
static int lowbit(u128 x){unsigned long long lo=(unsigned long long)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((unsigned long long)(x>>64));}
// compat graph: vertices compatible (no conflict). Max clique in compat graph.
u128 comp[130];
void expand(u128 R,int sz,u128 P){
  if(P==0){ if(sz>best){best=sz;bestset=R;} return;}
  // greedy colouring bound
  int order[130],col[130],n=0; u128 Q=P; int c=0;
  while(Q){ c++; u128 Avail=Q; while(Avail){int v=lowbit(Avail); Avail&=~((u128)1<<v); Avail&=~comp[v]; Q&=~((u128)1<<v); order[n]=v; col[n]=c; n++;} }
  for(int i=n-1;i>=0;i--){
    if(sz+col[i]<=best) return;
    int v=order[i];
    expand(R|((u128)1<<v),sz+1,P&comp[v]);
    P&=~((u128)1<<v);
  }
}
int main(int argc,char**argv){
  T=atoi(argv[1]); int Nmax=atoi(argv[2]);
  for(N=1;N<=Nmax;N++){
    for(int i=0;i<N;i++){comp[i]=0;}
    for(int a=1;a<=N;a++)for(int b=a+1;b<=N;b++){ int d=b-a; int conf=(d>=T && b%d==0); if(!conf){comp[a-1]|=(u128)1<<(b-1);comp[b-1]|=(u128)1<<(a-1);} }
    best=0; u128 P=0; for(int i=0;i<N;i++) P|=(u128)1<<i;
    expand(0,0,P);
    printf("%d %d :",N,best); for(int i=0;i<N;i++) if((bestset>>i)&1) printf(" %d",i+1); printf("\n"); fflush(stdout);
  }
}
