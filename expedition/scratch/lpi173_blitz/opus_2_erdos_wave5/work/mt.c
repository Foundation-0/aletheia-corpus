#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
u128 comp[130]; int best;
static int lowbit(u128 x){unsigned long long lo=(unsigned long long)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((unsigned long long)(x>>64));}
void expand(int sz,u128 P){
  if(P==0){ if(sz>best)best=sz; return;}
  int order[130],col[130],k=0; u128 Q=P; int c=0;
  while(Q){ c++; u128 Av=Q; while(Av){int v=lowbit(Av); Av&=~((u128)1<<v); Av&=~comp[v]; Q&=~((u128)1<<v); order[k]=v; col[k]=c; k++;} }
  for(int i=k-1;i>=0;i--){ if(sz+col[i]<=best) return; int v=order[i]; expand(sz+1,P&comp[v]); P&=~((u128)1<<v);} }
int M(int t,int N){ for(int i=0;i<N;i++){comp[i]=0;for(int j=0;j<N;j++) if(i!=j){int a=(i<j?i:j)+1,b=(i<j?j:i)+1,d=b-a; if(!(d>=t && b%d==0)) comp[i]|=(u128)1<<j;}}
 best=0; u128 P=0; for(int i=0;i<N;i++) P|=(u128)1<<i; expand(0,P); return best;}
int main(int argc,char**argv){int T=atoi(argv[1]); for(int t=1;t<=T;t++){ printf("t=%d:",t); for(int N=1;N<=127 && N<=12*t;N++) printf(" %d",M(t,N)); printf("\n"); fflush(stdout);} }
