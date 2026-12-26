#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
u128 comp[130]; int best; int n;
static int lowbit(u128 x){unsigned long long lo=(unsigned long long)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((unsigned long long)(x>>64));}
void expand(int sz,u128 P){
  if(P==0){ if(sz>best)best=sz; return;}
  int order[130],col[130],k=0; u128 Q=P; int c=0;
  while(Q){ c++; u128 Av=Q; while(Av){int v=lowbit(Av); Av&=~((u128)1<<v); Av&=~comp[v]; Q&=~((u128)1<<v); order[k]=v; col[k]=c; k++;} }
  for(int i=k-1;i>=0;i--){ if(sz+col[i]<=best) return; int v=order[i]; expand(sz+1,P&comp[v]); P&=~((u128)1<<v);} }
int main(int argc,char**argv){ int T=atoi(argv[1]),N0=atoi(argv[2]),N1=atoi(argv[3]);
 for(int N=N0;N<=N1;N++){ int M=N/2; int el[130]; n=0;
  for(int x=M+1;x<=N;x++){ if((x&(x-1))==0) continue; el[n++]=x; }
  if(n>128){printf("too big\n");return 0;}
  for(int i=0;i<n;i++){comp[i]=0; for(int j=0;j<n;j++) if(i!=j){int a=el[i]<el[j]?el[i]:el[j], b=el[i]^el[j]^a; int d=b-a; int conf=(d>=T && b%d==0); if(!conf) comp[i]|=(u128)1<<j;}}
  best=0; u128 P=0; for(int i=0;i<n;i++) P|=(u128)1<<i; expand(0,P);
  int odds=0; for(int x=M+1;x<=N;x++) if(x&1) odds++;
  if(best!=odds) printf("N=%d alpha=%d odds=%d\n",N,best,odds);
 } printf("done\n"); }
