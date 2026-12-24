/* E1: exhaustive over all labeled graphs on n vertices with exactly k edges; counts GOOD graphs (bitmask DP). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n; static uint32_t H[1<<10]; static uint8_t E[1<<10];
static int good(const uint32_t*adj){ uint32_t full=(1u<<n)-1; memset(H,0,sizeof H);
  for(uint32_t m=1;m<=full;m++){int lo=__builtin_ctz(m);uint32_t r=m&(m-1);E[m]=E[r]+__builtin_popcount(adj[lo]&r);}
  for(int v=0;v<n;v++)H[1u<<v]=1u<<v;
  for(uint32_t m=1;m<=full;m++){uint32_t en=H[m]; if(!en)continue; int s=__builtin_ctz(m),k=__builtin_popcount(m);
    if(k>=3&&(en&adj[s])&&E[m]>=2*k) return 0;
    for(int x=0;x<n;x++) if((en>>x)&1){ uint32_t nb=adj[x]&~m&~((2u<<s)-1); for(int w=0;w<n;w++) if((nb>>w)&1) H[m|(1u<<w)]|=1u<<w; } }
  return 1; }
int main(int argc,char**argv){ n=atoi(argv[1]); int k=atoi(argv[2]); int P=n*(n-1)/2; int pu[64],pv[64],q=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){pu[q]=i;pv[q]=j;q++;}
  uint64_t cnt=0,goodc=0; if(k>P){printf("n=%d k=%d total=0 good=0\n",n,k);return 0;}
  uint64_t x=(k==0)?0:((1ULL<<k)-1), lim=1ULL<<P;
  while(x<lim){ uint32_t adj[32]={0}; uint64_t y=x; while(y){int b=__builtin_ctzll(y); y&=y-1; adj[pu[b]]|=1u<<pv[b]; adj[pv[b]]|=1u<<pu[b];}
    cnt++; goodc+=good(adj);
    if(k==0) break; uint64_t c=x&-x, r=x+c; x=(((r^x)>>2)/c)|r; }
  printf("n=%d k=%d total=%llu good=%llu\n",n,k,(unsigned long long)cnt,(unsigned long long)goodc); return 0; }
