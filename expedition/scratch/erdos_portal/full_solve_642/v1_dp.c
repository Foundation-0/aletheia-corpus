/* Independent verifier V1: bitmask DP over vertex subsets.  G is GOOD iff no subset S (|S|>=3)
   with G[S] Hamiltonian and e(G[S]) >= 2|S|  (cycle C on S has e(G[S])-|S| chords).  Integers only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); char line[1<<16]; int allok=1;
  while(fgets(line,sizeof line,f)){ if(line[0]=='#'||line[0]=='\n') continue;
    char name[256]="?",expect[16]=""; int n=-1; char *colon=strchr(line,':'); *colon=0;
    for(char*tok=strtok(line," ");tok;tok=strtok(NULL," ")){ if(!strncmp(tok,"name=",5))strcpy(name,tok+5); else if(!strncmp(tok,"n=",2))n=atoi(tok+2); else if(!strncmp(tok,"expect=",7))strcpy(expect,tok+7);}
    uint32_t adj[32]={0}; int e=0; char*p=colon+1; int a,b,c;
    while(sscanf(p," %d-%d%n",&a,&b,&c)==2){ p+=c; if(a==b||((adj[a]>>b)&1)){printf("bad input\n");return 2;} adj[a]|=1u<<b; adj[b]|=1u<<a; e++; }
    uint32_t full=(1u<<n)-1; uint32_t *H=calloc((size_t)1<<n,4); uint8_t *E=calloc((size_t)1<<n,1); uint32_t badS=0;
    for(uint32_t m=1;m<=full;m++){ int lo=__builtin_ctz(m); uint32_t r=m&~(1u<<lo); E[m]=E[r]+__builtin_popcount(adj[lo]&r); }
    for(int v=0;v<n;v++) H[1u<<v]=1u<<v;      /* H[m] = set of endpoints of Ham. paths of G[m] starting at min(m) */
    for(uint32_t m=1;m<=full && !badS;m++){ uint32_t ends=H[m]; if(!ends) continue; int s=__builtin_ctz(m), k=__builtin_popcount(m);
      if(k>=3){ uint32_t close=ends&adj[s]; if(close && E[m]>=2*k){ badS=m; break; } }
      for(int x=0;x<n;x++) if((ends>>x)&1) for(int w=s+1;w<n;w++) if(((adj[x]>>w)&1) && !((m>>w)&1)) H[m|(1u<<w)]|=1u<<w; }
    const char*verdict=badS?"BAD":"GOOD"; int match=(!expect[0])||!strcmp(expect,verdict); allok&=match;
    printf("%s n=%d e=%d %s S=0x%x %s\n",name,n,e,verdict,badS,match?"OK":"MISMATCH"); free(H); free(E); }
  printf(allok?"V1_ALL_MATCH\n":"V1_FAILURE\n"); return allok?0:1; }
