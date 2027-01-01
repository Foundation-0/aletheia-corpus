// gcc -O3 -std=c11 sweep_skew.c && ./a.out
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
typedef uint32_t Set;
static int a[13][13],pf[8192],edge[32][32];
static Set adj[32];
static int best,ways,total;
static int gcd(int x,int y){return y?gcd(y,x%y):x;}
static int first(Set s){return __builtin_ctz(s);}
static void arc(int i,int j,int v){a[i][j]=v; a[j][i]=-v;}
static int expand(Set s){
    int i=31-__builtin_clz(s),r=0,d=1; s ^= 1u<<i;
    for(Set t=s;t;t&=t-1,d=-d) r+=d*a[first(t)][i]*pf[s^(t&-t)];
    return r;
}
static void cliques(Set c,int n){
    ++total;
    if(n>best) best=n,ways=0;
    if(n==best) ++ways;
    for(;c;c&=c-1) cliques(c&adj[first(c)],n+1);
}
int main(void){
    int p[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    int want[]={13,10,10,12,8,9,8,8,7,8,7,7,7,7},maxn[14]={0},count[14]={0};
    pf[0]=1;
    for(int m=0;m<1024;m++){
        int x=m;
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,x>>=(i>0)) arc(i,j,i&&(x&1)?-1:1);
        for(int s=1;s<64;s++)if(!__builtin_parity(s)) pf[s]=expand(s);
        // Compute each 8-Pfaffian with final edge zero. Restoring the edge adds ±pf[63].
        for(int u=0;u<32;u++)for(int v=u+1;v<32;v++){
            for(int i=0;i<6;i++){arc(i,6,(2*u>>i&1)?-1:1);arc(i,7,(2*v>>i&1)?-1:1);}
            for(int i=0;i<6;i++){int s=127^(1<<i);pf[s]=expand(s);}
            arc(6,7,0); edge[u][v]=expand(255);
        }
        for(int k=0;k<14;k++)if(pf[63]%p[k]){
            best=maxn[k]; ways=count[k];
            for(int u=0;u<32;u++){adj[u]=0;for(int v=u+1;v<32;v++)
                if((edge[u][v]*edge[u][v]-pf[63]*pf[63])%p[k]==0) adj[u]|=1u<<v;}
            cliques(~(Set)0,6);maxn[k]=best;count[k]=ways;
        }
    }
    for(int k=0;k<14;k++){printf("p=%d max=%d count=%d\n",p[k],maxn[k],count[k]);assert(maxn[k]==want[k]);}
    printf("Compatible sets = %d\n",total); assert(total==5838488);
    // C13 has steps 1,2,3,5,6,9. Principal Pfaffian gcd ratios give paired Smith entries.
    for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)arc(i,j,(0x26e>>(j-i)&1)?1:-1);
    int d[7]={1},nonzero=0;
    for(int s=1;s<8192;s++)if(!__builtin_parity(s)){
        int k=__builtin_popcount(s)/2,z=abs(pf[s]=expand(s));
        d[k]=gcd(d[k],z); if(k==3&&z%3)nonzero++;
    }
    int expect[]={1,1,1,1,3,3,39};
    for(int k=1;k<=6;k++)assert(d[k]==d[k-1]*expect[k]);
    printf("C13 invertible six-sets mod 3 = %d\n",nonzero);
    assert(nonzero==1313&&nonzero*720==39*count[0]);
}
