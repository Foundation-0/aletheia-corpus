// Exhaustively compare recurrent Hamming-changing edges, two rules differing at 01110.
#include <stdio.h>
#include <time.h>
#include <assert.h>
#include <string.h>
enum { MAX = 1<<24 };
static int next[MAX], indeg[MAX], queue[MAX], active[MAX];
static int gcd(int a,int b){ return b?gcd(b,a%b):a; }
static unsigned charge(unsigned x,unsigned n){
    unsigned z=x|(x<<n), b=z>>1, c=z>>2, d=z>>3;
    return __builtin_popcount(~(z^d)&~(b^c)&~(z&b)&((1u<<n)-1));
}
int main(void){
    clock_t start=clock();
    puts("L core0 core1 changed0 changed1 lcm0 lcm1 differing_edges");
    for(int n=4;n<=24;n++){
        int m=1<<n,core[2],changed[2]={0},period[2]={1,1},diff=0;
        memset(active,0,m*sizeof(int));
        for(int k=0;k<=1;k++){
            unsigned rule=0xf4f690f4u^(k<<14);
            memset(indeg,0,m*sizeof(int));
            for(int x=0;x<m;x++){
                unsigned z=(unsigned)x|((unsigned)x<<n),y=0;
                for(int j=0;j<n;j++) y|=((rule>>((z>>j)&31))&1u)<<j;
                next[x]=y; indeg[y]++;
                assert(charge(x,n)==charge(y,n));
            }
            int p=0;
            for(int x=0;x<m;x++)if(!indeg[x])queue[p++]=x;
            for(int i=0;i<p;i++){
                int y=next[queue[i]];
                if(!--indeg[y])queue[p++]=y;
            }
            core[k]=m-p;
            for(int x=0;x<m;x++)if(indeg[x]){
                int j=x,d=0;
                do {
                    indeg[j]=0; d++;
                    int y=next[j];
                    if(__builtin_popcount(j)!=__builtin_popcount(y)){
                        changed[k]++;
                        if(!k)active[j]=y+1;
                        else if(active[j]==y+1)active[j]=0;
                        else diff++;
                    }
                    j=y;
                } while(j!=x);
                long long t=(long long)period[k]/gcd(period[k],d)*d;
                assert(t<2147483647); period[k]=t;
            }
        }
        for(int j=0;j<m;j++)diff+=active[j]!=0;
        printf("%d %d %d %d %d %d %d %d\n",n,core[0],core[1],changed[0],changed[1],period[0],period[1],diff);
        assert(!diff && period[0]==period[1] && 2*n%period[0]==0);
    }
    printf("CPU_seconds %.6f\n",(double)(clock()-start)/CLOCKS_PER_SEC);
}
