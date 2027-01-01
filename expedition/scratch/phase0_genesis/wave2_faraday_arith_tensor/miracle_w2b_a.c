#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include <time.h>

static uint8_t depth[1u<<26];
static unsigned n, M;
static unsigned F(unsigned x) {
    unsigned r = (x>>1) | ((x&1)<<(n-1));
    unsigned c = (x^r^(x+r+1))>>1;
    return (x+(r^c)) & M;
}
static unsigned slow(unsigned x) {
    unsigned h=1, z=0;
    for (unsigned i=0;i<n;i++) {
        unsigned y=(x>>((i+1)%n))&1;
        h=(h+((x>>i)&1)+y)>>1;
        z|=(y^h)<<i;
    }
    return (x+z)&M;
}
int main(void) {
    for(n=3;n<=26;n++) {
        M=(1u<<n)-1;
        unsigned p=(n-1)|1, seed=(1u<<p)-2, y=seed;
        memset(depth,0,M+1);
        assert(F(0)==0 && F(M)==M);
        for(unsigned j=0;j<p;j++) {
            assert(y && y!=M && !depth[y]);
            depth[y]=1;
            y=F(y);
        }
        assert(y==seed);
        unsigned max=0;
        for(unsigned x=1;x<M;x++) {
            if(n<=16) assert(F(x)==slow(x));
            y=x;
            unsigned d=0;
            while(!depth[y]) {depth[y]=255; y=F(y); ++d;}
            assert(depth[y]!=255);
            d+=depth[y]-1;
            assert(d<254);
            if(d>max) max=d;
            for(y=x;depth[y]==255;y=F(y)) depth[y]=1+d--;
        }
        int h=n==3?2:(int)n+31-__builtin_clz(n-3)-3;
        if(h<(int)(n&~1u)) h=n&~1u;
        assert(max==(unsigned)h);
        if(n>=11) assert(depth[2]==max+1);
        printf("A n=%u period=%u basin=%u max_tail=%u\n",n,p,M-1,max);
    }
    fprintf(stderr,"A CPU %.6f s\n",(double)clock()/CLOCKS_PER_SEC);
}
