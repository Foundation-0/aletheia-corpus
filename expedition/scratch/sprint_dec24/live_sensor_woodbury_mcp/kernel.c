// Single-threaded integer (diagonal ternary + U V^T) x.
// A fixed x of ones. h = V^T x is precomputed (V's first 8 rows diagonal).
// r is simultaneous residual width. All eight components always contribute.
#include <stdint.h>
#include <stddef.h>
#define N (1u<<21)
static int16_t bulk[N], u[8][N], out[N];
static int16_t h[8] = {3,-5,2,-1,4,7,6,-3};
static uint32_t links[N*7], stream[1<<20];
static const unsigned sizes[] = {1024,32768,524288,N};
static unsigned base[4];
static uint32_t rng = 301;
static uint32_t rnd(void){rng = 1664525u*rng + 1013904223u; return rng;}
void setup(void){
    for(unsigned i=0;i<N;i++){
        bulk[i] = (int)(rnd()%3)-1;
        for(int k=0;k<8;k++) u[k][i]=(int)(rnd()%31)-15;
        out[i]=1;
    }
    for(unsigned i=0;i<(1<<20);i++) stream[i]=rnd();
    // One random cycle on cache lines, with the same footprint as each kernel.
    unsigned off=0;
    for(int t=0;t<4;t++){
        base[t]=off;
        unsigned lines=sizes[t]*20/64;
        links[off]=off;
        for(unsigned j=1;j<lines;j++){
            unsigned i=off+16*(rnd()%j), n=off+16*j;
            links[n]=links[i]; links[i]=n;
        }
        off+=lines*16;
    }
}
unsigned chase(int tier){
    unsigned x=base[tier];
    for(unsigned j=0;j<1024;j++) x=links[x];
    return x;
}
unsigned scan(void){
    unsigned x=0;
    for(unsigned j=0;j<(1<<20);j+=16) x+=stream[j];
    return x;
}
#define LOOP(R) do { \
    for(unsigned pass=0;pass<N/n;pass++){ \
        for(unsigned start=0;start<n;start+=tile){ \
            unsigned end=start+tile<n ? start+tile:n; \
            for(unsigned k=0;k<8;k+=R){ \
                for(unsigned i=start;i<end;i++){ \
                    int16_t v=k==0 ? bulk[i]:out[i]; \
                    for(unsigned d=0;d<R;d++) v+=u[k+d][i]*h[k+d]; \
                    out[i]=v; \
                } \
            } \
        } \
        __asm__ volatile("" ::: "memory"); \
    } \
} while(0)
int run(int tier,unsigned tile,int rank){
    unsigned n=sizes[tier];
    if(rank==8) LOOP(8);
    else if(rank==4) LOOP(4);
    else LOOP(2);
    return out[n/2]+out[n-1];
}
int errors(int tier){
    int e=0;
    for(unsigned i=0;i<sizes[tier];i++){
        int v=bulk[i];
        for(int k=0;k<8;k++) v+=u[k][i]*h[k];
        e+=v!=out[i];
    }
    return e;
}
// Equal number of line reads from the actual operand arrays with wraparound.
unsigned touch(int tier){
    unsigned mask=sizes[tier]-1, sum=0;
    for(unsigned j=0;j<32768;j++){
        unsigned i=(j*32)&mask;
        sum+=bulk[i]+u[1][i]+u[7][i];
    }
    return sum;
}
