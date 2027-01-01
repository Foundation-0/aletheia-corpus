// Selected large rings. Check T^m = T^(m+P) and find first such m by a lagged comparison.
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>
typedef struct { uint64_t a,b; } Word;
static int L;
static long long steps;
static Word step(Word w) {
    uint64_t d=(w.b>>1)|((w.b&1)<<(L-1));
    steps++;
    return (Word){(d&~w.a&~1ULL)|(w.a&~d&1),(w.a&~d&~1ULL)|(~(w.a^d)&1)};
}
static int entry(Word w,int limit) {
    Word old=w;
    for(int i=0;i<2*(L-1);i++) w=step(w);
    for(int i=0;i<=limit;i++) {
        if(w.a==old.a && w.b==old.b) return i;
        w=step(w); old=step(old);
    }
    return limit+1;
}
static Word change(Word w,int i,int j) {
    uint64_t bit=1ULL<<i;
    Word v={w.a&~bit,w.b&~bit};
    int x=((w.b&bit)!=0)-((w.a&bit)!=0)+1;
    int y=(x+j)%3;
    if(!y) v.a|=bit;
    if(y==2) v.b|=bit;
    return v;
}
int main(void) {
    int words=0;
    puts("L expected measured neighbor_count max_neighbor");
    for(L=16;L<=64;L++) {
        Word seed={0,0};
        for(int i=1;i<L;i++)
            if(i<=L/2) seed.b|=1ULL<<i; else seed.a|=1ULL<<i;
        int m=(L-1)*(L-1)+1,observed=entry(seed,m),max=-1;
        assert(observed==m);
        for(int i=0;i<L;i++) for(int k=1;k<=2;k++) {
            int t=entry(change(seed,i,k),m);
            if(t>max) max=t;
        }
        assert(max<m);
        words+=1+2*L;
        printf("%d %d %d %d %d\n",L,m,observed,2*L,max);
    }
    printf("PASS words=%d steps=%lld cpu_seconds=%.6f\n",words,steps,(double)clock()/CLOCKS_PER_SEC);
}
