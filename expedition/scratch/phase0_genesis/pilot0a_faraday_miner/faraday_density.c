// Exhaustive binary five-input tables. Rank-prune by primitive necklaces.
// Column j counts translates of the binary monomial with mask 2*j+1.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifndef PRIME
#define PRIME 251
#endif
typedef struct { unsigned len, input, windows[8]; } Necklace;
typedef struct { unsigned rows[8][8], mask, rank; } Span;
static Necklace constraints[33][80];
static int counts[33], features[9][256][8];
static const unsigned order[32]={0,31,21,10,9,4,2,1,16,8,18,5,17,20,27,13,6,3,24,12,22,11,26,19,25,23,29,14,15,7,28,30};
static unsigned inverses[PRIME], stage[32];
static uint64_t visited[33],pruned[33],survived[9],tested;

static void setup(void){
    inverses[1]=1;
    for(unsigned i=2;i<PRIME;i++)
        inverses[i]=PRIME-(PRIME/i)*inverses[PRIME%i]%PRIME;
    for(int i=0;i<32;i++) stage[order[i]]=i+1;
    for(unsigned n=1;n<=8;n++) for(unsigned x=0;x<(1u<<n);x++){
        unsigned tiled=x;
        while(tiled && tiled<4096) tiled=(tiled<<n)|x;
        unsigned last=0,primitive=1;
        Necklace c={.len=n,.input=x};
        for(unsigned i=0;i<n;i++){
            unsigned u=tiled>>i;
            if(i && (u&((1u<<n)-1))<=x) primitive=0;
            c.windows[i]=u&31;
            if(stage[u&31]>last) last=stage[u&31];
            for(int j=0;j<8;j++) features[n][x][j]+=((u&(2*j+1))==(unsigned)(2*j+1));
        }
        if(primitive) constraints[last][counts[last]++]=c;
    }
}
// Span is row-echelon with unit pivots, indexed by pivot column.
static int extend(Span *s,const int *x,const int *y){
    unsigned v[8];
    for(int i=0;i<8;i++) v[i]=PRIME+x[i]-y[i];
    for(int i=0;i<8;i++){
        unsigned a=v[i]%PRIME;
        if(!a) continue;
        if(!(s->mask>>i&1)){
            if(s->rank==7) return 0;
            s->rank++; s->mask|=1u<<i;
            for(int j=i+1;j<8;j++) s->rows[i][j]=(v[j]%PRIME)*inverses[a]%PRIME;
            return 1;
        }
        for(int j=i+1;j<8;j++) v[j]+=(PRIME-a)*s->rows[i][j];
    }
    return 1;
}
static void search(unsigned level,uint32_t rule,const Span *prev){
    if(level==32){
        survived[prev->rank]++;
        printf("%08x %u",rule,prev->rank);
        if(prev->rank==7){
            unsigned v[8]={0};
            for(int i=7;i>=0;i--){
                if(!(prev->mask>>i&1)){v[i]=1;continue;}
                unsigned z=0;
                for(int j=i+1;j<8;j++) z+=v[j]*prev->rows[i][j];
                v[i]=(PRIME-z%PRIME)%PRIME;
            }
            for(int i=0;i<8;i++) printf(" %u",v[i]);
        }
        putchar('\n');
        return;
    }
    unsigned d=level+1;
    visited[d]+=2;
    for(unsigned b=0;b<2;b++){
        uint32_t f=rule|(b<<order[level]);
        if(!counts[d]){search(d,f,prev);continue;}
        Span s=*prev;
        int k;
        for(k=0;k<counts[d];k++){
            const Necklace *c=&constraints[d][k];
            unsigned output=0;
            for(unsigned i=0;i<c->len;i++) output|=((f>>c->windows[i])&1)<<i;
            tested++;
            if(!extend(&s,features[c->len][c->input],features[c->len][output])) break;
        }
        if(k==counts[d]) search(d,f,&s);
        else pruned[d]++;
    }
}
int main(void){
    clock_t start=clock();
    setup();
    Span empty={0};
    search(0,0,&empty);
    uint64_t total=0;
    for(int i=1;i<=32;i++){
        fprintf(stderr,"depth=%d necklaces=%d nodes=%llu pruned=%llu\n",i,counts[i],(unsigned long long)visited[i],(unsigned long long)pruned[i]);
        total+=pruned[i]<<(32-i);
    }
    for(int i=0;i<8;i++){
        fprintf(stderr,"rank%d=%llu\n",i,(unsigned long long)survived[i]);
        total+=survived[i];
    }
    fprintf(stderr,"prime=%d rules=%llu comparisons=%llu cpu=%.6f\n",PRIME,(unsigned long long)total,(unsigned long long)tested,(double)(clock()-start)/CLOCKS_PER_SEC);
    return total!=(1ull<<32);
}
