// Single-threaded C11 exact screen for cyclic lifted products.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define N 160
#define V 40
typedef uint64_t u64;
typedef struct { u64 a,b,c; } bits;
static inline bits add(bits x,bits y){return (bits){x.a^y.a,x.b^y.b,x.c^y.c};}
static inline int wt(bits x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b)+__builtin_popcountll(x.c);}
static inline int nz(bits x){return !!(x.a|x.b|x.c);}
static inline int low(bits x){return x.a?__builtin_ctzll(x.a):x.b?64+__builtin_ctzll(x.b):128+__builtin_ctzll(x.c);}
static bits unit[N];
static u64 state;
static unsigned roll(unsigned m){
    state ^= state<<13;
    state ^= state>>7;
    state ^= state<<17;
    return (state>>16)%m;
}
typedef struct {
    bits rows[N],span[N],syn[N];
    int degree,rank,nr;
} matrix;
static matrix x,z;
static int n,l,k,w,threshold[9][17][N+1],seen[9][17][N+1];
static int reduce(matrix *A,bits r){
    while(nz(r)){
        int i=low(r);
        if(!nz(A->span[i])) return 0;
        r=add(r,A->span[i]);
    }
    return 1;
}
static void init(matrix *A){
    A->rank=A->degree=0;
    memset(A->span,0,n*sizeof(bits));
    memset(A->syn,0,n*sizeof(bits));
    for(int j=0;j<A->nr;j++){
        bits r=A->rows[j];
        int size=wt(r); if(w<size) w=size;
        while(nz(r)){
            int i=low(r);
            A->syn[i]=add(A->syn[i],unit[j]);
            r=add(r,unit[i]);
        }
        r=A->rows[j];
        while(nz(r)){
            int i=low(r);
            if(!nz(A->span[i])) {A->span[i]=r; A->rank++; break;}
            r=add(r,A->span[i]);
        }
    }
    for(int i=0;i<n;i++) if(wt(A->syn[i])>A->degree) A->degree=wt(A->syn[i]);
}
static matrix *check,*stab;
static bits witness;
static int dfs(bits error,bits syn,bits forbid,int rem){
    if(!nz(syn)){
        if(reduce(stab,error)) return 0;
        witness=error; return 1;
    }
    if(!rem||wt(syn)>check->degree*rem) return 0;
    bits row=check->rows[low(syn)];
    row.a&=~forbid.a; row.b&=~forbid.b; row.c&=~forbid.c;
    while(nz(row)){
        int i=low(row);
        row=add(row,unit[i]);
        forbid=add(forbid,unit[i]);
        if(dfs(add(error,unit[i]),add(syn,check->syn[i]),forbid,rem-1)) return 1;
    }
    return 0;
}
// Translate the smallest occupied fibre so one occupied site has offset 0.
// The support of a minimum logical contains no proper nonempty zero-syndrome set.
static int below(matrix *H,matrix *S,int cap){
    check=H;stab=S;
    bits forbid={0};
    for(int i=0;i<n;i++){
        forbid=add(forbid,unit[i]);
        if(i%l==0 && dfs(unit[i],H->syn[i],forbid,cap-1)) return 1;
    }
    return 0;
}
static void dump(matrix *A){
    putchar('[');
    for(int j=0;j<A->nr;j++){
        if(j)putchar(',');
        putchar('[');
        bits r=A->rows[j]; int first=1;
        while(nz(r)){
            int i=low(r);
            printf("%s%d",first?"":",",i);first=0;
            r=add(r,unit[i]);
        }
        putchar(']');
    }
    putchar(']');
}
static long tested,screened,passed;
static int consider(int target){
    ++tested;
    w=0;
    init(&x);init(&z);k=n-x.rank-z.rank;
    if(k<=0||w>8||w<5)return 0;
    if(k==0)return 0;
    ++screened;
    for(int i=0;i<x.nr;i++){
        bits sy={0},r=x.rows[i];
        while(nz(r)){int j=low(r); r=add(r,unit[j]); sy=add(sy,z.syn[j]);}
        if(nz(sy)){fprintf(stderr,"commutation failure\n"); exit(2);}
    }
    for(int cap=target>9?8:target-1;cap<target;cap+=target-1-cap?target-1-cap:1){
        if(below(&z,&x,cap)||below(&x,&z,cap))return 0;
    }
    seen[w][target][n]++;
    passed++;
    printf("{\"n\":%d,\"k\":%d,\"d_min\":%d,\"w\":%d,\"checks\":{\"X\":",n,k,target,w);
    dump(&x);printf(",\"Z\":");dump(&z);
    return 1;
}
static void fresh(int rx,int rz,int num,int lift){
    l=lift;n=num*l;
    if(n>N||rx*l>N||rz*l>N)exit(3);
    memset(x.rows,0,sizeof(x.rows));memset(z.rows,0,sizeof(z.rows));
    x.nr=rx*l;z.nr=rz*l;
}
static void put(matrix *A,int i,int j,int t){
    for(int v=0;v<l;v++){
        int r=i*l+v;
        A->rows[r]=add(A->rows[r],unit[j*l+(v+l+t)%l]);
    }
}
typedef struct {int r,c,e,rr[V],cc[V],t[V];} proto;
static void fill(proto *A,int r,int c,int e){
    A->r=r;A->c=c;A->e=e;
    for(int i=0;i<e;i++){A->rr[i]=i%r;A->cc[i]=i%c;}
    for(int i=1;i<e;i++){
        int j=roll(i+1),v=A->cc[i];
        A->cc[i]=A->cc[j];A->cc[j]=v;
    }
    for(int i=0;i<e;i++){
        int ok=0;
        for(int rep=0;rep<64&&!ok;rep++){
            A->t[i]=roll(l);ok=1;
            for(int j=0;j<i;j++) if(A->rr[i]==A->rr[j]&&A->cc[i]==A->cc[j]&&A->t[i]==A->t[j])ok=0;
        }
        if(!ok){A->e=0;return;}
    }
}
static void run(proto A,proto B,int target){
    int r=A.r,c=A.c,s=B.r,t=B.c;
    if(!A.e||!B.e)return;
    for(int i=0;i<A.e;i++){
        int u=A.rr[i],v=A.cc[i],a=A.t[i];
        for(int j=0;j<t;j++)put(&x,u*t+j,v*t+j,a);
        for(int j=0;j<s;j++)put(&z,v*s+j,c*t+u*s+j,-a);
    }
    for(int i=0;i<B.e;i++){
        int u=B.rr[i],v=B.cc[i],a=B.t[i];
        for(int j=0;j<r;j++)put(&x,j*t+v,c*t+j*s+u,-a);
        for(int j=0;j<c;j++)put(&z,j*s+u,j*t+v,a);
    }
    if(!consider(target))return;
    printf("},\"construction\":\"Cyclic lifted product, p=%d. A %dx%d, B %dx%d. Edge triples (row,column,positive column shift). HX=[A tensor I_t | I_r tensor B^T], HZ=[I_c tensor B | A^T tensor I_s], with transposes reversing shifts. A=",l,r,c,s,t);
    for(int i=0;i<A.e;i++)printf("(%d,%d,%d)",A.rr[i],A.cc[i],A.t[i]);
    printf(", B=");
    for(int i=0;i<B.e;i++)printf("(%d,%d,%d)",B.rr[i],B.cc[i],B.t[i]);
    printf(".\"}\n");
    fflush(stdout);
}
static void lp(int r,int c,int s,int t,int p,int ea,int eb,int target){
    proto A,B;
    fresh(r*t,c*s,c*t+r*s,p);
    fill(&A,r,c,ea);fill(&B,s,t,eb);
    run(A,B,target);
}
static void small(int d){
    for(int p=d;p<=26;p++){
        if(p!=17)continue;
        for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++){
            if(2+u+v<d)continue;
            for(int a=0;a<p;a++)for(int b=0;b<p;b++){
                proto A={3,3,9,{0,1,1,0,2,2,0,1,2},{0,0,0,1,1,1,2,2,2},{0,0,u,0,0,v,0,a,b}};
                proto B={1,1,2,{0,0},{0,0},{0,1}};
                fresh(3,3,6,p);
                run(A,B,d);
            }
        }
    }
}
static int circ(int t,int p){
    if(t<0)t=-t;
    t%=p;
    return t<=p/2?t:p-t;
}
static int cycle(int a,int b,int p){
    int x=circ(a,p),y=circ(b,p),z=circ(a-b,p);
    int max=x>y?x:y; if(z>max)max=z;
    return 2+x+y+z-max;
}
static void monomial(int d){
    for(int p=d;p<=26;p++){
        if(threshold[5][d][6*p]>=4)continue;
        for(int a=0;a<p;a++)for(int b=0;b<p;b++){
            if(cycle(a,b,p)<d)continue;
            for(int c=0;c<p;c++)for(int e=0;e<p;e++){
                if(cycle(c,e,p)<d || cycle(a,c,p)<d || cycle(b,e,p)<d ||
                   cycle(a-c,b-e,p)<d || cycle(a-b,c-e,p)<d)continue;
                proto A={3,3,9,{0,1,2,0,1,2,0,1,2},{0,0,0,1,1,1,2,2,2},{0,0,0,0,a,b,0,c,e}};
                proto B={1,1,2,{0,0},{0,0},{0,1}};
                fresh(3,3,6,p);
                run(A,B,d);
            }
        }
    }
}
static void triple(int d){
    for(int p=d;p<=20;p++){
        if(threshold[5][d][8*p]>=4)continue;
        for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++)for(int t=v;t<=p/2;t++){
            if(2+u+v<d)continue;
            for(int a=0;a<p;a++)for(int b=0;b<p;b++){
                proto A={4,4,12,{0,1,2,0,0,3,1,1,3,2,2,3},{0,0,0,1,1,1,2,2,2,3,3,3},
                        {0,0,0,0,u,0,0,v,a,0,t,b}};
                proto B={1,1,2,{0,0},{0,0},{0,1}};
                fresh(4,4,8,p);
                run(A,B,d);
            }
        }
    }
}
int main(int argc,char **argv){
    if(argc!=7){fprintf(stderr,"usage: lifts thresholds.csv mode rounds seed locality d\n");return 1;}
    for(int i=0;i<N;i++){
        if(i<64)unit[i].a=1ULL<<i;else if(i<128)unit[i].b=1ULL<<(i-64);else unit[i].c=1ULL<<(i-128);
    }
    FILE *f=fopen(argv[1],"r");
    if(!f)return 1;
    int mode=atoi(argv[2]),rounds=atoi(argv[3]),loc=atoi(argv[5]),d=atoi(argv[6]);
    state=strtoull(argv[4],NULL,10);
    if(!state||d<6||d>14||loc<0||loc>2)return 1;
    char line[256];int rows=0;
    while(fgets(line,sizeof line,f)){
        int a,b,c,e,g;
        if(sscanf(line,"%d,%d,%d,%d,%*d,%*d,%*d,%d",&a,&b,&c,&e,&g)==5&&a==loc&&e<=N){
            threshold[b][c][e]=g;rows++;
        }
    }
    fclose(f);
    if(rows!=5*11*N)return 1;
    if(mode==0) small(d);
    else if(mode==4)monomial(d);
    else if(mode==5)triple(d);
    else for(int i=0;i<rounds;i++){
        if(mode==1){
            int r=2+roll(2),s=2+roll(2),c=r+1,t=s+1;
            int p=3+roll(N/(r*s+c*t)-2);
            lp(r,c,s,t,p,r*c+roll(2),s*t+roll(2),d);
        }else if(mode==2){
            int r=2+roll(2),c=r+1,p=8+roll(N/(r+c)-7);
            int eb=2+roll(3),ea=r*(3+roll(6-eb));
            lp(r,c,1,1,p,ea,eb,d);
        }else{
            int r=3+roll(5),p=d+roll((N/(2*r)>=d)?N/(2*r)-d+1:1);
            if(2*r*p<=N)lp(r,r,1,1,p,3*r,2,d);
        }
    }
    fprintf(stderr,"mode=%d rounds=%d seed=%s loc=%d d>=%d constructed=%ld screened=%ld emitted=%ld\n",mode,rounds,argv[4],loc,d,tested,screened,passed);
    return 0;
}
