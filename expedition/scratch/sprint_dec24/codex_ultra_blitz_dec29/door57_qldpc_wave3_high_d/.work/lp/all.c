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
    if(k<=threshold[w][target][n]||seen[w][target][n]>=5)return 0;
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
static void small(int d,int omit){
    for(int p=d;p<=26;p++){
        if(threshold[5][d][6*p]>=2)continue;
        for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++){
            if(2+u+v<d)continue;
            for(int a=0;a<p;a++)for(int b=0;b<p;b++){
                proto A={3,3,9,{0,1,1,0,2,2,0,1,2},{0,0,0,1,1,1,2,2,2},{0,0,u,0,0,v,0,a,b}};
                if(omit){
                    A.e=8;
                    A.t[6]=A.t[8];
                    A.rr[6]=A.rr[8];
                }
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
static void signed_edge(int i,int j,int t,int reflected){
    if(!reflected){
        put(&x,i,j,t);
        put(&z,j,3+i,-t);
    }else for(int r=0;r<l;r++){
        int u=i*l+r,v=j*l+(t+l-r)%l;
        x.rows[u]=add(x.rows[u],unit[v]);
        z.rows[v]=add(z.rows[v],unit[3*l+i*l+(r+l-1)%l]);
    }
}
static void twist(int d){
    for(int p=d;p<=26;p++){
        if(threshold[5][d][6*p]>=2)continue;
        for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++){
            if(2+u+v<d)continue;
            for(int mask=1;mask<4;mask++)for(int a=0;a<((mask&1)?2:p);a++)for(int b=0;b<((mask==2)?2:p);b++){
                fresh(3,3,6,p);
                for(int i=0;i<3;i++){
                    put(&x,i,3+i,0);put(&x,i,3+i,-1);
                    put(&z,i,i,0);put(&z,i,i,1);
                    signed_edge(0,i,0,0);
                }
                signed_edge(1,0,0,0);signed_edge(1,0,u,0);
                signed_edge(2,1,0,0);signed_edge(2,1,v,0);
                signed_edge(1,2,a,mask&1);signed_edge(2,2,b,mask&2);
                l=1; // no assumed translation symmetry
                if(consider(d)){
                    printf("},\"construction\":\"Signed lift, p=%d u=%d v=%d a=%d b=%d mask=%d.\"}\n",p,u,v,a,b,mask);
                    fflush(stdout);
                }
            }
        }
    }
}
// Nonuniform cyclical fibres. Source length s, target length t.
// The path ending at offset f(i) covers f(i-1)+1 .. f(i) on the larger cycle.
static void irregular(int d,int rounds){
    for(int p=10;p<=26;p++)for(int s=(2*p+2)/3;s<p;s++){
        if(4*p+2*s>160||threshold[5][d][4*p+2*s]>=2)continue;
        for(int zzz=0;zzz<rounds;zzz++){
            int u=1+roll(p/2),v=1+roll(p/2);
            if(2+u+v<d)continue;
            fresh(2*p+s,2*p+s,4*p+2*s,1);
            int m=2*p+s;
            for(int i=0;i<m;i++){
                int r=i<s?s:p, base=i<s?0:s+(i-s)/p*p;
                int t=i<2*p?p:s, off=i<2*p?i/p*p:2*p;
                x.rows[i]=add(unit[m+i],unit[m+base+(i-base+r-1)%r]);
                z.rows[i]=add(unit[i],unit[off+(i-off+1)%t]);
            }
            int g[2][40]={0},a[2],b[2];
            for(int h=0;h<2;h++){
                int idx[40];
                for(int i=0;i<s;i++){
                    int j=roll(i+1);
                    idx[i]=i;
                    int temp=idx[i];idx[i]=idx[j];idx[j]=temp;
                }
                for(int j=0;j<2*(p-s);j++)g[h][idx[j]]=1+j%2;
            }
            for(int k=0;k<2;k++){
                int off=k*p,delta=k?v:u;
                for(int j=0;j<p;j++)for(int y=0;y<2;y++){
                    int c=off+(j+delta*y)%p;
                    x.rows[s+off+j]=add(x.rows[s+off+j],unit[c]);
                    z.rows[c]=add(z.rows[c],unit[m+s+off+j]);
                }
                int j=a[k]=roll(p);
                for(int i=0;i<s;i++){
                    int len=1+(g[0][i]==1+k);
                    for(int b=0;b<len;b++)x.rows[i]=add(x.rows[i],unit[off+(j+b)%p]);
                    j=(j+len)%p;
                    z.rows[off+(j+p-1)%p]=add(z.rows[off+(j+p-1)%p],unit[m+i]);
                }
                j=b[k]=roll(p);
                for(int i=0;i<s;i++){
                    int len=1+(g[1][i]==1+k);
                    for(int b=0;b<len;b++)z.rows[2*p+i]=add(z.rows[2*p+i],unit[m+s+off+(j+b)%p]);
                    x.rows[s+off+j]=add(x.rows[s+off+j],unit[2*p+i]);
                    j=(j+len)%p;
                }
            }
            if(consider(d)){
                printf("},\"construction\":\"Irregular cyclic lift, p=%d s=%d u=%d v=%d a=%d,%d b=%d,%d.\"}\n",p,s,u,v,a[0],a[1],b[0],b[1]);
                fflush(stdout);
            }
        }
    }
}
static void four(int d){
    for(int p=d;p<=20;p++){
        if(threshold[5][d][8*p]>=2)continue;
        for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++)for(int t=1;t<=p/2;t++){
            if(2+u+t<d)continue;
            for(int a=0;a<p;a++)for(int b=0;b<p;b++){
                proto A={4,4,12,{0,0,0,1,1,1,2,2,2,3,3,3},{2,3,3,1,2,3,0,1,1,0,0,2},
                        {0,a,(a+u)%p,0,0,0,0,b,(b+v)%p,0,t,0}};
                proto B={1,1,2,{0,0},{0,0},{0,1}};
                fresh(4,4,8,p);
                run(A,B,d);
            }
        }
    }
}
// One selected bit in each occupied fibre of a nonzero projected kernel word.
// The opposing half solves a cyclic first-difference equation.
static int light(proto A,int p,int d,int tr){
    int n=A.r;
    unsigned tab[5][32][5]={0};
    for(int i=0;i<A.e;i++){
        int src=tr?A.rr[i]:A.cc[i],dst=tr?A.cc[i]:A.rr[i];
        int t=tr?A.t[i]:p-A.t[i];
        unsigned u=1u<<(t%p);
        for(int j=0;j<p;j++){
            tab[src][j][dst]^=u;
            u<<=1;if(u>>p)u^=(1u<<p)|1;
        }
    }
    for(int mask=1;mask<1<<n;mask++){
        int list[5]={0},m=0;
        unsigned parity=0;
        for(int j=0;j<n;j++)if(mask>>j&1){
            list[m++]=j;
            for(int t=0;t<n;t++)parity^=__builtin_parity(tab[j][0][t])<<t;
        }
        if(parity)continue;
        int end=1;
        for(int i=1;i<m;i++)end*=p;
        for(int q=0;q<end;q++){
            int idx[5]={0},q1=q;
            for(int i=1;i<m;i++){idx[i]=q1%p;q1/=p;}
            int cost=m;
            for(int t=0;t<n&&cost<d;t++){
                unsigned b=0;
                for(int i=0;i<m;i++)b^=tab[list[i]][idx[i]][t];
                b^=b>>1;b^=b>>2;b^=b>>4;b^=b>>8;b^=b>>16;
                int h=__builtin_popcount(b);
                cost+=h<=p/2?h:p-h;
            }
            if(cost<d)return 1;
        }
    }
    return 0;
}
static void dense(int d,int rounds){
    int types[][9]={
        {0,1,3,1,2,1,3,1,0},{0,1,3,1,3,0,3,0,1},
        {0,1,3,2,1,1,2,2,0},{0,2,2,2,0,2,2,2,0},
        {0,2,2,2,1,1,2,1,1},{1,1,2,1,2,1,2,1,1}
    };
    int kval[6]={2,2,4,6,4,2};
    for(int p=d;p<=26;p++)for(int ty=0;ty<6;ty++){
        if(threshold[6][d][6*p]>=kval[ty])continue;
        for(int h=0;h<rounds;h++){
            proto A={.r=3,.c=3,.e=0},B={1,1,2,{0,0},{0,0},{0,1}};
            for(int i=0;i<9;i++){
                unsigned used=0;
                for(int j=0;j<types[ty][i];j++){
                    int a;
                    do a=roll(p);while(used>>a&1);
                    used|=1u<<a;
                    A.rr[A.e]=i/3;A.cc[A.e]=i%3;A.t[A.e++]=a;
                }
            }
            if(light(A,p,d,0)||light(A,p,d,1))continue;
            fresh(3,3,6,p);run(A,B,d);
        }
    }
}
static int deg(u64 x){return x?63-__builtin_clzll(x):-1;}
static u64 gcd2(u64 a,u64 b){
    while(b){
        if(deg(a)<deg(b)){u64 tmp=a;a=b;b=tmp;if(!b)break;}
        a^=b<<(deg(a)-deg(b));
    }
    return a;
}
static int residue_weight(u64 a,u64 b){
    int weight=0;
    while(a){
        a^=b<<(deg(a)-deg(b));
        weight++;
    }
    return weight;
}
// 2 x 2 matrix times a scalar trinomial. A contains a unit, so its Smith
// reduction over F2[x] is diag(1,det A). Nullity is twice the degree of
// gcd(x^p+1,B,det A). The B-kernel generator supplies a vertical upper bound.
static void balanced(int d){
    for(int p=d;p<=40;p++){
        int barrier=threshold[6][d][4*p];
        u64 P=(1ULL<<p)|1;
        for(int a=1;3*a<=p;a++)for(int b=2*a;b-a<=p-b;b++){
            u64 Bpoly=1^(1ULL<<a)^(1ULL<<b);
            u64 factor=gcd2(P,Bpoly);
            if(2*deg(factor)<=barrier||residue_weight(P,factor)<d)continue;
            for(int u=1;u<=p/2;u++)for(int v=u;v<=p/2;v++)for(int t=0;t<p;t++){
                u64 det=1^(1ULL<<u)^(1ULL<<v)^(1ULL<<(u+v))^(1ULL<<t);
                int expected=2*deg(gcd2(factor,det));
                if(expected<=barrier)continue;
                proto A={2,2,6,{0,0,0,1,1,1},{0,0,1,0,1,1},{0,u,0,t,0,v}};
                proto B={1,1,3,{0,0,0},{0,0,0},{0,p-a,p-b}};
                fresh(2,2,4,p);
                run(A,B,d);
                if(k!=expected){fprintf(stderr,"Mismatch p=%d a=%d b=%d u=%d v=%d t=%d k=%d expected=%d\n",p,a,b,u,v,t,k,expected);exit(4);}
            }
        }
    }
}
static void square(int d){
    for(int p=d;p<=40;p++){
        int barrier=threshold[6][d][4*p];
        if(barrier>=4)continue;
        proto B={1,1,2,{0,0},{0,0},{0,1}};
        if(barrier<2){
            for(int a=1;3*a<=p;a++)for(int b=2*a;b-a<=p-b;b++)
            for(int u=1;3*u<=p;u++)for(int v=2*u;v-u<=p-v;v++)
            for(int sign=0;sign<2;sign++)for(int t=0;t<p;t++){
                proto A={2,2,8,{0,0,0,0,1,1,1,1},{0,0,0,1,0,1,1,1},{0,a,b,0,t,0,sign?p-u:u,sign?p-v:v}};
                if(light(A,p,d,0)||light(A,p,d,1))continue;
                fresh(2,2,4,p);run(A,B,d);
            }
        }
        for(int a=1;a<=p/2;a++)for(int b=a;b<=p/2;b++)
        for(int u=b;u<=p/2;u++)for(int v=a;v<=p/2;v++)
        for(int t=0;t<p;t++){
            proto A={2,2,8,{0,0,0,0,1,1,1,1},{0,0,1,1,0,0,1,1},{0,a,0,b,0,u,t,(t+v)%p}};
            if(light(A,p,d,0)||light(A,p,d,1))continue;
            fresh(2,2,4,p);run(A,B,d);
        }
    }
}
static void heavier(int d){
    for(int p=d;p<=40;p++){
        int barrier=threshold[7][d][4*p];
        u64 P=(1ULL<<p)|1;
        for(int j=1;3*j<=p;j++)for(int h=2*j;h-j<=p-h;h++){
            u64 Bpoly=1^(1ULL<<j)^(1ULL<<h);
            u64 factor=gcd2(P,Bpoly);
            if(2*deg(factor)<=barrier||residue_weight(P,factor)<d)continue;
            proto B={1,1,3,{0,0,0},{0,0,0},{0,p-j,p-h}};
            for(int a=1;3*a<=p;a++)for(int b=2*a;b-a<=p-b;b++)
            for(int u=1;3*u<=p;u++)for(int v=2*u;v-u<=p-v;v++)
            for(int sign=0;sign<4;sign++)for(int t=0;t<p;t++){
                int aa=(sign&1)?p-a:a,bb=(sign&1)?p-b:b;
                int uu=(sign&2)?p-u:u,vv=(sign&2)?p-v:v;
                u64 f=1^(1ULL<<aa)^(1ULL<<bb);
                u64 det=f^(f<<uu)^(f<<vv)^(1ULL<<t);
                int expected=2*deg(gcd2(factor,det));
                if(expected<=barrier)continue;
                proto A={2,2,8,{0,0,0,0,1,1,1,1},{0,0,0,1,0,1,1,1},{0,aa,bb,0,t,0,uu,vv}};
                fresh(2,2,4,p);run(A,B,d);
                if(k!=expected)exit(4);
            }
            for(int a=1;a<=p/2;a++)for(int b=a;b<=p/2;b++)
            for(int u=b;u<=p/2;u++)for(int v=a;v<=p/2;v++)
            for(int t=0;t<p;t++){
                proto A={2,2,8,{0,0,0,0,1,1,1,1},{0,0,1,1,0,0,1,1},{0,a,0,b,0,u,t,(t+v)%p}};
                fresh(2,2,4,p);run(A,B,d);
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
    if(mode==0||mode==6) small(d,mode==6);
    else if(mode==4)monomial(d);
    else if(mode==5)triple(d);
    else if(mode==7)twist(d);
    else if(mode==8)irregular(d,rounds);
    else if(mode==9)four(d);
    else if(mode==10)dense(d,rounds);
    else if(mode==11)balanced(d);
    else if(mode==12)square(d);
    else if(mode==13)heavier(d);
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
