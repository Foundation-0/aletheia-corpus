// Direct finite-field audit. Each line: d k sizes[k] clique1 clique2 partA partB
// count (offsetA offsetB)[count], zero based. Positive clique requests all deletions.
#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <omp.h>
typedef uint32_t F;
typedef uint64_t U;
enum { P1=1000000007, P2=1000000009, MAXN=64, MAXK=5, MAXD=16, MAXCUT=16 };
typedef struct {int d,k,n[MAXK],r[2],a,b,h,cut[MAXCUT][2];} Job;
typedef struct {int u,v;} Edge;
typedef struct {int E,rank,s,rho,coloops,block,active,kappa,tests,bad;} Result;
static U draw(U *s){
    U a=(*s+=UINT64_C(0x9e3779b97f4a7c15));
    a=(a^(a>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    a=(a^(a>>27))*UINT64_C(0x94d049bb133111eb);
    return a^(a>>31);
}
static F sample(U *s,F p){
    U x, limit=UINT64_MAX-UINT64_MAX%p;
    do x=draw(s); while(x>=limit);
    return x%p;
}
static inline F red(U a,F p){return p==P1 ? a%P1 : a%P2;}
static inline F neg(F a,F p){return a?p-a:0;}
static inline F add(F a,F b,F p){return a+b>=p?a+b-p:a+b;}
static F inv(F a,F p){
    F t=1;
    for(F k=p-2;k;k>>=1){
        if(k&1)t=red((U)t*a,p);
        a=red((U)a*a,p);
    }
    return t;
}
// Eliminate the entire matrix, optionally suppressing column 'drop' of R^t.
// At most 16 products between reductions: 16(p-1)^2+p < 2^64.
static int echelon(const F *src,int rows,int cols,F p,int drop,int *pivot,F *out,U *work){
    U *a[MAXN*MAXD];
    int count[MAXN*MAXD]={0},r=0;
    assert(rows<=MAXN*MAXD);
    for(int i=0;i<rows;i++){
        a[i]=work+(size_t)i*cols;
        for(int j=0;j<cols;j++)a[i][j]=src[i*cols+j];
        if(drop>=0)a[i][drop]=0;
    }
    for(int j=0;j<cols && r<rows;j++){
        int i=r;
        while(i<rows && !red(a[i][j],p))i++;
        if(i==rows)continue;
        U *v=a[i]; a[i]=a[r]; a[r]=v; count[i]=count[r];
        F z=inv(red(v[j],p),p);
        for(int h=j;h<cols;h++)v[h]=red((U)red(v[h],p)*z,p);
        if(out){
            pivot[r]=j;
            for(int h=j;h<cols;h++)out[r*cols+h]=v[h];
        }
        for(i=r+1;i<rows;i++){
            U *w=a[i];
            F t=neg(red(w[j],p),p);
            if(t){
                for(int h=j+1;h<cols;h++)w[h]+=t*v[h];
                if(++count[i]==16){
                    for(int h=j+1;h<cols;h++)w[h]=red(w[h],p);
                    count[i]=0;
                }
            }
        }
        r++;
    }
    return r;
}
// Local vertex connectivity of every nonadjacent pair via vertex splitting.
static int connectivity(int N,int E,const Edge *edges){
    enum {L=2*MAXN};
    int base[L][L]={{0}},cap[L][L],ans=N-1;
    for(int i=0;i<N;i++)base[2*i][2*i+1]=1;
    for(int i=0;i<E;i++){
        int u=edges[i].u,v=edges[i].v;
        base[2*u+1][2*v]=base[2*v+1][2*u]=N;
    }
    for(int s=1;s<2*N;s+=2)for(int t=s+1;t<2*N;t+=2)if(!base[s][t]){
        memcpy(cap,base,sizeof cap);
        int flow=0;
        while(flow<ans){
            int prev[L],q[L],num=1;
            memset(prev,-1,sizeof prev);
            q[0]=prev[s]=s;
            for(int i=0;i<num && prev[t]<0;i++){
                int u=q[i];
                for(int v=0;v<2*N;v++)if(cap[u][v] && prev[v]<0){
                    prev[v]=u;q[num++]=v;
                }
            }
            if(prev[t]<0)break;
            for(int v=t;v!=s;v=prev[v]){cap[prev[v]][v]--;cap[v][prev[v]]++;}
            flow++;
        }
        ans=flow;
    }
    return ans;
}
static Result solve(const Job *g,F p,U seed){
    Result z={.kappa=-1};
    int start[MAXK],part[MAXN],N=0,d=g->d;
    Edge edges[MAXN*MAXN/2];
    for(int i=0;i<g->k;i++){
        start[i]=N;
        assert(g->n[i]>0 && N+g->n[i]<=MAXN);
        for(int j=0;j<g->n[i];j++)part[N++]=i;
    }
    for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){
        int i=part[u],j=part[v];
        if(i==j && (i>=2 || v-start[i]>=g->r[i]))continue;
        int keep=1;
        if(i==g->a && j==g->b)for(int h=0;h<g->h;h++)
            if(u==start[i]+g->cut[h][0] && v==start[j]+g->cut[h][1])keep=0;
        if(keep)edges[z.E++]=(Edge){u,v};
    }
    int E=z.E,D=N*d;
    F point[MAXN][MAXD],aff[MAXN*(MAXD+1)];
    for(int u=0;u<N;u++){
        for(int i=0;i<d;i++)aff[u*(d+1)+i]=point[u][i]=sample(&seed,p);
        aff[u*(d+1)+d]=1;
    }
    U *work=malloc(sizeof(U)*((size_t)D*E+N*N+N*(d+1)));
    assert(work);
    assert(echelon(aff,N,d+1,p,-1,NULL,NULL,work)==(N<d+1?N:d+1));
    if(E==0){free(work);return z;}
    F *R=calloc((size_t)D*E,sizeof(F)),*upper=calloc((size_t)D*E,sizeof(F));
    assert(R && upper);
    for(int h=0;h<E;h++){
        int u=edges[h].u,v=edges[h].v;
        for(int j=0;j<d;j++){
            F diff=add(point[u][j],neg(point[v][j],p),p);
            R[(u*d+j)*E+h]=diff;
            R[(v*d+j)*E+h]=neg(diff,p);
        }
    }
    int pivot[MAXN*MAXD],fixed[MAXN*MAXN/2]={0};
    z.rank=echelon(R,D,E,p,-1,pivot,upper,work);
    z.s=E-z.rank;
    for(int i=0;i<z.rank;i++)fixed[pivot[i]]=1;
    F *basis=calloc((size_t)(1+z.s)*E,sizeof(F));
    assert(basis);
    int idx=0;
    for(int j=0;j<E;j++)if(!fixed[j]){
        F *x=basis+(idx++)*E;
        x[j]=1;
        for(int i=z.rank-1;i>=0;i--){
            int h=pivot[i];
            if(h>j)continue;
            U sum=0;
            for(int t=h+1;t<=j;t++){
                sum+=(U)x[t]*upper[i*E+t];
                if((t&15)==0)sum=red(sum,p);
            }
            x[h]=neg(red(sum,p),p);
        }
    }
    assert(idx==z.s);
    for(int h=0;h<E;h++){
        int i=0;
        while(i<z.s && !basis[i*E+h])i++;
        if(i==z.s){
            z.coloops++;
            int i1=part[edges[h].u],i2=part[edges[h].v];
            z.active+=(i1>0 && i1!=i2 && g->n[i1]>=3 && g->n[i2]>=3);
            z.block+=(part[edges[h].u]==g->a && part[edges[h].v]==g->b);
        }
    }
    // Three independent combinations with full equilibrium checks.
    for(int rep=0;rep<3 && z.s;rep++){
        F omega[MAXN*MAXN]={0},coeff[MAXN*MAXN/2];
        for(int j=0;j<z.s;j++)coeff[j]=sample(&seed,p);
        for(int h=0;h<E;h++){
            int u=edges[h].u,v=edges[h].v;
            U a=0;
            for(int j=0;j<z.s;j++){
                a+=(U)coeff[j]*basis[j*E+h];
                if((j&15)==15)a=red(a,p);
            }
            F w=red(a,p);
            omega[u*N+v]=omega[v*N+u]=neg(w,p);
            omega[u*N+u]=add(omega[u*N+u],w,p);
            omega[v*N+v]=add(omega[v*N+v],w,p);
        }
        for(int i=0;i<N;i++)for(int j=0;j<=d;j++){
            F val=0;
            for(int l=0;l<N;l++)val=add(val,red((U)omega[i*N+l]*aff[l*(d+1)+j],p),p);
            assert(val==0);
        }
        int rho=echelon(omega,N,N,p,-1,NULL,NULL,work);
        if(z.rho<rho)z.rho=rho;
    }
    if(g->r[0]){
        z.kappa=connectivity(N,E,edges);
        for(int h=0;h<E;h++){
            int t=echelon(R,D,E,p,h,NULL,NULL,work);
            z.bad+=(t!=D-d*(d+1)/2);
            z.tests++;
        }
    }
    free(basis);free(upper);free(R);free(work);
    return z;
}
int main(void){
    int size=0,cap=1024; Job *jobs=malloc(cap*sizeof(Job));
    for(;;){
        Job g={0};
        if(scanf("%d %d",&g.d,&g.k)!=2)break;
        assert(g.d>=1 && g.d<=MAXD && g.k>=2 && g.k<=MAXK);
        for(int j=0;j<g.k;j++)assert(scanf("%d",&g.n[j])==1);
        assert(scanf("%d%d%d%d%d",g.r,g.r+1,&g.a,&g.b,&g.h)==5);
        assert(g.h>=0 && g.h<=MAXCUT && g.a>=0 && g.a<g.b && g.b<g.k);
        for(int j=0;j<g.h;j++)assert(scanf("%d%d",g.cut[j],g.cut[j]+1)==2);
        if(size==cap)jobs=realloc(jobs,(cap*=2)*sizeof(Job));
        jobs[size++]=g;
    }
    Result *res=calloc((size_t)size*2,sizeof(Result));
    #pragma omp parallel for schedule(dynamic,1)
    for(int j=0;j<2*size;j++){
        U seed=UINT64_C(0xa322b79c149d00a7)^((U)j*UINT64_C(0xd6e8feb86659fd93));
        res[j]=solve(jobs+j/2,j%2?P2:P1,seed);
    }
    for(int j=0;j<2*size;j++){
        Result z=res[j];
        printf("%d %d %d %d %d %d %d %d %d %d\n",z.E,z.rank,z.s,z.rho,z.coloops,z.block,z.active,z.kappa,z.tests,z.bad);
    }
    free(res);free(jobs);
}
