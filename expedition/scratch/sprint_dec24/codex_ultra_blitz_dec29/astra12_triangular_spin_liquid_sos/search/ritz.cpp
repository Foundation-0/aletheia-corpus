// Shared orbit row assembly and its adjoint for the final smooth search.
#include <cstdint>
#include <vector>
#include <array>
#include <cmath>
#include <algorithm>
using namespace std;
using sign8=array<int8_t,8>;
struct entry{int i,j,n;sign8 s;};
static vector<uint16_t> to;
static int N,M,dim[8];
static vector<int> offsets;
static vector<entry> E;
static vector<int> idx;
extern "C" void setup(int n,int m,int *reps,int *lens,int* index,sign8 *signs,int* ids,int* w){
    N=n;M=m;to.resize(size_t(n)*m);
    idx.assign(index,index+8*n);
    for(int i=0;i<n*8;i++)dim[i%8]=max(dim[i%8],idx[i]+1);
    for(int i=0;i<n;i++){
        offsets.push_back(E.size());
        for(int s=0;s<65536;s++)if(ids[s]==i) E.push_back({s,i,lens[i],signs[s]});
    }
    offsets.push_back(E.size());
    vector<int> code(65536);
    for(int a=0;a<(int)E.size();a++)code[E[a].i]=a;
    #pragma omp parallel for
    for(int i=0;i<n;i++){
        int s=reps[i];
        for(int k=0;k<m;k++){
            int u=s;
            for(int j=0;j<8;j+=2){
                int a=w[k*8+j],b=w[k*8+j+1];
                u^=(((s>>a^s>>b)&1)*((1<<a)|(1<<b)));
            }
            to[i*m+k]=code[u];
        }
    }
}
using D8=array<double,8>;
extern "C" void op(double *x,double **mat,int adj) {
    #pragma omp parallel
    {
        vector<double> t(E.size()),g(M);
        #pragma omp for schedule(dynamic,12)
        for(int i=0;i<N;i++){
            double *r[8]={};
            D8 zero={};
            for(int j=0;j<8;j++){
                int q=idx[i*8+j];
                if(q>=0)r[j]=mat[j]+q*dim[j];
            }
            auto u=to.data()+i*M;
            if(!adj){
                fill(t.begin(),t.end(),0.);
                for(int k=0;k<M;k++)t[u[k]]+=x[k];
            }
            for(int h=0;h<N;h++){
                double f=sqrt(double(E[offsets[i]].n)/E[offsets[h]].n);
                D8 v=zero;
                if(adj)for(int j=0;j<8;j++){
                    int k=idx[h*8+j];
                    if(r[j]&&k>=0)v[j]=r[j][k]*f;
                }
                for(int a=offsets[h];a<offsets[h+1];a++){
                    auto sg=E[a].s;
                    if(adj){
                        double z=0;
                        for(int j=0;j<8;j++)z+=sg[j]*v[j];
                        t[a]=z;
                    }else{
                        for(int j=0;j<8;j++)v[j]+=sg[j]*t[a];
                    }
                }
                if(!adj)for(int j=0;j<8;j++){
                    int k=idx[h*8+j];
                    if(r[j]&&k>=0)r[j][k]=v[j]*f;
                }
            }
            if(adj)for(int k=0;k<M;k++)g[k]+=t[u[k]];
        }
        if(adj){
            #pragma omp critical
            for(int k=0;k<M;k++)x[k]+=g[k];
        }
    }
}
