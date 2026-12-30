// Offline real arithmetic only. Row actions on disjoint character orbits.
#include <vector>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <algorithm>
using namespace std;
struct move_t {int a,b,p,q,d,e,f,h; int act(int s) const {
  return s^((s>>a^s>>b)&1)*((1<<a)|(1<<b))^((s>>p^s>>q)&1)*((1<<p)|(1<<q))^((s>>d^s>>e)&1)*((1<<d)|(1<<e))^((s>>f^s>>h)&1)*((1<<f)|(1<<h));
}};
struct block {
    int n;vector<int> starts; vector<int> cols; vector<double> fact; vector<int> codes;
    vector<double> H;
    block(int n,int* src,int* idx,int* amp,int* norms,int m,move_t* words):n(n){
        codes.reserve(size_t(n)*m);
        vector<int> where(n,-1);
        for(int i=0;i<n;i++){
            starts.push_back(cols.size());
            for(int k=0;k<m;k++){
                int u=words[k].act(src[i]);
                int j=idx[u];
                if(j<i){codes.push_back(0); continue;}
                if(where[j]<0){
                    where[j]=cols.size();
                    cols.push_back(j);
                    fact.push_back(sqrt(double(norms[i])/norms[j]));
                }
                codes.push_back((1+where[j])*amp[u]);
            }
            fill(where.begin(),where.end(),-1);
        }
        starts.push_back(cols.size());
        H.resize(cols.size()+1);
    }
    void fillH(double *x,int m) {
        fill(H.begin(),H.end(),0.);
        for(int i=0;i<n;i++){
            int *c=&codes[i*m];
            for(int k=0;k<m;k++){
                int a=c[k];H[abs(a)]+=a<0?-x[k]:x[k];
            }
        }
        for(size_t i=0;i<cols.size();i++) H[i+1]*=fact[i];
    }
    void mv(double *x,double *y) {
        fill(y,y+n,0.);
        for(int i=0;i<n;i++){
            double z=0,a=x[i];
            int k=starts[i];
            if(k<starts[i+1]&&cols[k]==i){z=a*H[k+1];++k;}
            for(;k<starts[i+1];k++){
                int j=cols[k];
                double h=H[k+1];
                z+=h*x[j];
                if(j!=i)y[j]+=h*a;
            }
            y[i]+=z;
        }
    }
    void grad(double *v,double *g,int m){
        for(int i=0;i<n;i++)
            for(int k=starts[i];k<starts[i+1];k++)
                H[k+1]=v[i]*v[cols[k]]*fact[k]*(cols[k]==i?1:2);
        H[0]=0;
        fill(g,g+m,0.);
        for(int i=0;i<n;i++){
            int *c=&codes[i*m];
            for(int k=0;k<m;k++){
                int a=c[k];
                g[k]+=a<0?-H[-a]:H[a];
            }
        }
    }
};
vector<block> B;
extern "C" void make(int n,int *src,int*idx,int*amp,int*norms,int m,move_t* words) {
    B.emplace_back(n,src,idx,amp,norms,m,words);
}
extern "C" void build(double*x,int m) {
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<(int)B.size();j++) B[j].fillH(x,m);
}
extern "C" void matvec(int j,double*x,double*y){B[j].mv(x,y);}
extern "C" void grad(int j,double*x,double*y,int m){B[j].grad(x,y,m);}
