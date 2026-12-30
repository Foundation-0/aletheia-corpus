// CPU heuristic only. Compute the change of the hinge objective at a tiny step.
#include <algorithm>
#include <cmath>
#include <vector>
struct Edge {int a,b; double offset;};
static std::vector<Edge> edges;
extern "C" int setup(int n, int d, const double *x, double target, double step, double band){
    edges.clear();
    std::vector<long double> r(n);
    for(int i=0;i<n;i++){
        for(int k=0;k<d;k++) r[i]+=(long double)x[i*d+k]*x[i*d+k];
        r[i]=std::sqrt(r[i]);
        for(int j=0;j<i;j++){
            long double v=0;
            for(int k=0;k<d;k++) v+=(long double)x[i*d+k]*x[j*d+k];
            v-=target*r[i]*r[j];
            if(v > -band) edges.push_back({i,j,double(v/step)});
        }
    }
    return edges.size();
}
template<int D>
double inner(int n,const double *x,const double *z,double *g,double t,double step){
    double f=0;
    std::vector<double> r(n),dr(n),coef(n);
    std::fill(g,g+D*n,0.);
    for(int i=0;i<n;i++){
        double a=0;
        for(int k=i*D;k<(i+1)*D;k++) a+=z[k]*(2*x[k]+step*z[k]);
        r[i]=std::sqrt(1+step*a);
        dr[i]=a/(1+r[i]);
    }
    for(auto [i,j,v] : edges){
        int a=D*i,b=D*j;
        double y=0;
        for(int k=0;k<D;k++)
            y+=z[a+k]*(x[b+k]+step*z[b+k])+z[b+k]*x[a+k];
        double w=v+y-t*(dr[i]*r[j]+dr[j]);
        if(w<=0) continue;
        f+=w*w;
        for(int k=0;k<D;k++){
            g[a+k]+=w*(x[b+k]+step*z[b+k]);
            g[b+k]+=w*(x[a+k]+step*z[a+k]);
        }
        coef[i]+=w*r[j];
        coef[j]+=w*r[i];
    }
    for(int i=0;i<n;i++){
        const double c=t*coef[i]/r[i];
        for(int k=i*D;k<(i+1)*D;k++) g[k]-=c*(x[k]+step*z[k]);
    }
    return f*.5;
}
extern "C" double hinge(int n,int d,const double *x,const double *z,double *g,double t,double step){
    if(d==21) return inner<21>(n,x,z,g,t,step);
    if(d==22) return inner<22>(n,x,z,g,t,step);
    if(d==23) return inner<23>(n,x,z,g,t,step);
    return inner<24>(n,x,z,g,t,step);
}
