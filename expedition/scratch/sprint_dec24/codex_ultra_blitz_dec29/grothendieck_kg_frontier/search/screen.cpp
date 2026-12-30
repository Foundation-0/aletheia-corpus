// Floating point search only. The proof is independent of this program.
#include <cmath>
#include <iostream>
#include <algorithm>
#include <iomanip>
#include <vector>
#include <omp.h>
using namespace std;
static constexpr int N=256;
struct Profile {
  double t[N],z[N],w[N],D[N];
  Profile(int n){
    for(int i=0;i<N;i++){
      double u=(i+.5)*M_PI/(2*N);
      t[i]=sqrt(n)*tan(u);z[i]=t[i]*t[i];
      w[i]=sqrt(n)*M_PI/(2*N)*pow(cos(u),n+2);
      D[i]=t[i]*(1+z[i]/n)/4;
    }
  }
  double score(double P,double H,double k,double th,double a,double b){
    double v=0;
    for(int i=0;i<N;i++){
      double s=abs(a+b*(z[i]-th))-t[i]*(P+z[i]*H);
      v+=w[i]*max(0.,max(s,s*.5+D[i]));
    }
    return v-(a*a+b*b/k)*.25;
  }
  double best(double P,double H,double k,double th){
    double high=0,xx=0,yy=0;
    for(double a=0;a<2.6;a+=.06)for(double b=-2.5;b<2.5;b+=.06){
      double v=score(P,H,k,th,a,b);
      if(v>high) high=v,xx=a,yy=b;
    }
    for(double dx=.03;dx>1.e-6;dx*=.5){
      double x=xx,y=yy;
      for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++){
        double a=x+i*dx,b=y+j*dx;
        double v=score(P,H,k,th,a,b);
        if(v>high) high=v,xx=a,yy=b;
      }
    }
    return high;
  }
};
int main(){
  int n; double p,h,k,t;
  struct Row{int n;double p,h,k,t,val;};
  vector<Row> rows;
  while(cin>>n>>p>>h>>k>>t)rows.push_back({n,p,h,k,t,0});
#pragma omp parallel for
  for(size_t i=0;i<rows.size();i++){
    auto &r=rows[i]; Profile profile(r.n);
    r.val=profile.best(r.p,r.h,r.k,r.t);
  }
  for(auto r:rows)cout<<setprecision(12)<<r.val<<'\n';
}
