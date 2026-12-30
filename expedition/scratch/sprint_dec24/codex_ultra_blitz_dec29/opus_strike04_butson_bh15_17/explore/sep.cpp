// Floating-point separation oracle / table builder for the CMS LP (exploration only).
// Ryser formula for permanents with repeated rows:
//   perm(M) = (-1)^n sum_v (-1)^{|v|} prod_a C(c_a,v_a) prod_b L_v(b)^{d_b},
//   L_v(b) = sum_a v_a zeta^{ab}.  phi_X(z) = Galois-avg Re perm / n!.
// mode "sep": stdin  n q k ; k lines: weight c_0..c_{q-1}
//   enumerate all count vectors d (sum n, sum b d_b = 0 mod q), Galois-average,
//   print the T most violated:  ghat lb d_0..d_{q-1}
// mode "tab": stdin n q nc ; nc lines counts ; nz ; nz lines counts -> float phi table
#include <bits/stdc++.h>
using namespace std;
typedef complex<double> cd;
int n, q;
struct Cls { vector<int> c; double w; vector<vector<cd>> P; vector<double> coef; };
static double lgfact(int k){ return lgamma(k+1.0); }

void prep(Cls& X){
  // enumerate v
  vector<int> v(q,0);
  X.P.clear(); X.coef.clear();
  double nf = exp(lgfact(n));
  while(true){
    double co = 1; int tv=0;
    for(int a=0;a<q;a++){ co *= std::round(exp(lgfact(X.c[a])-lgfact(v[a])-lgfact(X.c[a]-v[a]))); tv+=v[a]; }
    if(((n-tv)&1)) co=-co;
    vector<cd> row(q*(n+1));
    for(int b=0;b<q;b++){
      cd L=0; for(int a=0;a<q;a++) if(v[a]) L += (double)v[a]*polar(1.0, 2*M_PI*((a*b)%q)/q);
      cd p=1; for(int k=0;k<=n;k++){ row[b*(n+1)+k]=p; p*=L; }
    }
    X.P.push_back(row); X.coef.push_back(co/nf);
    int a=0; while(a<q && v[a]==X.c[a]){ v[a]=0; a++; }
    if(a==q) break; v[a]++;
  }
}
double phiraw(const Cls& X, const vector<int>& d){
  cd s=0;
  vector<int> sb; for(int b=0;b<q;b++) if(d[b]) sb.push_back(b);
  for(size_t i=0;i<X.P.size();i++){
    cd p=X.coef[i];
    const cd* r=X.P[i].data();
    for(int b: sb) p*=r[b*(n+1)+d[b]];
    s+=p;
  }
  return s.real();
}
vector<int> units(){ vector<int> u; for(int r=1;r<q;r++) if(std::gcd(r,q)==1) u.push_back(r); return u; }
vector<int> act(const vector<int>& d,int r){ vector<int> e(q,0); for(int b=0;b<q;b++) e[(r*b)%q]+=d[b]; return e; }

int main(int argc,char**argv){
  string mode=argv[1];
  if(scanf("%d %d",&n,&q)!=2) return 1;
  vector<int> U=units();
  auto lbf=[&](const vector<int>& d)->double{
    // prime power parts
    int m=q; vector<pair<int,int>> pp; for(int p=2;p<=m;p++) if(m%p==0){int e=1; while(m%p==0){m/=p; e*=p;} pp.push_back({p,e});}
    for(auto [p,pe]: pp){ if(n%p==0) continue; int step=q/pe; bool ok=true; for(int b=0;b<q;b++) if(d[b] && b%step){ok=false;break;} if(ok) return 1.0/n; }
    return 0.0;
  };
  if(mode=="sep"){
    int k; scanf("%d",&k); vector<Cls> cl(k);
    for(auto& X: cl){ scanf("%lf",&X.w); X.c.resize(q); for(auto&x:X.c) scanf("%d",&x); prep(X); }
    int T=atoi(argv[2]);
    // enumerate all d
    vector<vector<int>> all;
    vector<int> d(q,0);
    function<void(int,int,int)> rec=[&](int b,int left,int s){
      if(b==q-1){ d[b]=left; if((s+ b*left)%q==0) all.push_back(d); d[b]=0; return; }
      for(int x=0;x<=left;x++){ d[b]=x; rec(b+1,left-x,(s+b*x)%q); } d[b]=0; };
    rec(0,n,0);
    // index
    map<vector<int>,int> idx; for(size_t i=0;i<all.size();i++) idx[all[i]]=i;
    vector<double> val(all.size());
    const int BS=64;
    size_t NB=(all.size()+BS-1)/BS;
    #pragma omp parallel for schedule(dynamic,4)
    for(size_t blk=0; blk<NB; blk++){
      size_t i0=blk*BS, i1=min(all.size(), i0+BS);
      int nb=i1-i0;
      vector<int> off[BS]; // offsets b*(n+1)+d_b
      for(int t=0;t<nb;t++){ const auto& d=all[i0+t]; for(int b=0;b<q;b++) if(d[b]) off[t].push_back(b*(n+1)+d[b]); }
      double acc[BS]; for(int t=0;t<nb;t++) acc[t]=1.0;
      for(auto& X: cl){
        cd s[BS]; for(int t=0;t<nb;t++) s[t]=0;
        for(size_t vi=0; vi<X.P.size(); vi++){
          const cd* r=X.P[vi].data(); double co=X.coef[vi];
          for(int t=0;t<nb;t++){ cd p=co; for(int o: off[t]) p*=r[o]; s[t]+=p; }
        }
        for(int t=0;t<nb;t++) acc[t]+=X.w*s[t].real();
      }
      for(int t=0;t<nb;t++) val[i0+t]=acc[t];
    }
    vector<pair<double,int>> res;
    vector<char> done(all.size(),0);
    for(size_t i=0;i<all.size();i++){ if(done[i]) continue; double s=0; int cnt=0; vector<int> canon=all[i];
      for(int r: U){ auto e=act(all[i],r); int j=idx[e]; s+=val[j]; cnt++; done[j]=1; if(e>canon) canon=e; }
      double g=s/cnt; double lb=lbf(all[i]); res.push_back({g-lb, idx[canon]}); }
    sort(res.begin(),res.end());
    fprintf(stderr,"total z classes %zu min %.9f\n",res.size(),res[0].first);
    for(int t=0;t<T && t<(int)res.size();t++){ if(res[t].first>-1e-7) break; printf("%.12f",res[t].first); for(int x: all[res[t].second]) printf(" %d",x); printf("\n"); }
  } else {
    int nc; scanf("%d",&nc); vector<Cls> cl(nc);
    for(auto&X:cl){ X.c.resize(q); for(auto&x:X.c) scanf("%d",&x); }
    int nz; scanf("%d",&nz); vector<vector<int>> zs(nz, vector<int>(q));
    for(auto&z:zs) for(auto&x:z) scanf("%d",&x);
    vector<vector<double>> out(nz, vector<double>(nc));
    // expand Galois images
    vector<vector<int>> ex; for(auto& z: zs) for(int r: U) ex.push_back(act(z,r));
    size_t NE=ex.size(); const int BS=64; size_t NB=(NE+BS-1)/BS;
    for(int ci=0;ci<nc;ci++){ prep(cl[ci]);
      vector<double> val(NE);
      #pragma omp parallel for schedule(dynamic,4)
      for(size_t blk=0; blk<NB; blk++){
        size_t i0=blk*BS, i1=min(NE,i0+BS); int nb=i1-i0;
        vector<int> off[BS];
        for(int t=0;t<nb;t++){ const auto& d=ex[i0+t]; for(int b=0;b<q;b++) if(d[b]) off[t].push_back(b*(n+1)+d[b]); }
        cd s[BS]; for(int t=0;t<nb;t++) s[t]=0;
        const Cls& X=cl[ci];
        for(size_t vi=0; vi<X.P.size(); vi++){
          const cd* r=X.P[vi].data(); double co=X.coef[vi];
          for(int t=0;t<nb;t++){ cd p=co; for(int o: off[t]) p*=r[o]; s[t]+=p; }
        }
        for(int t=0;t<nb;t++) val[i0+t]=s[t].real();
      }
      for(int zi=0;zi<nz;zi++){ double s=0; for(size_t r=0;r<U.size();r++) s+=val[zi*U.size()+r]; out[zi][ci]=s/U.size(); }
      cl[ci].P.clear(); cl[ci].P.shrink_to_fit(); }
    for(int zi=0;zi<nz;zi++){ for(int ci=0;ci<nc;ci++) printf("%.15g ",out[zi][ci]); printf("\n"); }
  }
}
