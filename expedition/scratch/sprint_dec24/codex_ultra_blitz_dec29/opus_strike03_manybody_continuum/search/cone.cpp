// Floating search: solve (H - l) W = I, W a block matrix on the half torus (c columns, height h).
// Rows are stored only for orbit representatives of the half-torus symmetry group.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
#include <algorithm>
#include <string>
#include <omp.h>
using namespace std; typedef uint32_t u32; typedef int64_t i64;
int c,h,n; double g,Jv=1,Jh=1;
struct Bd{int i,j;double J;}; vector<Bd> B; vector<vector<pair<int,double>>> F;
vector<vector<int>> G; // site perms
vector<vector<u32>> st; vector<int> posi; // config -> index in sector
vector<vector<int>> repOf, gOf; vector<vector<int>> reps; // per sector
vector<vector<vector<int>>> inv; // inv[k][g][idx] = index of g^{-1} s
int K; // n/2
int nG; // number of site perms; g>=nG means composed with flip (only k==n/2)
u32 full;
u32 act(int g_,u32 s){u32 t=0;for(int i=0;i<n;i++)if(s>>i&1)t|=1u<<G[g_][i];return t;}
vector<vector<int>> hp,hq; vector<vector<float>> hv; vector<vector<double>> hd;
vector<size_t> off; size_t N;
template<class T,class U> void apply(const vector<T>&W,vector<U>&R,double l){
  for(int k=0;k<=K;k++){ int D=st[k].size(), nr=reps[k].size();
    #pragma omp parallel
    { vector<double> acc(D),Y(max(k?st[k-1].size():1,st[min(k+1,n)].size()));
    #pragma omp for schedule(dynamic,4)
    for(int r=0;r<nr;r++){ u32 s=st[k][reps[k][r]]; const T*w=&W[off[k]+(size_t)r*D];
      double d0=0; vector<double> zz(n,0.0);
      // right multiplication by h and diagonal
      for(int i=0;i<n;i++) for(auto&f:F[i]) zz[f.first]+=f.second*((s>>i&1)?.25:-.25);
      d0=hd[k][reps[k][r]]-l;
      for(int a=0;a<D;a++){ u32 t=st[k][a]; double z=0; for(int i=0;i<n;i++) z+=(t>>i&1)?zz[i]:-zz[i];
        double v=(d0+hd[k][a]-z)*w[a]; for(int e=hp[k][a];e<hp[k][a+1];e++) v+=hv[k][e]*w[hq[k][e]]; acc[a]=v; }
      for(auto&b:B) if((s>>b.i^s>>b.j)&1){ int t=posi[s^(1u<<b.i)^(1u<<b.j)]; const T*q=&W[off[k]+(size_t)repOf[k][t]*D]; const int*p=inv[k][gOf[k][t]].data(); double J=b.J/2;
        for(int a=0;a<D;a++) acc[a]+=J*q[p[a]]; }
      for(int i=0;i<n;i++) if(!F[i].empty()){ bool up=s>>i&1; int k2=up?k-1:k+1; u32 t=s^(1u<<i); bool fl=false; if(k2>K){k2=n-k2;t^=full;fl=true;}
        int ti=posi[t]; int D2=st[k2].size(); const T*q=&W[off[k2]+(size_t)repOf[k2][ti]*D2]; const int*p=inv[k2][gOf[k2][ti]].data();
        for(int a=0;a<D2;a++) Y[a]=q[p[a]];
        for(auto&f:F[i]){ double J=f.second/2; int j=f.first; u32 m=1u<<j; u32 want=up?m:0; u32 x=fl?full:0;
          for(int a=0;a<D;a++){ u32 u=st[k][a]; if((u&m)==want) acc[a]-=J*Y[posi[u^m^x]]; } } }
      U*o=&R[off[k]+(size_t)r*D]; for(int a=0;a<D;a++) o[a]=acc[a];
    } } } }
vector<vector<int>> osz;
#define orbsz(k,r) osz[k][r]
template<class T,class U> double dot(const vector<T>&a,const vector<U>&b){ double tot=0; for(int k=0;k<=K;k++){ int D=st[k].size(),nr=reps[k].size(); double s=0;
   #pragma omp parallel for reduction(+:s)
   for(int r=0;r<nr;r++){ double q=0; for(size_t i=off[k]+(size_t)r*D,e=i+D;i<e;i++) q+=(double)a[i]*b[i]; 
      // orbit size
      s+=q*orbsz(k,r); }
   tot+=s*(k==n-k?1:2);} return tot;}
int main(int ac,char**av){ c=atoi(av[1]);h=atoi(av[2]);g=atof(av[3]);double lps=atof(av[4]);int maxit=atoi(av[5]);const char*out=ac>6?(av[6][0]==45?0:av[6]):0; if(ac>7){double a=atof(av[7]);Jv=1+a;Jh=1-a;}
  n=c*h;K=n/2;full=(1u<<n)-1; auto id=[&](int x,int y){return x*h+((y%h)+h)%h;};
  for(int x=0;x<c;x++)for(int y=0;y<h;y++){B.push_back({id(x,y),id(x,y+1),Jv});if(x+1<c){B.push_back({id(x,y),id(x+1,y),Jh});if(g!=0){B.push_back({id(x,y),id(x+1,y+1),g});B.push_back({id(x,y+1),id(x+1,y),g});}}}
  F.resize(n); for(int x:{0,c-1})for(int y=0;y<h;y++){F[id(x,y)].push_back({id(x,y),Jh});if(g!=0){F[id(x,y)].push_back({id(x,y+1),g});F[id(x,y)].push_back({id(x,y-1),g});}}
  for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int t=0;t<h;t++){vector<int>p(n);for(int x=0;x<c;x++)for(int y=0;y<h;y++)p[id(x,y)]=id(a?c-1-x:x,(b?-y:y)+t);G.push_back(p);} nG=G.size();
  st.resize(n+1);posi.resize(1u<<n);for(u32 s=0;s<=full;s++){int k=__builtin_popcount(s);posi[s]=st[k].size();st[k].push_back(s);}
  repOf.resize(K+1);gOf.resize(K+1);reps.resize(K+1);inv.resize(K+1);hp.resize(K+1);hq.resize(K+1);hv.resize(K+1);hd.resize(K+1);osz.resize(K+1);off.assign(K+2,0);
  for(int k=0;k<=K;k++){int D=st[k].size();int ng=(2*k==n)?2*nG:nG;repOf[k].assign(D,-1);gOf[k].assign(D,0);inv[k].assign(ng,vector<int>(D));
    #pragma omp parallel for
    for(int q=0;q<ng;q++)for(int a=0;a<D;a++){u32 t=act(q%nG,st[k][a]);if(q>=nG)t^=full;inv[k][q][posi[t]]=a;}
    vector<vector<int>> fw(ng,vector<int>(D)); for(int q=0;q<ng;q++)for(int a=0;a<D;a++)fw[q][inv[k][q][a]]=a;
    for(int a=0;a<D;a++)if(repOf[k][a]<0){int r=reps[k].size();reps[k].push_back(a);int z=0;for(int q=0;q<ng;q++){int t=fw[q][a];if(repOf[k][t]<0){repOf[k][t]=r;gOf[k][t]=q;z++;}}osz[k].push_back(z);}
    hp[k].push_back(0);hd[k].resize(D);for(int a=0;a<D;a++){u32 s=st[k][a];double d=0;for(auto&b:B){if((s>>b.i^s>>b.j)&1){d-=b.J/4;hq[k].push_back(posi[s^(1u<<b.i)^(1u<<b.j)]);hv[k].push_back(b.J/2);}else d+=b.J/4;}hd[k][a]=d;hp[k].push_back(hq[k].size());}
    off[k+1]=off[k]+(size_t)D*reps[k].size();}
  N=off[K+1]; fprintf(stderr,"n=%d entries %zu\n",n,N);
  double l=lps*2*n; vector<double> x(N,0.0); vector<float> r(N,0.f),p,q(N); 
  auto setI=[&](vector<float>&v){for(int k=0;k<=K;k++)for(size_t a=0;a<reps[k].size();a++)v[off[k]+a*st[k].size()+reps[k][a]]+=1.f;};
  setI(r);p=r;double rr=dot(r,r),bn=rr;double t0=omp_get_wtime(); int it=0;
  for(;it<maxit;it++){ apply(p,q,l); double pq=dot(p,q); if(!(pq>0)){printf("negative curvature it %d: Rayleigh/site %.12f\n",it,(pq/dot(p,p)+l)/(2*n));return 2;} double al=rr/pq;
    #pragma omp parallel for
    for(size_t i=0;i<N;i++){x[i]+=al*p[i];r[i]-=al*q[i];}
    if(it%20==19){ apply(x,q,l);
      #pragma omp parallel for
      for(size_t i=0;i<N;i++) q[i]=-q[i];
      setI(q); r=q; }
    double r2=dot(r,r); double be=r2/rr; rr=r2;
    #pragma omp parallel for
    for(size_t i=0;i<N;i++)p[i]=r[i]+be*p[i];
    if(it%5==4||rr<1e-14*bn){fprintf(stderr,"it %d rel %.2e  %.1fs\n",it,sqrt(rr/bn),omp_get_wtime()-t0);} 
    if(rr<1e-15*bn)break; }
  apply(x,q,l); double xx=dot(x,x),xq=dot(x,q); double mx=0,wm=0; for(int k=0;k<=K;k++)for(size_t a=0;a<reps[k].size();a++){double s=0;for(size_t b=0;b<st[k].size();b++){double v=q[off[k]+a*st[k].size()+b]-(b==(size_t)reps[k][a]);s+=fabs(v);wm=max(wm,fabs(x[off[k]+a*st[k].size()+b]));}mx=max(mx,s);}
  printf("c=%d h=%d g=%g l/site=%.10f it=%d Rayleigh/site=%.12f max residual row sum=%.3e max|W|=%.3e time %.1f\n",c,h,g,lps,it,(xq/xx+l)/(2*n),mx,wm,omp_get_wtime()-t0);
  if(out){FILE*f=fopen(out,"wb");vector<i64> z(N);for(size_t i=0;i<N;i++)z[i]=llround(x[i]*67108864.0);fwrite(z.data(),8,N,f);fclose(f);} }
