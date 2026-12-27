// SA over voltage lifts: group Z_m x|_u Z_l, r orbits, degree D. mode exact(1): closeness = exact 2-walk ; mode 0: dist<=2
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const int W=5; typedef array<u64,W> B;
int m_,l_,u_,G,r,D,n,mode; vector<vector<int>> mul; vector<int> inv_;
mt19937_64 rng;
struct Orb{int i,j,s;};
int deg1(const Orb&o){ if(o.i!=o.j) return 1; return (o.s==0||inv_[o.s]==o.s)?1:2;}
static B N1[320],N2[320];
long cost(const vector<Orb>&E){
  for(int v=0;v<n;v++){N1[v].fill(0);N2[v].fill(0);}
  auto add=[&](int a,int b){N1[a][b>>6]|=1ull<<(b&63);N1[b][a>>6]|=1ull<<(a&63);};
  for(auto&o:E) for(int g=0;g<G;g++) add(o.i*G+g,o.j*G+mul[g][o.s]);
  auto n2=[&](int v){B r_;r_.fill(0);for(int w=0;w<W;w++){u64 x=N1[v][w];while(x){int b=__builtin_ctzll(x)+64*w;x&=x-1;for(int k=0;k<W;k++)r_[k]|=N1[b][k];}}
    if(mode==0){r_[v>>6]|=1ull<<(v&63);for(int k=0;k<W;k++)r_[k]|=N1[v][k];} return r_;};
  long c=0; int nw=(n+63)>>6;
  for(auto&o:E){int a=o.i*G,b=o.j*G+o.s; B A=n2(a),C=n2(b); B T; for(int k=0;k<nw;k++){T[k]=~(A[k]|C[k]); if(k==nw-1&&(n&63))T[k]&=(1ull<<(n&63))-1;}
    for(int k=0;k<nw;k++){u64 x=T[k];while(x){int v=__builtin_ctzll(x)+64*k;x&=x-1;for(int q=0;q<nw;q++)c+=__builtin_popcountll(N1[v][q]&T[q]);}}}
  return c;
}
int main(int c,char**v){
  m_=atoi(v[1]);l_=atoi(v[2]);u_=atoi(v[3]);r=atoi(v[4]);D=atoi(v[5]);mode=atoi(v[6]);double secs=atof(v[7]);rng.seed(atoi(v[8]));
  G=m_*l_;n=r*G; if(n>320)return 1;
  mul.assign(G,vector<int>(G));inv_.assign(G,0);
  vector<int>pw(l_,1);for(int i=1;i<l_;i++)pw[i]=(long)pw[i-1]*u_%m_; if((long)pw[l_-1]*u_%m_!=1%m_)return 2;
  for(int a=0;a<G;a++)for(int b=0;b<G;b++){int x=a%m_,i=a/m_,y=b%m_,j=b/m_;mul[a][b]=(x+pw[i]*y)%m_+m_*((i+j)%l_);if(mul[a][b]==0)inv_[a]=b;}
  vector<int> I,J;for(int g=0;g<G;g++){if(g==0){if(mode==1)I.push_back(g);}else if(inv_[g]==g)I.push_back(g);else J.push_back(g);}
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long best=1e18; auto R=[&](int k){return (int)(rng()%k);};
  while(el()<secs){
    // init: random
    vector<Orb>E; vector<int> need(r,D);
    int guard=0; while(guard++<10000){ vector<int>o;for(int i=0;i<r;i++)if(need[i]>0)o.push_back(i); if(o.empty())break; int i=o[R(o.size())],j=o[R(o.size())];
      if(i!=j){E.push_back({i,j,R(G)});need[i]--;need[j]--;} else if(need[i]>=2&&J.size()&&R(2)){E.push_back({i,i,J[R(J.size())]});need[i]-=2;} else if(I.size()&&R(3)==0){E.push_back({i,i,I[R(I.size())]});need[i]--;} }
    bool ok=true;for(int x:need)if(x)ok=false; if(!ok){ if(I.empty()&&r==1&&D%2)return 3; continue;}
    long cur=cost(E); double T0=max(1.0,cur*0.05),T=T0; long it=0,maxit=60000;
    for(;it<maxit;it++){ if((it&255)==0&&el()>secs)break; T=T0*pow(0.002,(double)it/maxit);
      auto F=E; int a=R(E.size()); int mv=R(4);
      if(mv<2||E.size()<2){ auto&o=F[a]; if(o.i!=o.j)o.s=R(G); else if(deg1(o)==1)o.s=I[R(I.size())]; else o.s=J[R(J.size())];}
      else { int b=R(E.size()); if(a==b)continue; Orb p=F[a],q=F[b]; int dp=deg1(p),dq=deg1(q);
        if(p.i==p.j&&q.i==q.j){ if(p.i==q.i){ if(dp==1&&dq==1&&J.size()){F[a]={p.i,p.i,J[R(J.size())]};F.erase(F.begin()+b);} else continue;}
          else if(dp==2&&dq==2){F[a]={p.i,q.i,R(G)};F[b]={p.i,q.i,R(G)};} else if(dp==1&&dq==1){F[a]={p.i,q.i,R(G)};F.erase(F.begin()+b);} else continue;}
        else if(p.i!=p.j&&q.i!=q.j){ if(R(2))swap(q.i,q.j); // p.i-q.j , q.i-p.j
          Orb x{p.i,q.j,R(G)},y{q.i,p.j,R(G)}; if(x.i==x.j&&y.i==y.j){ if(J.empty())continue; x.s=J[R(J.size())];y.s=J[R(J.size())];}
          else if(x.i==x.j){ // degree: need i twice => J
            if(J.empty())continue; x.s=J[R(J.size())];} else if(y.i==y.j){if(J.empty())continue;y.s=J[R(J.size())];}
          F[a]=x;F[b]=y;}
        else { if(p.i==p.j){swap(p,q);swap(dp,dq);} // p nonloop, q loop at k
          int k=q.i; if(dq==2){ if(k==p.i||k==p.j)continue; F[a]={p.i,k,R(G)};F[b]={p.j,k,R(G)};} else { if(I.empty())continue; if(R(2))swap(p.i,p.j); if(k==p.i)continue; F[a]={p.i,k,R(G)};F[b]={p.j,p.j,I[R(I.size())]}; } }
      }
      vector<int>dg(r,0);bool good=true;for(auto&o:F){dg[o.i]+=deg1(o);if(o.i!=o.j)dg[o.j]+=1;}for(int x:dg)if(x!=D)good=false; if(!good)continue;
      long nc=cost(F); if(nc<=cur||exp((cur-nc)/T)*4294967296.0>(double)(rng()>>32)){E=F;cur=nc;
        if(cur<best){best=cur;} if(cur==0){printf("FOUND n=%d D=%d mode=%d M=%.5f grp=%d,%d,%d r=%d :",n,D,mode,n/(2.0*D*D),m_,l_,u_,r);for(auto&o:E)printf(" %d,%d,%d",o.i,o.j,o.s);printf("\n");fflush(stdout);return 0;}}
    }
  }
  printf("fail n=%d D=%d mode=%d grp=%d,%d,%d r=%d best=%ld\n",n,D,mode,m_,l_,u_,r,best);
}
