// Search tool (floating point SDP used ONLY to discover certificates; exact checking is separate).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef vector<double> V; typedef long long ll;
static int K; static bool noC5; 
struct Gr{int n; unsigned adj[10];};
static bool okG(const Gr&g){
  for(int i=0;i<g.n;i++)for(int j=i+1;j<g.n;j++)if(g.adj[i]>>j&1){ if(g.adj[i]&g.adj[j])return false;
    if(noC5){ for(int a=0;a<g.n;a++)if((g.adj[i]>>a&1)&&a!=j)for(int b=0;b<g.n;b++)if((g.adj[j]>>b&1)&&b!=i&&b!=a)if(g.adj[a]&g.adj[b]&~(1u<<i)&~(1u<<j))return false;}
  } return true;}
static ll code(const Gr&g,const int*p){ll c=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++)c=c*2+((g.adj[p[i]]>>p[j])&1);return c;}
static ll canon(const Gr&g){ // brute with fixed first k labelled =0
  vector<int>p(g.n);iota(p.begin(),p.end(),0);ll b=-1;
  // sort by degree classes
  auto key=[&](int v){int d=__builtin_popcount(g.adj[v]);int s=0;for(int u=0;u<g.n;u++)if(g.adj[v]>>u&1){int x=__builtin_popcount(g.adj[u]);s+=x*x+1;}return d*1000+s;};
  vector<int>k(g.n);for(int i=0;i<g.n;i++)k[i]=key(i);
  sort(p.begin(),p.end(),[&](int a,int b){return k[a]!=k[b]?k[a]<k[b]:a<b;});
  vector<int> ks;for(int v:p)ks.push_back(k[v]);
  // permute within classes
  function<void(int)> rec=[&](int i){ if(i==g.n){ll c=code(g,p.data());if(c>b)b=c;return;}
    int e=i;while(e<g.n&&ks[e]==ks[i])e++;
    for(int j=i;j<e;j++){swap(p[i],p[j]);rec(i+1);swap(p[i],p[j]);}};
  rec(0);return b;}
static vector<Gr> gens(int n){ vector<Gr> cur;Gr g{};g.n=1;cur.push_back(g);
  for(int m=2;m<=n;m++){ map<ll,Gr> s; for(auto&h:cur)for(unsigned S=0;S<(1u<<(m-1));S++){ bool ind=true;for(int i=0;i<m-1;i++)if((S>>i&1)&&(h.adj[i]&S)){ind=false;break;} if(!ind)continue;
      Gr q=h;q.n=m;q.adj[m-1]=S;for(int i=0;i<m-1;i++)if(S>>i&1)q.adj[i]|=1u<<(m-1); if(noC5&&!okG(q))continue; s.emplace(canon(q),q);} cur.clear();for(auto&x:s)cur.push_back(x.second);}
  return cur;}
// labelled code
static ll lab(const Gr&g,const int*p,int k){ll c=0;for(int j=1;j<k;j++)for(int i=0;i<j;i++)c=c*2+((g.adj[p[i]]>>p[j])&1);return c;}
struct Ent{int i,j;double v;};
struct Block{int n;int s;ll type; vector<vector<Ent>> B;}; // per H
struct CutT{ll type;int np;vector<unsigned> pats; vector<vector<array<int,2>>> dummy; vector<map<pair<int,int>,double>> W; V ind; vector<V> md; vector<vector<char>> pos;}; // per H
int main(int argc,char**argv){
  K=atoi(argv[1]);noC5=atoi(argv[2]);double f=atof(argv[3]);double lo=argc>4?atof(argv[4]):-1,hi=argc>5?atof(argv[5]):-1;int mind=argc>6?atoi(argv[6]):0; int rounds=argc>7?atoi(argv[7]):12; int half=argc>8?atoi(argv[8]):1;
  auto Hs=gens(K);int nH=Hs.size();fprintf(stderr,"K=%d graphs %d\n",K,nH);
  int R=K-2; vector<CutT> cuts; map<ll,int> cid; vector<Gr> types=gens(R); map<ll,int> isrep;
  vector<int> idp(10);iota(idp.begin(),idp.end(),0);
  for(auto&t:types){CutT c;c.type=lab(t,idp.data(),R);for(unsigned S=0;S<(1u<<R);S++){bool ok=true;for(int i=0;i<R;i++)if((S>>i&1)&&(t.adj[i]&S))ok=false; if(ok)c.pats.push_back(S);}c.np=c.pats.size();c.W.resize(nH);c.ind.assign(nH,0);c.md.assign(nH,V(c.np,0));c.pos.assign(c.np,vector<char>(c.np,0));cid[c.type]=cuts.size();cuts.push_back(c);}
  vector<V> degcols; // min degree columns: for types on K-1 vertices, root v
  vector<Gr> t1=gens(K-1); map<ll,int> did; for(auto&t:t1){did[lab(t,idp.data(),K-1)]=did.size();}
  vector<V> degA, degI; if(mind){degA.assign(did.size()*(K-1),V(nH,0));degI=degA;}
  vector<Block> bl; map<pair<int,ll>,int> bid; vector<map<ll,int>> fid;
  for(int s=K-2;s>=0;s-=2){ for(auto&t:gens(max(s,1))){ if(s==0){Block b;b.n=0;b.s=0;b.type=0;b.B.resize(nH);bid[{0,0}]=bl.size();bl.push_back(b);fid.push_back({});break;} Block b;b.n=0;b.s=s;b.type=lab(t,idp.data(),s);b.B.resize(nH);bid[{s,b.type}]=bl.size();bl.push_back(b);fid.push_back({});} }
  double fact=1;for(int i=2;i<=K;i++)fact*=i;
  V edens(nH,0);
  for(int h=0;h<nH;h++){auto&g=Hs[h];for(int i=0;i<K;i++)edens[h]+=__builtin_popcount(g.adj[i]);edens[h]/=K*(K-1);
    vector<int>p(K);iota(p.begin(),p.end(),0); vector<map<pair<int,int>,double>> acc(bl.size());
    do{ // cut types
      ll c=lab(g,p.data(),R);auto it=cid.find(c); if(it!=cid.end()){auto&ct=cuts[it->second];ct.ind[h]+=1/fact; int x=p[R],y=p[R+1]; {unsigned A=0;for(int i=0;i<R;i++)if(g.adj[x]>>p[i]&1)A|=1u<<i;int a=lower_bound(ct.pats.begin(),ct.pats.end(),A)-ct.pats.begin();ct.md[h][a]+=1/fact;} if(g.adj[x]>>y&1){unsigned A=0,B=0;for(int i=0;i<R;i++){if(g.adj[x]>>p[i]&1)A|=1u<<i;if(g.adj[y]>>p[i]&1)B|=1u<<i;}int a=lower_bound(ct.pats.begin(),ct.pats.end(),A)-ct.pats.begin(),b=lower_bound(ct.pats.begin(),ct.pats.end(),B)-ct.pats.begin();ct.W[h][{min(a,b),max(a,b)}]+=1/fact;ct.pos[a][b]=ct.pos[b][a]=1;}}
      if(mind){ll d=lab(g,p.data(),K-1);auto jt=did.find(d);if(jt!=did.end()){for(int r=0;r<K-1;r++){int ix=jt->second*(K-1)+r;degI[ix][h]+=1/fact;if(g.adj[p[r]]>>p[K-1]&1)degA[ix][h]+=1/fact;}}}
      for(int s=K-2;s>=0;s-=2){auto bt=bid.find({s,lab(g,p.data(),s)});if(bt==bid.end())continue;int e=(K-s)/2;
        bool srt=true;for(int i=1;i<e;i++)if(p[s+i]<p[s+i-1]||p[s+e+i]<p[s+e+i-1])srt=false; if(!srt)continue;
        ll F[2];for(int z=0;z<2;z++){vector<int>q(p.begin(),p.begin()+s);vector<int>r(p.begin()+s+z*e,p.begin()+s+(z+1)*e);ll best=-1;do{auto qq=q;qq.insert(qq.end(),r.begin(),r.end());best=max(best,lab(g,qq.data(),s+e));}while(next_permutation(r.begin(),r.end()));F[z]=best;}
        int b=bt->second;int id[2];for(int z=0;z<2;z++){auto ft=fid[b].find(F[z]);if(ft==fid[b].end()){id[z]=fid[b].size();fid[b][F[z]]=id[z];bl[b].n++;}else id[z]=ft->second;}
        double w=1;for(int i=2;i<=e;i++)w*=i*1.0;w=w*w/fact; acc[b][{id[0],id[1]}]+=w;}
    }while(next_permutation(p.begin(),p.end()));
    for(size_t b=0;b<bl.size();b++)for(auto&x:acc[b])bl[b].B[h].push_back({x.first.first,x.first.second,x.second});
  }
  for(auto&b:bl)fprintf(stderr,"[%d:%d]",b.s,b.n);fprintf(stderr,"\n");
  // LP columns
  vector<V> cols; vector<string> names; set<string> have;

  // states: 0 = out; 1..9 = in with c=(st-1)/3 in halves, beta=(st-1)%3 in halves
  auto cc=[&](int st){return st==0?0.5:((st-1)/3)/2.0;};auto be=[&](int st){return st==0?0:(st-1)%3;};
  auto mu2=[&](int s1,int s2)->double{if(s1==0&&s2==0)return 0;double x=cc(s1),y=cc(s2);return x*y+(1-x)*(1-y);};
  auto addcut=[&](int ci,const vector<int>&c)->bool{
    string nm="cut "+to_string(cuts[ci].type)+" ";for(int x:c)nm+=char('0'+x); if(have.count(nm))return false;have.insert(nm);
    V a(nH);for(int h=0;h<nH;h++){double s=0;for(auto&w:cuts[ci].W[h])s+=w.second*mu2(c[w.first.first],c[w.first.second]);for(int i=0;i<cuts[ci].np;i++)s-=4*f*be(c[i])/2.0*cuts[ci].md[h][i];a[h]=s;}
    cols.push_back(a);names.push_back(nm);return true;};
  vector<unsigned long> seeds(cuts.size());for(size_t i=0;i<seeds.size();i++)seeds[i]=i*7919+1;
  auto sep=[&](int ci,const V&p,vector<int>&best)->double{auto&ct=cuts[ci];mt19937 rng(seeds[ci]+=12345);int n=ct.np;vector<V> W(n,V(n,0));V md(n,0);for(int h=0;h<nH;h++){for(int i=0;i<n;i++)md[i]+=p[h]*ct.md[h][i];for(auto&w:ct.W[h]){W[w.first.first][w.first.second]+=p[h]*w.second/2;W[w.first.second][w.first.first]+=p[h]*w.second/2;}}
    double bv=1e9;for(int tr=0;tr<150;tr++){vector<int>c(n);
      for(int i=0;i<n;i++){ if(tr%3==0)c[i]=1+3*(rng()%3)+1; else c[i]=rng()%10; }
      if(half==0)for(auto&x:c)x=1+3*((x-1+9)/3%3)+1;
      // repair beta
      for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(ct.pos[i][j]&&be(c[i])+be(c[j])>2){if(i==j)c[i]=c[i]-1;else c[i]-=min(be(c[i]),be(c[i])+be(c[j])-2);}
      bool ch=true;int it=0;while(ch&&it++<200){ch=false;
        for(int ii=0;ii<n;ii++){int i=rng()%n;if(it%2)i=ii;double bq=1e9,cur=0;int bx=c[i];int bmax=2;for(int j=0;j<n;j++)if(j!=i&&ct.pos[i][j])bmax=min(bmax,2-be(c[j]));if(ct.pos[i][i])bmax=min(bmax,1);
          for(int z=0;z<10;z++){if(be(z)>bmax)continue;if(half==0&&(z==0||be(z)!=1))continue;double v=W[i][i]*mu2(z,z)-2*f*be(z)*md[i];for(int j=0;j<n;j++)if(j!=i)v+=2*W[i][j]*mu2(z,c[j]);if(z==c[i])cur=v;if(v<bq-1e-13){bq=v;bx=z;}}
          if(bq<cur-1e-12){c[i]=bx;ch=true;}}
        // pair moves
        if(!ch&&half)for(int i=0;i<n&&!ch;i++)for(int j=0;j<i&&!ch;j++)if(W[i][j]>1e-9){auto ev=[&](){double v=0;for(int k:{i,j}){v+=W[k][k]*mu2(c[k],c[k])-2*f*be(c[k])*md[k];for(int l=0;l<n;l++)if(l!=i&&l!=j)v+=2*W[k][l]*mu2(c[k],c[l]);}return v+2*W[i][j]*mu2(c[i],c[j]);};
            int o1=c[i],o2=c[j];double cu=ev(),bq=cu;int b1=o1,b2=o2;auto cap=[&](int k,int ex){int bm=ct.pos[k][k]?1:2;for(int l=0;l<n;l++)if(l!=k&&l!=ex&&ct.pos[k][l])bm=min(bm,2-be(c[l]));return bm;};int m1=cap(i,j),m2=cap(j,i);
            for(int z=0;z<10;z++)if(be(z)<=m1)for(int y=0;y<10;y++)if(be(y)<=m2&&(be(z)+be(y)<=2||!ct.pos[i][j])){c[i]=z;c[j]=y;double v=ev();if(v<bq-1e-12){bq=v;b1=z;b2=y;}}
            c[i]=b1;c[j]=b2;if(b1!=o1||b2!=o2)ch=true;}
      }
      double v=0;for(int i=0;i<n;i++){v-=2*f*be(c[i])*md[i];for(int j=0;j<n;j++)v+=W[i][j]*mu2(c[i],c[j]);}
      bool ok=true;for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(ct.pos[i][j]&&be(c[i])+be(c[j])>2)ok=false;
      if(ok&&v<bv-1e-12){bv=v;best=c;}}
    if(cc(best[0])==1&&best[0])for(auto&x:best)if(x)x=1+3*(2-(x-1)/3)+(x-1)%3;
    return bv;};
  mt19937 rng(1);
  // initial columns
  for(int r=0;r<6;r++){V p(nH);double s=0;for(auto&x:p){x=-log((rng()%100000+1)/100001.0);s+=x;}for(auto&x:p)x/=s;for(size_t ci=0;ci<cuts.size();ci++){vector<int>b;sep(ci,p,b);addcut(ci,b);}}
  auto addden=[&](double c,int sg,const char*nm){ for(size_t ci=0;ci<cuts.size();ci++){V a(nH);for(int h=0;h<nH;h++){double s=0;for(auto&w:cuts[ci].W[h])s+=w.second;a[h]=sg*(s-2*c*cuts[ci].ind[h]);}cols.push_back(a);names.push_back(string(nm)+" "+to_string(cuts[ci].type));}};
  if(lo>=0)addden(lo,1,"lo");if(hi>=0)addden(hi,-1,"hi");
  if(mind)for(size_t i=0;i<degA.size();i++){V a(nH);bool nz=false;for(int h=0;h<nH;h++){a[h]=degA[i][h]-4*f*degI[i][h];if(degI[i][h]>0)nz=true;}if(nz){cols.push_back(a);names.push_back("deg "+to_string(i));}}
  double tval=0;
  for(int round=0;round<rounds;round++){
    int m=nH+1,nc=cols.size(),nl=nc+nH+1,nb=bl.size();
    // LP matrix L[i][k], i constraint
    vector<V> L(m,V(nl,0));for(int h=0;h<nH;h++){for(int c=0;c<nc;c++)L[h][c]=cols[c][h];L[h][nc+h]=1;L[h][nl-1]=-1;}for(int c=0;c<nc;c++)L[nH][c]=1;
    V b(m,-1);b[nH]=1;V cl(nl,0);cl[nl-1]=1;
    double nt=nl;for(auto&x:bl)nt+=x.n;
    typedef vector<double> M; auto mul=[&](const M&A,const M&B,int n){M C(n*n,0);for(int i=0;i<n;i++)for(int k=0;k<n;k++){double a=A[i*n+k];if(a!=0){const double*q=&B[k*n];double*r=&C[i*n];for(int j=0;j<n;j++)r[j]+=a*q[j];}}return C;};
    auto chol=[&](M&A,int n)->bool{for(int j=0;j<n;j++){double d=A[j*n+j];for(int k=0;k<j;k++)d-=A[j*n+k]*A[j*n+k];if(!(d>0))return false;d=sqrt(d);A[j*n+j]=d;for(int i=j+1;i<n;i++){double s=A[i*n+j];const double*p=&A[i*n],*q=&A[j*n];for(int k=0;k<j;k++)s-=p[k]*q[k];A[i*n+j]=s/d;}for(int i=0;i<j;i++)A[i*n+j]=0;}return true;};
    auto inv=[&](const M&A,int n){M Lc=A;chol(Lc,n);M I(n*n,0);for(int c=0;c<n;c++){V x(n,0);for(int i=c;i<n;i++){double s=i==c;for(int k=c;k<i;k++)s-=Lc[i*n+k]*x[k];x[i]=s/Lc[i*n+i];}for(int i=n-1;i>=0;i--){double s=x[i];for(int k=i+1;k<n;k++)s-=Lc[k*n+i]*x[k];x[i]=s/Lc[i*n+i];}for(int i=0;i<n;i++)I[i*n+c]=x[i];}return I;};
    vector<M> X(nb),Z(nb);for(int k=0;k<nb;k++){int n=bl[k].n;X[k].assign(n*n,0);Z[k]=X[k];for(int i=0;i<n;i++){X[k][i*n+i]=1;Z[k][i*n+i]=1;}}
    V xl(nl,1),zl(nl,1),y(m,0);
    double pinf=0,dinf=0,mu=0;
    for(int it=0;it<80;it++){
      // residuals
      V rp(m);for(int i=0;i<m;i++){double s=b[i];for(int k=0;k<nl;k++)s-=L[i][k]*xl[k];rp[i]=s;}
      for(int k=0;k<nb;k++)for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h])rp[h]-=e.v*X[k][e.i*bl[k].n+e.j];
      V rl(nl);for(int k=0;k<nl;k++){double s=cl[k]-zl[k];for(int i=0;i<m;i++)s-=y[i]*L[i][k];rl[k]=s;}
      vector<M> Rd(nb);for(int k=0;k<nb;k++){int n=bl[k].n;Rd[k].assign(n*n,0);for(int i=0;i<n*n;i++)Rd[k][i]=-Z[k][i];for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h]){Rd[k][e.i*n+e.j]-=y[h]*e.v/2;Rd[k][e.j*n+e.i]-=y[h]*e.v/2;}}
      mu=0;for(int k=0;k<nl;k++)mu+=xl[k]*zl[k];for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mu+=X[k][i]*Z[k][i];mu/=nt;
      pinf=0;for(double v:rp)pinf=max(pinf,fabs(v));dinf=0;for(double v:rl)dinf=max(dinf,fabs(v));for(auto&r:Rd)for(double v:r)dinf=max(dinf,fabs(v));
      if(mu<1e-10&&pinf<1e-9&&dinf<1e-8)break;
      vector<M> Zi(nb);
      #pragma omp parallel for schedule(dynamic)
      for(int k=0;k<nb;k++)Zi[k]=inv(Z[k],bl[k].n);
      vector<V> S(m,V(m,0));
      #pragma omp parallel for schedule(dynamic)
      for(int i=0;i<m;i++){V w(nl);for(int k=0;k<nl;k++)w[k]=L[i][k]*xl[k]/zl[k];for(int j=0;j<=i;j++){double s=0;for(int k=0;k<nl;k++)s+=w[k]*L[j][k];S[i][j]+=s;}
        if(i<nH)for(int k=0;k<nb;k++){int n=bl[k].n;if(bl[k].B[i].empty())continue;M T(n*n,0);for(auto&e:bl[k].B[i]){double v=e.v/2;for(int c=0;c<n;c++){T[e.i*n+c]+=v*Zi[k][e.j*n+c];T[e.j*n+c]+=v*Zi[k][e.i*n+c];}}M U=mul(X[k],T,n);for(int j=0;j<=i;j++){double s=0;for(auto&e:bl[k].B[j])s+=e.v*(U[e.i*n+e.j]+U[e.j*n+e.i])/2;S[i][j]+=s;}}}
      M Sc(m*m);for(int i=0;i<m;i++)for(int j=0;j<=i;j++)Sc[i*m+j]=S[i][j];for(int i=0;i<m;i++)Sc[i*m+i]*=1+1e-13;
      if(!chol(Sc,m)){fprintf(stderr,"schur fail it %d mu %g\n",it,mu);break;}
      vector<M> dX(nb),dZ(nb),cX(nb),cZ(nb);V dxl(nl),dzl(nl),dy(m),cxl(nl,0),czl(nl,0);
      double ap=1,ad=1;
      for(int ph=0;ph<2;ph++){
        double sig=0;if(ph==1){double mm=0;for(int k=0;k<nl;k++)mm+=(xl[k]+ap*dxl[k])*(zl[k]+ad*dzl[k]);for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mm+=(X[k][i]+ap*dX[k][i])*(Z[k][i]+ad*dZ[k][i]);mm/=nt;sig=pow(max(mm,0.0)/mu,2);if(sig>1)sig=1;if(min(ap,ad)<0.2)sig=max(sig,0.3);cX=dX;cZ=dZ;cxl=dxl;czl=dzl;}
        // dX = sig mu Zi - X - (X dZ Zi) - corr ; dZ = Rd - sum dy A
        V rhs=rp; V tl(nl);for(int k=0;k<nl;k++){tl[k]=(sig*mu-(ph?cxl[k]*czl[k]:0))/zl[k]-xl[k]-xl[k]*rl[k]/zl[k];}
        for(int i=0;i<m;i++)for(int k=0;k<nl;k++)rhs[i]-=L[i][k]*tl[k];
        vector<M> TT(nb);for(int k=0;k<nb;k++){int n=bl[k].n;M Q=mul(X[k],Rd[k],n);if(ph){M q2=mul(cX[k],cZ[k],n);for(int i=0;i<n*n;i++)Q[i]+=q2[i];}M T=mul(Q,Zi[k],n);M W(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)W[i*n+j]=sig*mu*Zi[k][i*n+j]-X[k][i*n+j]-(T[i*n+j]+T[j*n+i])/2;TT[k]=W;for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h])rhs[h]-=e.v*W[e.i*n+e.j];}
        for(int i=0;i<m;i++){double s=rhs[i];for(int k=0;k<i;k++)s-=Sc[i*m+k]*dy[k];dy[i]=s/Sc[i*m+i];}for(int i=m-1;i>=0;i--){double s=dy[i];for(int k=i+1;k<m;k++)s-=Sc[k*m+i]*dy[k];dy[i]=s/Sc[i*m+i];}
        for(int k=0;k<nl;k++){double s=rl[k];for(int i=0;i<m;i++)s-=dy[i]*L[i][k];dzl[k]=s;dxl[k]=(sig*mu-(ph?cxl[k]*czl[k]:0))/zl[k]-xl[k]-xl[k]*s/zl[k];}
        #pragma omp parallel for schedule(dynamic)
        for(int k=0;k<nb;k++){int n=bl[k].n;M D(n*n,0);for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h]){D[e.i*n+e.j]+=dy[h]*e.v/2;D[e.j*n+e.i]+=dy[h]*e.v/2;}dZ[k]=Rd[k];for(int i=0;i<n*n;i++)dZ[k][i]-=D[i];M T=mul(mul(X[k],D,n),Zi[k],n);dX[k]=TT[k];for(int i=0;i<n;i++)for(int j=0;j<n;j++)dX[k][i*n+j]+=(T[i*n+j]+T[j*n+i])/2;}
        ap=ad=1;for(int k=0;k<nl;k++){if(dxl[k]<0)ap=min(ap,-0.98*xl[k]/dxl[k]);if(dzl[k]<0)ad=min(ad,-0.98*zl[k]/dzl[k]);}
        auto step=[&](const vector<M>&A,const vector<M>&D,double a){for(int k=0;k<nb;k++){int n=bl[k].n;while(true){M T=A[k];for(int i=0;i<n*n;i++)T[i]+=a/0.98*D[k][i];if(chol(T,n))break;a*=0.9;if(a<1e-12)break;}}return a;};
        ap=step(X,dX,ap);ad=step(Z,dZ,ad);
      }
      for(int k=0;k<nl;k++){xl[k]+=ap*dxl[k];zl[k]+=ad*dzl[k];}for(int i=0;i<m;i++)y[i]+=ad*dy[i];
      for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++){X[k][i]+=ap*dX[k][i];Z[k][i]+=ad*dZ[k][i];}
      if(max(ap,ad)<1e-7)break;
    }
    tval=1-xl[nl-1]; V p(nH);double sp=0;for(int h=0;h<nH;h++){p[h]=-y[h];if(p[h]<0)p[h]=0;sp+=p[h];}for(auto&x:p)x/=sp;
    double ed=0;for(int h=0;h<nH;h++)ed+=p[h]*edens[h];
    // separation
    double worst=0;double mn=1e9;for(int c=0;c<nc;c++){double s=0;for(int h=0;h<nH;h++)s+=p[h]*cols[c][h];mn=min(mn,s);}
    vector<vector<int>> bb(cuts.size());V vv(cuts.size());
    
    #pragma omp parallel for schedule(dynamic)
    for(size_t ci=0;ci<cuts.size();ci++)vv[ci]=sep(ci,p,bb[ci]);
    int added=0;for(size_t ci=0;ci<cuts.size();ci++){worst=min(worst,vv[ci]-mn);if(vv[ci]<mn-1e-9)added+=addcut(ci,bb[ci]);}
    printf("round %d t=%.10f gap %.2e pinf %.1e dinf %.1e cols %d edens(m/N^2)=%.6f minc %.3e worstnew %.3e added %d\n",round,tval,mu*nt,pinf,dinf,nc,ed/2,mn,worst,added);fflush(stdout);
    bool last=added==0||round==rounds-1||worst>-1e-8;
    if(last){ for(int c=0;c<nc;c++)if(xl[c]>1e-5)printf("col %s w=%.6f\n",names[c].c_str(),xl[c]);
      printf("support:");for(int h=0;h<nH;h++)if(p[h]>1e-5){printf(" %.5f(",p[h]);for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)if(Hs[h].adj[i]>>j&1)printf("%d%d ",i,j);printf(")");}printf("\n");break;}
  }
  printf("RESULT f=%.8f 1/f=%.5f t=%.3e %s\n",f,1/f,tval,tval>1e-7?"CERTIFIED(numerically)":"not");
}
