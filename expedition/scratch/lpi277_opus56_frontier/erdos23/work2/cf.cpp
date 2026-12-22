// Search tool: coloured flag SDP (floating point; discovery only).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef vector<double> V; typedef long long ll; typedef vector<double> M;
// colours: 0=O 1=E 2=A (3=T)
static int K,NC; static bool badt[4][4][4];
struct G{int n; signed char a[8][8];};
static ll lab(const G&g,const int*p,int k){ll c=0;for(int j=1;j<k;j++)for(int i=0;i<j;i++)c=c*4+g.a[p[i]][p[j]];return c;}
static ll canon(const G&g){int n=g.n;vector<int>p(n);iota(p.begin(),p.end(),0);vector<array<int,3>>k(n);
  auto deg=[&](int v){int c[4]={0};for(int u=0;u<n;u++)if(u!=v)c[(int)g.a[v][u]]++;return c[1]*64+c[2]*8+c[3];};
  vector<int>d(n);for(int i=0;i<n;i++)d[i]=deg(i);
  for(int i=0;i<n;i++){int s=0,t=0;for(int u=0;u<n;u++)if(u!=i){if(g.a[i][u]==1)s+=d[u]*d[u]+7;if(g.a[i][u]==2)t+=d[u]*d[u]+3;}k[i]={d[i],s,t};}
  sort(p.begin(),p.end(),[&](int a,int b){return k[a]!=k[b]?k[a]<k[b]:a<b;});vector<array<int,3>>ks;for(int v:p)ks.push_back(k[v]);ll b=-1;
  function<void(int)>rec=[&](int i){if(i==n){b=max(b,lab(g,p.data(),n));return;}for(int j=i;j<n&&ks[j]==ks[i];j++){swap(p[i],p[j]);rec(i+1);swap(p[i],p[j]);}};
  rec(0);return b;}
static vector<G> gens(int n){vector<G>cur;G g{};g.n=1;cur.push_back(g);for(int m=1;m<n;m++){map<ll,G>s;int tot=1;for(int i=0;i<m;i++)tot*=NC;
  for(auto&h:cur)for(int c=0;c<tot;c++){int r[8],x=c;for(int i=0;i<m;i++){r[i]=x%NC;x/=NC;}bool ok=true;for(int i=0;i<m&&ok;i++)for(int j=0;j<i;j++)if(badt[(int)h.a[i][j]][r[i]][r[j]]){ok=false;break;}if(!ok)continue;
    G q=h;q.n=m+1;for(int i=0;i<m;i++)q.a[i][m]=q.a[m][i]=r[i];s.emplace(canon(q),q);}
  cur.clear();for(auto&x:s)cur.push_back(x.second);}return cur;}
struct Ent{int i,j;double v;};
struct Block{int n,s;ll type;vector<vector<Ent>>B;vector<ll>names;};
struct CutT{ll type;G g;vector<int>pats;map<int,int>id;int np;vector<vector<Ent>>W,P;V ind;vector<V>md;vector<vector<char>>pos;}; // W edge pairs ordered, P all pairs ordered
// states: colour c in {0,1/2,1}(kept in S), 3=H residual, 4=OUT ; beta 0,1/2,1
struct St{int c;int b;}; static vector<St> ST;
int main(int argc,char**argv){
  K=atoi(argv[1]);NC=atoi(argv[2]);double f=1/atof(argv[3]);int rounds=argc>4?atoi(argv[4]):10;double Bq=argc>5?atof(argv[5]):2.0/21;double xhi=argc>6?atof(argv[6]):-1;const char*dump=argc>7?argv[7]:0;
  auto fb=[&](int a,int b,int c){int p[3]={a,b,c};sort(p,p+3);do badt[p[0]][p[1]][p[2]]=true;while(next_permutation(p,p+3));};
  fb(1,1,1);fb(1,1,0);fb(1,2,2);if(NC==4){fb(1,1,3);fb(1,2,0);}
  auto Hs=gens(K);int nH=Hs.size();fprintf(stderr,"K=%d graphs %d\n",K,nH);
  int R=K-2;vector<int>idp(10);iota(idp.begin(),idp.end(),0);
  auto pats=[&](const G&t){vector<int>r;int tot=1;for(int i=0;i<t.n;i++)tot*=NC;for(int c=0;c<tot;c++){int q[8],x=c;for(int i=0;i<t.n;i++){q[i]=x%NC;x/=NC;}bool ok=true;for(int i=0;i<t.n&&ok;i++)for(int j=0;j<i;j++)if(badt[(int)t.a[i][j]][q[i]][q[j]]){ok=false;break;}if(ok)r.push_back(c);}return r;};
  vector<CutT>cuts;map<ll,int>cid;for(auto&t:gens(R)){CutT c;c.g=t;c.type=lab(t,idp.data(),R);c.pats=pats(t);c.np=c.pats.size();for(int i=0;i<c.np;i++)c.id[c.pats[i]]=i;c.W.resize(nH);c.P.resize(nH);c.ind.assign(nH,0);c.md.assign(nH,V(c.np,0));c.pos.assign(c.np,vector<char>(c.np,0));cid[c.type]=cuts.size();cuts.push_back(c);}
  map<ll,int>did;vector<G>t1=gens(K-1);for(auto&t:t1){int z=did.size();did[lab(t,idp.data(),K-1)]=z;}
  vector<V>dE(did.size()*(K-1),V(nH,0)),dA=dE,dI=dE;
  vector<Block>bl;map<pair<int,ll>,int>bid;vector<map<ll,int>>fid;
  for(int s=K-2;s>=0;s-=2){if(s==0){Block b;b.n=0;b.s=0;b.type=0;b.B.resize(nH);bid[{0,0}]=bl.size();bl.push_back(b);fid.push_back({});break;}for(auto&t:gens(s)){Block b;b.n=0;b.s=s;b.type=lab(t,idp.data(),s);b.B.resize(nH);bid[{s,b.type}]=bl.size();bl.push_back(b);fid.push_back({});}}
  double fact=1;for(int i=2;i<=K;i++)fact*=i;V edens(nH,0);
  auto pt=[&](const G&g,int x,const int*p){int c=0;for(int i=R-1;i>=0;i--)c=c*NC+g.a[x][p[i]];return c;};
  for(int h=0;h<nH;h++){auto&g=Hs[h];for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j&&g.a[i][j]==1)edens[h]+=1.0/(K*(K-1));
    vector<int>p(K);iota(p.begin(),p.end(),0);vector<map<pair<int,int>,double>>acc(bl.size());map<int,map<pair<int,int>,double>>aw,ap;
    do{ll c=lab(g,p.data(),R);auto it=cid.find(c);if(it!=cid.end()){auto&ct=cuts[it->second];ct.ind[h]+=1/fact;int x=p[R],y=p[R+1];int a=ct.id.at(pt(g,x,p.data())),b=ct.id.at(pt(g,y,p.data()));ct.md[h][a]+=1/fact;ap[it->second][{a,b}]+=1/fact;if(g.a[x][y]==1){aw[it->second][{a,b}]+=1/fact;ct.pos[a][b]=ct.pos[b][a]=1;}}
      auto jt=did.find(lab(g,p.data(),K-1));if(jt!=did.end())for(int r=0;r<K-1;r++){int ix=jt->second*(K-1)+r;dI[ix][h]+=1/fact;int q=g.a[p[r]][p[K-1]];if(q==1)dE[ix][h]+=1/fact;if(q==2)dA[ix][h]+=1/fact;}
      for(int s=K-2;s>=0;s-=2){auto bt=bid.find({s,lab(g,p.data(),s)});if(bt==bid.end())continue;int e=(K-s)/2;bool srt=true;for(int i=1;i<e;i++)if(p[s+i]<p[s+i-1]||p[s+e+i]<p[s+e+i-1])srt=false;if(!srt)continue;
        ll F[2];for(int z=0;z<2;z++){vector<int>q(p.begin(),p.begin()+s),r(p.begin()+s+z*e,p.begin()+s+(z+1)*e);ll best=-1;do{auto qq=q;qq.insert(qq.end(),r.begin(),r.end());best=max(best,lab(g,qq.data(),s+e));}while(next_permutation(r.begin(),r.end()));F[z]=best;}
        int b=bt->second,id[2];for(int z=0;z<2;z++){auto ft=fid[b].find(F[z]);if(ft==fid[b].end()){id[z]=fid[b].size();fid[b][F[z]]=id[z];bl[b].n++;bl[b].names.push_back(F[z]);}else id[z]=ft->second;}
        double w=1;for(int i=2;i<=e;i++)w*=i;w=w*w/fact;acc[b][{id[0],id[1]}]+=w;}
    }while(next_permutation(p.begin(),p.end()));
    for(size_t b=0;b<bl.size();b++)for(auto&x:acc[b])bl[b].B[h].push_back({x.first.first,x.first.second,x.second});
    for(auto&z:aw)for(auto&x:z.second)cuts[z.first].W[h].push_back({x.first.first,x.first.second,x.second});for(auto&z:ap)for(auto&x:z.second)cuts[z.first].P[h].push_back({x.first.first,x.first.second,x.second});}
  int nb=bl.size();{map<pair<int,int>,int>q;for(auto&b:bl)q[{b.s,b.n}]++;for(auto&x:q)fprintf(stderr,"[%d:%d x%d]",x.first.first,x.first.second,x.second);fprintf(stderr,"\n");}
  // states
  for(int c=0;c<5;c++)for(int b=0;b<(c==4?1:3);b++)ST.push_back({c,b});if(getenv("PLAIN")){ST.clear();for(int c=0;c<4;c++)ST.push_back({c,1});}int nS=ST.size();
  // ordered-edge cost (each ordered edge weight counts 1/2 of unordered): value of unordered mono mass; pair value on edge (w) and all pairs(P)
  // constraint: sum_edges cost + J(H) - M*2*sum beta mu >=0. kind0: J<=f h^2 ; kind1: J<=Bq(h^2/2-2e_H), e_H unordered.
  static const double cv[3]={0,.5,1};
  auto ecost=[&](int s,int t,int kind)->double{int a=ST[s].c,b=ST[t].c;if(a==4&&b==4)return 0;if(a==4||b==4)return .25;if(a==3&&b==3)return kind?-Bq:0;if(a==3||b==3)return .25;double x=cv[a],y=cv[b];return .5*(x*y+(1-x)*(1-y));};
  auto pcost=[&](int s,int t,int kind)->double{if(ST[s].c==3&&ST[t].c==3)return kind?Bq/2:f;return 0;};
  auto lin=[&](int s){return -f*ST[s].b;}; // -2f*beta, beta=b/2
  vector<V>cols;vector<string>names;set<string>have;
  auto addcut=[&](int ci,int kind,const vector<int>&c)->bool{string nm="cut "+to_string(cuts[ci].type)+" "+to_string(kind)+" ";for(int x:c)nm+=char('a'+x);if(have.count(nm))return false;have.insert(nm);auto&ct=cuts[ci];V a(nH);
    for(int h=0;h<nH;h++){double s=0;for(auto&w:ct.W[h])s+=w.v*ecost(c[w.i],c[w.j],kind);for(auto&w:ct.P[h])s+=w.v*pcost(c[w.i],c[w.j],kind);for(int i=0;i<ct.np;i++)s+=lin(c[i])*ct.md[h][i];a[h]=s;}cols.push_back(a);names.push_back(nm);return true;};
  int sc=0;const bool PL=getenv("PLAIN")!=0;const double TM=getenv("TMAX")?atof(getenv("TMAX")):-1;
  auto sep=[&](int ci,int kind,const V&p,vector<int>&best,int seed,int tries)->double{auto&ct=cuts[ci];mt19937 rng(seed);int n=ct.np;vector<V>W(n,V(n,0)),P=W;V md(n,0);for(int h=0;h<nH;h++)if(p[h]>0){for(int i=0;i<n;i++)md[i]+=p[h]*ct.md[h][i];for(auto&w:ct.W[h]){W[w.i][w.j]+=p[h]*w.v/2;W[w.j][w.i]+=p[h]*w.v/2;}for(auto&w:ct.P[h]){P[w.i][w.j]+=p[h]*w.v/2;P[w.j][w.i]+=p[h]*w.v/2;}}
    vector<V>EC(nS,V(nS)),PC=EC;for(int a=0;a<nS;a++)for(int b=0;b<nS;b++){EC[a][b]=ecost(a,b,kind);PC[a][b]=pcost(a,b,kind);}
    double bv=1e9;for(int tr=0;tr<tries;tr++){vector<int>c(n);int mode=tr%4;for(int i=0;i<n;i++){if(PL)c[i]=mode==0?2*(rng()%2):mode==1?(rng()%5?2*(rng()%2):3):rng()%nS;else if(mode==0)c[i]=3*(rng()%3)+1;else if(mode==1)c[i]=3*(rng()%4)+1;else if(mode==2)c[i]=rng()%2?6*(rng()%2)+1:9+rng()%3;else c[i]=rng()%nS;}
      for(int i=0;i<n;i++)for(int j=0;j<=i;j++)if(!PL&&ct.pos[i][j]){while(ST[c[i]].b+ST[c[j]].b>2){c[i]--;}}
      for(int it=0;it<300;it++){bool ch=false;for(int ii=0;ii<n;ii++){int i=it%2?ii:rng()%n;int bm=ct.pos[i][i]?1:2;for(int j=0;j<n;j++)if(j!=i&&ct.pos[i][j])bm=min(bm,2-ST[c[j]].b);double bq=1e9,cur=0;int bx=c[i];
          for(int z=0;z<nS;z++){if(ST[z].b>bm)continue;double v=W[i][i]*EC[z][z]+P[i][i]*PC[z][z]+lin(z)*md[i];for(int j=0;j<n;j++)if(j!=i)v+=2*(W[i][j]*EC[z][c[j]]+P[i][j]*PC[z][c[j]]);if(z==c[i])cur=v;if(v<bq-1e-14){bq=v;bx=z;}}
          if(bq<cur-1e-12){c[i]=bx;ch=true;}}if(!ch&&it%2)break;}
      double v=0;for(int i=0;i<n;i++){v+=lin(c[i])*md[i];for(int j=0;j<n;j++)v+=W[i][j]*EC[c[i]][c[j]]+P[i][j]*PC[c[i]][c[j]];}
      if(v<bv-1e-13){bv=v;best=c;}}return bv;};
  if(!PL)for(size_t i=0;i<dE.size();i++)for(int z=0;z<2;z++){V a(nH);bool nz=false;for(int h=0;h<nH;h++){a[h]=(z?dA:dE)[i][h]-4*f*dI[i][h];if(dI[i][h]>0)nz=true;}if(nz&&!have.count([&]{string s;for(double x:a)s+=to_string(x)+",";return s;}())){string s;for(double x:a)s+=to_string(x)+",";have.insert(s);cols.push_back(a);names.push_back(string(z?"degA ":"degE ")+to_string(i));}}
  if(TM>=0){V a(nH);for(int h=0;h<nH;h++){auto&g=Hs[h];double s=0,c=0;vector<int>p(K);iota(p.begin(),p.end(),0);do{c++;if(g.a[p[0]][p[1]]==1&&g.a[p[1]][p[2]]==1&&g.a[p[2]][p[3]]==1&&g.a[p[3]][p[4]]==1&&g.a[p[4]][p[0]]==1)s++;}while(next_permutation(p.begin(),p.end()));a[h]=(TM-s/c);}cols.push_back(a);names.push_back("T");}
  if(xhi>=0)for(size_t ci=0;ci<cuts.size();ci++){V a(nH);for(int h=0;h<nH;h++){double s=0;for(auto&w:cuts[ci].W[h])s-=w.v;a[h]=s+xhi*cuts[ci].ind[h];}cols.push_back(a);names.push_back("xhi "+to_string(ci));}
  size_t nfix=cols.size();mt19937 rng(1);
  for(int r=0;r<4;r++){V p(nH);for(auto&x:p)x=r?-log((rng()%100000+1)/100001.0)/nH:1.0/nH;for(size_t ci=0;ci<cuts.size();ci++)for(int k=PL;k<2;k++){vector<int>b;sep(ci,k,p,b,++sc,16);addcut(ci,k,b);}}
  double tval=0;V p(nH);vector<M>Zs;V lam;
  for(int round=0;round<rounds;round++){
    int m=nH+1,nc=cols.size(),nl=nc+nH+1;
    // dual standard form: min x_t ; for each H: sum lam_c c_H + <Q,B_H> + s_H - x_t = -1 ; sum lam = 1.  t=1-x_t = -max_H(...)
    vector<V>L(m,V(nl,0));for(int h=0;h<nH;h++){for(int c=0;c<nc;c++)L[h][c]=cols[c][h]*100;L[h][nc+h]=1;L[h][nl-1]=-1;}for(int c=0;c<nc;c++)L[nH][c]=1;V b(m,-1);b[nH]=1;V cl(nl,0);cl[nl-1]=1;double nt=nl;for(auto&x:bl)nt+=x.n;
    auto mul=[&](const M&A,const M&B,int n){M C(n*n,0);for(int i=0;i<n;i++)for(int k=0;k<n;k++){double a=A[i*n+k];if(a!=0){const double*q=&B[k*n];double*r=&C[i*n];for(int j=0;j<n;j++)r[j]+=a*q[j];}}return C;};
    auto chol=[&](M&A,int n,bool par=false)->bool{for(int j=0;j<n;j++){double d=A[j*n+j];for(int k=0;k<j;k++)d-=A[j*n+k]*A[j*n+k];if(!(d>0))return false;d=sqrt(d);A[j*n+j]=d;
        #pragma omp parallel for if(par&&n-j>64) schedule(static)
        for(int i=j+1;i<n;i++){double s=A[i*n+j];const double*x=&A[i*n],*q=&A[j*n];double u=0;
          #pragma omp simd reduction(+:u)
          for(int k=0;k<j;k++)u+=x[k]*q[k];A[i*n+j]=(s-u)/d;}for(int i=0;i<j;i++)A[i*n+j]=0;}return true;};
    auto inv=[&](const M&A,int n){M Lc=A;chol(Lc,n);M I(n*n,0);for(int c=0;c<n;c++){V x(n,0);for(int i=c;i<n;i++){double s=i==c;for(int k=c;k<i;k++)s-=Lc[i*n+k]*x[k];x[i]=s/Lc[i*n+i];}for(int i=n-1;i>=0;i--){double s=x[i];for(int k=i+1;k<n;k++)s-=Lc[k*n+i]*x[k];x[i]=s/Lc[i*n+i];}for(int i=0;i<n;i++)I[i*n+c]=x[i];}return I;};
    vector<M>X(nb),Z(nb);for(int k=0;k<nb;k++){int n=bl[k].n;X[k].assign(n*n,0);Z[k]=X[k];for(int i=0;i<n;i++)X[k][i*n+i]=Z[k][i*n+i]=1;}V xl(nl,1),zl(nl,1),y(m,0);double pinf=0,dinf=0,mu=0;
    for(int it=0;it<100;it++){V rp(m);for(int i=0;i<m;i++){double s=b[i];for(int k=0;k<nl;k++)s-=L[i][k]*xl[k];rp[i]=s;}for(int k=0;k<nb;k++)for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h])rp[h]-=e.v*X[k][e.i*bl[k].n+e.j];
      V rl(nl);for(int k=0;k<nl;k++)rl[k]=cl[k]-zl[k];for(int i=0;i<m;i++)for(int k=0;k<nl;k++)rl[k]-=y[i]*L[i][k];
      vector<M>Rd(nb);for(int k=0;k<nb;k++){int n=bl[k].n;Rd[k].assign(n*n,0);for(int i=0;i<n*n;i++)Rd[k][i]=-Z[k][i];for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h]){Rd[k][e.i*n+e.j]-=y[h]*e.v/2;Rd[k][e.j*n+e.i]-=y[h]*e.v/2;}}
      mu=0;for(int k=0;k<nl;k++)mu+=xl[k]*zl[k];for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mu+=X[k][i]*Z[k][i];mu/=nt;pinf=0;for(double v:rp)pinf=max(pinf,fabs(v));dinf=0;for(double v:rl)dinf=max(dinf,fabs(v));for(auto&r:Rd)for(double v:r)dinf=max(dinf,fabs(v));
      if(getenv("VB"))fprintf(stderr,"%d mu %.2e p %.1e d %.1e t %.8f\n",it,mu,pinf,dinf,1-xl[nl-1]);
      if(mu<1e-11&&pinf<1e-9&&dinf<1e-9)break;
      vector<M>Zi(nb);
      #pragma omp parallel for schedule(dynamic)
      for(int k=0;k<nb;k++)Zi[k]=inv(Z[k],bl[k].n);
      M Sc(m*m,0);
      #pragma omp parallel for schedule(dynamic)
      for(int i=0;i<m;i++){V w(nl);for(int k=0;k<nl;k++)w[k]=L[i][k]*xl[k]/zl[k];for(int j=0;j<=i;j++){double s=0;const double*q=L[j].data();
          #pragma omp simd reduction(+:s)
          for(int k=0;k<nc;k++)s+=w[k]*q[k];if(i==j&&i<nH)s+=w[nc+i];s+=w[nl-1]*q[nl-1];Sc[i*m+j]+=s;}
        if(i<nH)for(int k=0;k<nb;k++){int n=bl[k].n;if(bl[k].B[i].empty())continue;map<int,V>T;for(auto&e:bl[k].B[i]){double v=e.v/2;auto&r1=T[e.i];if(r1.empty())r1.assign(n,0);for(int c=0;c<n;c++)r1[c]+=v*Zi[k][e.j*n+c];auto&r2=T[e.j];if(r2.empty())r2.assign(n,0);for(int c=0;c<n;c++)r2[c]+=v*Zi[k][e.i*n+c];}
          M U(n*n,0);for(int a=0;a<n;a++)for(auto&r:T){double x=X[k][a*n+r.first];double*u=&U[a*n];const double*t=r.second.data();for(int c=0;c<n;c++)u[c]+=x*t[c];}
          for(int j=0;j<=i;j++){double s=0;for(auto&e:bl[k].B[j])s+=e.v*(U[e.i*n+e.j]+U[e.j*n+e.i])/2;Sc[i*m+j]+=s;}}}
      for(int i=0;i<m;i++)Sc[i*m+i]*=1+1e-13;if(!chol(Sc,m,true)){fprintf(stderr,"schur fail it %d mu %g\n",it,mu);break;}
      vector<M>dX(nb),dZ(nb),cX(nb),cZ(nb);V dxl(nl),dzl(nl),dy(m),cxl(nl,0),czl(nl,0);double ap=1,ad=1;
      for(int ph=0;ph<2;ph++){double sig=0;if(ph==1){double mm=0;for(int k=0;k<nl;k++)mm+=(xl[k]+ap*dxl[k])*(zl[k]+ad*dzl[k]);for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mm+=(X[k][i]+ap*dX[k][i])*(Z[k][i]+ad*dZ[k][i]);mm/=nt;sig=pow(max(mm,0.0)/mu,2);if(sig>1)sig=1;if(min(ap,ad)<0.2)sig=max(sig,0.3);cX=dX;cZ=dZ;cxl=dxl;czl=dzl;}
        V rhs=rp,tl(nl);for(int k=0;k<nl;k++)tl[k]=(sig*mu-(ph?cxl[k]*czl[k]:0))/zl[k]-xl[k]-xl[k]*rl[k]/zl[k];for(int i=0;i<m;i++)for(int k=0;k<nl;k++)rhs[i]-=L[i][k]*tl[k];
        vector<M>TT(nb);
        #pragma omp parallel for schedule(dynamic)
        for(int k=0;k<nb;k++){int n=bl[k].n;M Q=mul(X[k],Rd[k],n);if(ph){M q2=mul(cX[k],cZ[k],n);for(int i=0;i<n*n;i++)Q[i]+=q2[i];}M T=mul(Q,Zi[k],n);M W(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)W[i*n+j]=sig*mu*Zi[k][i*n+j]-X[k][i*n+j]-(T[i*n+j]+T[j*n+i])/2;TT[k]=W;}
        for(int k=0;k<nb;k++){int n=bl[k].n;for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h])rhs[h]-=e.v*TT[k][e.i*n+e.j];}
        for(int i=0;i<m;i++){double s=rhs[i];for(int k=0;k<i;k++)s-=Sc[i*m+k]*dy[k];dy[i]=s/Sc[i*m+i];}for(int i=m-1;i>=0;i--){double s=dy[i];for(int k=i+1;k<m;k++)s-=Sc[k*m+i]*dy[k];dy[i]=s/Sc[i*m+i];}
        dzl=rl;for(int i=0;i<m;i++)for(int k=0;k<nl;k++)dzl[k]-=dy[i]*L[i][k];for(int k=0;k<nl;k++)dxl[k]=(sig*mu-(ph?cxl[k]*czl[k]:0))/zl[k]-xl[k]-xl[k]*dzl[k]/zl[k];
        #pragma omp parallel for schedule(dynamic)
        for(int k=0;k<nb;k++){int n=bl[k].n;M D(n*n,0);for(int h=0;h<nH;h++)for(auto&e:bl[k].B[h]){D[e.i*n+e.j]+=dy[h]*e.v/2;D[e.j*n+e.i]+=dy[h]*e.v/2;}dZ[k]=Rd[k];for(int i=0;i<n*n;i++)dZ[k][i]-=D[i];M T=mul(mul(X[k],D,n),Zi[k],n);dX[k]=TT[k];for(int i=0;i<n;i++)for(int j=0;j<n;j++)dX[k][i*n+j]+=(T[i*n+j]+T[j*n+i])/2;}
        ap=ad=1;for(int k=0;k<nl;k++){if(dxl[k]<0)ap=min(ap,-0.97*xl[k]/dxl[k]);if(dzl[k]<0)ad=min(ad,-0.97*zl[k]/dzl[k]);}
        auto step=[&](const vector<M>&A,const vector<M>&D,double a){for(int k=0;k<nb;k++){int n=bl[k].n;while(true){M T=A[k];for(int i=0;i<n*n;i++)T[i]+=a/0.97*D[k][i];if(chol(T,n))break;a*=0.9;if(a<1e-12)break;}}return a;};ap=step(X,dX,ap);ad=step(Z,dZ,ad);}
      for(int k=0;k<nl;k++){xl[k]+=ap*dxl[k];zl[k]+=ad*dzl[k];}for(int i=0;i<m;i++)y[i]+=ad*dy[i];for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++){X[k][i]+=ap*dX[k][i];Z[k][i]+=ad*dZ[k][i];}
      if(max(ap,ad)<1e-7)break;}
    tval=1-xl[nl-1];double sp=0;for(int h=0;h<nH;h++){p[h]=max(0.0,-y[h]);sp+=p[h];}for(auto&x:p)x/=sp;double ed=0;for(int h=0;h<nH;h++)ed+=p[h]*edens[h];Zs=X;lam=xl;
    double mn=1e9;for(int c=0;c<nc;c++){double s=0;for(int h=0;h<nH;h++)s+=p[h]*cols[c][h];mn=min(mn,s);}
    int nq=2*cuts.size();vector<vector<int>>bb(nq);V vv(nq);int base=sc;sc+=nq;
    #pragma omp parallel for schedule(dynamic)
    for(int q=0;q<nq;q++)if(PL&&q%2==0)vv[q]=1e9;else vv[q]=sep(q/2,q%2,p,bb[q],base+q,400);
    int added=0;double worst=0;for(int q=0;q<nq;q++){worst=min(worst,vv[q]-mn);if(vv[q]<mn-1e-8)added+=addcut(q/2,q%2,bb[q]);}
    printf("round %d t=%.4e gap %.1e pinf %.1e dinf %.1e cols %d x=%.5f min %.2e new %.2e added %d\n",round,tval,mu*nt,pinf,dinf,nc,ed,mn,worst,added);fflush(stdout);
    if(!added||round==rounds-1||tval>1e-6){
      vector<pair<double,int>>o;for(int c=0;c<nc;c++)if(xl[c]>1e-4)o.push_back({xl[c],c});sort(o.rbegin(),o.rend());if(getenv("SHOW")){for(size_t i=0;i<o.size()&&i<60;i++)printf("  %.5f %s\n",o[i].first,names[o[i].second].c_str());
        vector<pair<double,int>>q;for(int h=0;h<nH;h++)if(p[h]>1e-5)q.push_back({p[h],h});sort(q.rbegin(),q.rend());for(size_t i=0;i<q.size()&&i<40;i++){printf("  p %.5f ",q[i].first);auto&g=Hs[q[i].second];for(int a=0;a<K;a++)for(int b2=a+1;b2<K;b2++)if(g.a[a][b2]==1)printf("%d%d ",a,b2);printf("| A ");for(int a=0;a<K;a++)for(int b2=a+1;b2<K;b2++)if(g.a[a][b2]==2)printf("%d%d ",a,b2);printf("\n");}}
      break;}
  }
  printf("RESULT 1/f=%.4f t=%.3e %s\n",1/f,tval,tval>1e-7?"CERT":"not");
}
