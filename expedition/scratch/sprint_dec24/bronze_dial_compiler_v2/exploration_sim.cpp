// Structure search used before the freeze (training rows only). Kept for the record; not part of r4.sh.
#include <bits/stdc++.h>
#include <thread>
using namespace std;
struct I{char c;int st,wb,rb,mask,k;};
map<int,vector<I>> tapes;
struct Row{int k;char set;double T;string tag;const vector<I>*tp;};
vector<Row> R;
// params
enum{SG,SS,LS,LG,GG,EPS,DQ,PD,RR,DS,DL,NP};
const char*nm[]={"sigG","sigS","latS","latG","gapG","eps","wake","portDelay","rdrel","ldsExtraOcc","ldsExtraLat"};
string FREE; int RS=1,IT=1800; int DEPTH=64; int MODE=0;
double sim(const vector<I>&v,const double*p){
  double t=0,u=0,f=-1e9,t0=0; double rel[8]={0}; vector<double> g,fc; double last=0; deque<double> q;
  double tw=0;
  for(auto&i:v){
    double a=t;
    for(int b=0;b<6;b++) if(i.mask>>b&1) a=max(a,rel[b]);
    if(i.c=='Q'){ int j=(int)g.size()-i.k-1; if(j>=0) a=max(a,g[j]+p[DQ]); }
    if(i.c=='G'||i.c=='S'||i.c=='C'){
      if((int)q.size()>=DEPTH){ a=max(a,q.front()); q.pop_front(); }
    }
    if(i.c=='G'){ double s=max(a+p[EPS],u); u=s+p[SG]; q.push_back(s); if(i.rb<6) rel[i.rb]=max(rel[i.rb],u+p[RR]);
      f=max(u+p[LG],f+p[GG]); last=f; fc.push_back(f); }
    else if(i.c=='S'){ double s=max(a+p[EPS],u); double xs=0,xl=0;
      if(MODE&2){ auto it=upper_bound(fc.begin(),fc.end(),s); if(it!=fc.end() && *it-p[GG]<=s){ xs=p[DS]; xl=p[DL]; } }
      u=s+p[SS]+xs; q.push_back(s); double e=u+p[LS]+xl; if(i.wb<6) rel[i.wb]=max(rel[i.wb],e);
      if(MODE&1){ if(f>s) f+=p[PD]; }
      if(MODE&2){ } }
    else if(i.c=='C'){ double s=max(a+p[EPS],u); q.push_back(s); g.push_back(last); 
      if(MODE&1){} }
    if(i.c=='B') t0=a;
    if(i.c=='E') return a-t0;
    t=a+max(i.st,1);
  }
  return -1;
}
double loss(const double*p,char set){ double s=0;int n=0; for(auto&r:R) if(r.set==set||set=='*'){ double e=(sim(*r.tp,p)-r.T)/r.T; s+=fabs(e)+20*e*e;n++;} return s/n; }
int main(int c,char**a){
  MODE=atoi(a[1]); DEPTH=atoi(a[2]); char set=a[3][0]; if(c>5) IT=atoi(a[5]); if(c>6) RS=atoi(a[6]); if(c>7) FREE=a[7]; int show=atoi(a[4]);
  {ifstream f("tapes_main.txt"); string l; while(getline(f,l)){ stringstream s(l); int k; s>>k; string w; auto&v=tapes[k]; while(s>>w){ I i{}; for(auto&ch:w) if(ch=='.') ch=' '; stringstream z(w); z>>i.c>>i.st>>i.wb>>i.rb>>i.mask; if(!(z>>i.k)) i.k=0; v.push_back(i);} }}
  {ifstream f("dev.txt"); string l; while(getline(f,l)){ stringstream s(l); Row r; string n,b,o,w; s>>r.k>>r.set>>r.T>>n>>b>>o>>w; r.tag=n+" "+b+" "+o+" "+w; if(show!=2&&r.set=='D'&&w.substr(0,2)!="44") if(set=='*') r.set='X'; r.tp=&tapes[r.k]; R.push_back(r);} }
  int nt=14; vector<vector<double>> best(nt); vector<double> bl(nt,1e9); vector<thread> th;
  for(int z=0;z<nt;z++) th.emplace_back([&,z]{ mt19937 g(z+1); auto U=[&](double l,double h){return uniform_real_distribution<>(l,h)(g);};
    for(int rs=0;rs<RS;rs++){ vector<double> p={U(2,20),U(1,16),U(10,40),U(150,300),U(10,20),U(0,10),U(0,20),U(0,4),U(0,10),U(0,8),U(0,20)};
      if(!(MODE&1)) p[PD]=0; if(!(MODE&2)) p[DS]=p[DL]=0; if(FREE.size()) for(int d=0;d<NP;d++) if(FREE.find(char('0'+d))==string::npos) p[d]=0; double L=loss(p.data(),set); vector<double> st={4,4,8,40,3,4,8,2,4,4,8}; 
      for(int it=0;it<IT;it++){ auto q=p; int n=1+(g()%3); double sc=pow(10,U(-3,0)); for(int j=0;j<n;j++){int d=g()%NP; if(d==PD&&!(MODE&1)) continue; if((d==DS||d==DL)&&!(MODE&2)) continue; if(FREE.size()&&FREE.find(char('0'+d))==string::npos) continue; q[d]=max(0.0,q[d]+st[d]*sc*normal_distribution<>()(g));}
        double M=loss(q.data(),set); if(M<L){L=M;p=q;} }
      if(L<bl[z]){bl[z]=L;best[z]=p;} } });
  for(auto&t:th) t.join();
  int b=min_element(bl.begin(),bl.end())-bl.begin(); auto p=best[b];
  printf("MODE %d DEPTH %d loss %.5f  spread:",MODE,DEPTH,bl[b]); {auto s=bl; sort(s.begin(),s.end()); for(int i=0;i<4;i++) printf(" %.5f",s[i]);} puts("");
  for(int i=0;i<NP;i++) printf("%s=%.3f ",nm[i],p[i]); puts("");
  for(char s:{'F','D','X'}){ vector<double> e; for(auto&r:R) if(r.set==s) e.push_back(100*fabs(sim(*r.tp,p.data())/r.T-1)); if(e.empty()) continue; sort(e.begin(),e.end()); printf("%c n=%zu median %.3f%% p90 %.3f%% max %.3f%%\n",s,e.size(),e[e.size()/2],e[e.size()*9/10],e.back()); }
  if(show) for(auto&r:R) if(r.set=='F'||(show==2)) printf("  %c %-22s %6.0f %8.1f %+.2f%%\n",r.set,r.tag.c_str(),r.T,sim(*r.tp,p.data()),100*(sim(*r.tp,p.data())/r.T-1));
}
