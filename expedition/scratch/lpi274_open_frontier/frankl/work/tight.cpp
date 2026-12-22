// Exhaustive: all union-closed F, {} in F, U in F, nonempty sizes >= kmin, every element in <= |F|/2 sets.
#include "fc.hpp"
int m,N,kmin;vector<vector<uint16_t>>ptab;
struct Stt{BS I,X;};
struct Run{ // node test: exists w with all F in state having cost>0 ? 
 Solver S;Run():S(m,{}){S.strong=4;}
 // returns true if excluded
 bool excluded(const BS&I,const BS&X,vector<vector<ll>>&pool,vector<BS>&fams){
  vector<vector<ll>>a;vector<BS>loc;for(size_t i=0;i<fams.size();i++){const BS&F=fams[i];if(!(I.minus(F)).any()&&!(F&X).any()){a.push_back(pool[i]);loc.push_back(F);}}
  if(a.empty()){a.push_back(vec(I,m));fams.push_back(I);pool.push_back(a[0]);}
  while(true){LPRes L=game(a,m);if(L.t<=0)return false;
   mpz_class d=1;for(auto&x:L.w)d=lcm(d,x.get_den());ll W=0;vector<ll>w(m);for(int i=0;i<m;i++){mpq_class y=L.w[i]*d;w[i]=y.get_num().get_si();W+=w[i];}
   for(int s=0;s<N;s++){S.c[s]=-W;for(int i=0;i<m;i++)if(s>>i&1)S.c[s]+=2*w[i];}
   S.best=1;S.deep=false;vector<int>H;Ev0(I,X);if(S.best>=1)return true;
   auto v=vec(S.bestA,m);a.push_back(v);pool.push_back(v);fams.push_back(S.bestA);}
 }
 void Ev0(const BS&I,const BS&X){auto e=S.eval(I,I,X);S.rec(I,I,X,e,{});}
};
BS closeAll(vector<int>g){BS R;R.set(0);for(int s:g)R=addgen(R,s);return R;}
ll nodesE=0;
void enumr(Run&R,const BS&I,const BS&X,vector<vector<ll>>&pool,vector<BS>&fams,vector<BS>&out,bool top){
 if((I&X).any())return;nodesE++;
 int und=0;for(int s=0;s<N;s++)if(!I.get(s)&&!X.get(s))und++;
 if(!und){auto v=vec(I,m);for(ll x:v)if(x>0)return;out.push_back(I);return;}
 if(R.excluded(I,X,pool,fams))return;
 // branch: undecided smallest set by size
 int b=-1,bs=99;for(int s=0;s<N;s++)if(!I.get(s)&&!X.get(s)){int p=__builtin_popcount(s);if(p<bs){bs=p;b=s;}}
 BS I2=addgen(I,b);enumr(R,I2,X,pool,fams,out,false);BS X2=X;X2.set(b);enumr(R,I,X2,pool,fams,out,false);}
BS img(const BS&F,const vector<uint16_t>&t){BS B;FORB(s,F)B.set(t[s]);return B;}
BS canonF(const BS&F){BS b;bool h=false;for(auto&t:ptab){BS x=img(F,t);if(!h||x<b){b=x;h=true;}}return b;}
int main(int c,char**v){m=atoi(v[1]);kmin=atoi(v[2]);N=1<<m;vector<int>p(m);iota(p.begin(),p.end(),0);
 do{vector<uint16_t>t(N);for(int s=0;s<N;s++)t[s]=permset(s,p.data(),m);ptab.push_back(t);}while(next_permutation(p.begin(),p.end()));
 BS X0;for(int s=1;s<N;s++)if(__builtin_popcount(s)<kmin)X0.set(s);
 vector<int>ks;for(int s=0;s<N;s++)if(__builtin_popcount(s)==kmin)ks.push_back(s);
 // levelwise over kmin-set families T (as bitset of subsets)
 vector<BS>cur;cur.push_back(BS());set<BS>tight;
 for(int lev=0;!cur.empty();lev++){
  vector<char>surv(cur.size());vector<vector<BS>>outs(cur.size());vector<ll>ne(cur.size());
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t q=0;q<cur.size();q++){Run R;vector<int>g;FORB(s,cur[q])g.push_back(s);g.push_back(N-1);BS I=closeAll(g);
   vector<vector<ll>>pool;vector<BS>fams;
   surv[q]=!R.excluded(I,X0,pool,fams);
   if(surv[q]){BS X=X0;for(int s:ks)if(!cur[q].get(s))X.set(s);enumr(R,I,X,pool,fams,outs[q],true);}}
  int ns=0;set<BS>nx;for(size_t q=0;q<cur.size();q++)if(surv[q]){ns++;for(auto&F:outs[q])tight.insert(canonF(F));
    for(int s:ks)if(!cur[q].get(s)){BS T=cur[q];T.set(s);nx.insert(T);}}
  set<BS>cn;for(auto&T:nx)cn.insert(canonF(T));
  printf("level %d: classes %zu surviving %d tight-so-far %zu\n",lev,cur.size(),ns,tight.size());fflush(stdout);
  cur.assign(cn.begin(),cn.end());}
 for(auto&F:tight){printf("TIGHT n=%d |F|=%d:",m,F.cnt());FORB(s,F){printf(" ");if(!s)printf("0");for(int i=0;i<m;i++)if(s>>i&1)printf("%d",i+1);}puts("");}
}
