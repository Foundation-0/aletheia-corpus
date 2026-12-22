// min over union-closed F on [m], no empty set, all sizes>=k, U in F, of max_i count_i/|F| (exact)
#include "fc.hpp"
int m,N,kmin;ll P,Q;BS bestF;ll nodesE=0;
vector<ll> vv(const BS&A){vector<ll>r(m,-P*(ll)A.cnt());FORB(t,A)for(int i=0;i<m;i++)if(t>>i&1)r[i]+=Q;return r;}
void upd(const BS&F){ll n=F.cnt(),mx=0;for(int i=0;i<m;i++){ll c=0;FORB(t,F)c+=t>>i&1;mx=max(mx,c);}
 if(mx*Q<P*n){ll g=__gcd(mx,n);P=mx/g;Q=n/g;bestF=F;printf("  better %lld/%lld (|F|=%lld max=%lld)\n",P,Q,n,mx);fflush(stdout);}}
Solver*S;vector<BS>fams;
bool excluded(const BS&I,const BS&X){vector<vector<ll>>a;for(auto&F:fams)if(!I.minus(F).any()&&!(F&X).any())a.push_back(vv(F));
 if(a.empty()){upd(I);fams.push_back(I);a.push_back(vv(I));}
 while(true){LPRes L=game(a,m);if(L.t<0)return false;mpz_class d=1;for(auto&x:L.w)d=lcm(d,x.get_den());ll W=0;vector<ll>w(m);for(int i=0;i<m;i++){mpq_class y=L.w[i]*d;w[i]=y.get_num().get_si();W+=w[i];}
  for(int s=0;s<N;s++){S->c[s]=-W*P;for(int i=0;i<m;i++)if(s>>i&1)S->c[s]+=Q*w[i];}
  S->best=0;S->deep=false;auto e=S->eval(I,addgen(I,0)|I,X);BS K=I;K.set(0);e=S->eval(I,K,X);S->rec(I,K,X,e,{});if(S->best>=0)return true;
  ll op=P,oq=Q;upd(S->bestA);fams.push_back(S->bestA);if(op!=P||oq!=Q){a.clear();for(auto&F:fams)if(!I.minus(F).any()&&!(F&X).any())a.push_back(vv(F));}else a.push_back(vv(S->bestA));}}
void go(const BS&I,const BS&X){if((I&X).any())return;nodesE++;int b=-1,bs=99;for(int s=0;s<N;s++)if(!I.get(s)&&!X.get(s)){int p=__builtin_popcount(s);if(p<bs){bs=p;b=s;}}
 if(b<0){upd(I);return;}if(excluded(I,X))return;BS I2=addgen(I,b);I2.set(b);go(I2,X);BS X2=X;X2.set(b);go(I,X2);}
int main(int c,char**v){m=atoi(v[1]);kmin=atoi(v[2]);N=1<<m;Solver s(m,{});S=&s;s.strong=5;P=Q=1;BS I,X,A;I.set(N-1);X.set(0);for(int t=1;t<N;t++)if(__builtin_popcount(t)<kmin)X.set(t);else A.set(t);
 upd(A);fams.push_back(A);go(I,X);printf("OPT n=%d k=%d: %lld/%lld |F|=%d nodes %lld oracle %lld :",m,kmin,P,Q,bestF.cnt(),nodesE,s.nodes);if(bestF.cnt()<45)FORB(t,bestF){printf(" ");for(int i=0;i<m;i++)if(t>>i&1)printf("%d",i+1);}puts("");}
