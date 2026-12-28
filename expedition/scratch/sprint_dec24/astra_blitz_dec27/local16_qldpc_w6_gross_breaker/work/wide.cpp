#include <cstring>
#include "css.hpp"
#include <set>
#include <sstream>
using Arr=vector<int>;
struct Edge{int r,c;Arr coef;};
int main(int argc,char**argv){
 if(argc<6)return 1;
 int C,X,Z,E,F;ifstream in(argv[1]);in>>C>>X>>Z>>E>>F;
 vector<Edge> a(E);for(auto& e:a){in>>e.r>>e.c;e.coef.resize(F);for(int& q:e.coef)in>>q;}
 int p=stoi(argv[2]),d=stoi(argv[3]),limit=stoi(argv[4]),start=stoi(argv[5]);mt19937 rng(start);
 int n=p*C;
 if(n>400||p*max(X,Z)>200)return 2;
 Arr u(F),off(E); int ok=0,tr=0,hit=0;
 bool seen[32][32][80];int at[64][64];
 set<Arr> used;
 int ng=1;
 for(int trial=0;trial<limit;trial++){
  for(int& q:u)q=rng()%p;
  if(argc>=7)u[0]=1;
  if(F<=5){
   auto key=u;
   if(!used.insert(key).second)continue;
   for(int h=2;h<p;h++)if(gcd(h,p)==1){for(int i=0;i<F;i++)key[i]=u[i]*h%p;used.insert(key);}
  }
  tr++;
  for(int j=0;j<E;j++)off[j]=(inner_product(u.begin(),u.end(),a[j].coef.begin(),0)%p+p)%p;
  bool good=true;
  memset(at,-1,sizeof(at));
  for(int j=0;j<E;j++)at[a[j].r][a[j].c]=off[j];
  for(int i=0;i<X+Z;i++)for(int j=i+1;j<(i<X?X:X+Z);j++){
   uint64_t v=0;
   for(int r=0;r<C;r++)if(at[i][r]>=0&&at[j][r]>=0){
    auto z=1ull<<((p+at[i][r]-at[j][r])%p);if(v&z){good=false;break;}v|=z;
   }
  }
  if(!good&&argc<8)continue;
  ok++;
  Code c(n,p*X);c.h[1].resize(p*Z);
  for(int j=0;j<E;j++){
   auto &e=a[j];for(int i=0;i<p;i++)c.h[e.r>=X][p*(e.r>=X?e.r-X:e.r)+i].push_back(p*e.c+(i+off[j])%p);
  }
  Sector s(c,0);
  if((d>8&&s.through(6,p))||(d>10&&s.through(8,p))||s.through(d-1,p))continue;
  Sector t(c,1);
  if(t.through(d-1,p))continue;
  int w=c.h[0][0].size(); c.check(w);
  cout<<"hit "<<argv[1]<<" "<<p<<" "<<n<<" "<<dimension(c)<<" "<<d<<" "<<w<<" |";
  for(int x:u)cout<<" "<<x;
  cout<<" |";for(int x:off)cout<<" "<<x;cout<<endl;
  if(++hit>=ng)break;
 }
 cout<<"done "<<argv[1]<<" p "<<p<<" d "<<d<<" tested "<<tr<<" girth "<<ok<<" hits "<<hit<<endl;
}
