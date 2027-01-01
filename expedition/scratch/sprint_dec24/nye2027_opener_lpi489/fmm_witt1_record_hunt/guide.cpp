#include "linear.hpp"
// Guide by the number of nonzero bits in the formerly zero partial contraction.
// Rank-preserving flips only use one equal factor. Reductions handled first.
struct Move{int i,j,t;};
int reduce(Scheme&s){
 int cnt=0;
 again:
 for(int i=1;i<(int)s.size();i++)for(int j=0;j<i;j++){
  int cntdiff=0,t=0;
  for(int a=0;a<3;a++)if(s[i][a]!=s[j][a])t=a,++cntdiff;
  if(cntdiff<=1){s[j][t]^=s[i][t];s.erase(s.begin()+i);++cnt;
   if(!cntdiff){s.erase(s.begin()+j);++cnt;}goto again;}
 }
 return cnt;
}
void flip(Scheme&s,Move q){
 auto [i,j,t]=q;int b=(t+1)%3,c=(t+2)%3;
 assert(s[i][t]==s[j][t]&&s[i][b]!=s[j][b]&&s[i][c]!=s[j][c]);
 s[i][b]^=s[j][b];s[j][c]^=s[i][c];
}
struct Detector {
 unsigned C[3][25][25]={};
 Detector(const vector<int>&z){for(int v:z){
  int x[3]={v/625,v/25%25,v%25};
  for(int a=0;a<3;a++)C[a][x[(a+1)%3]][x[(a+2)%3]]|=1u<<x[a];
 }}
 int score(int t,unsigned b,unsigned c)const{
  unsigned mask=0;BITS(j,b)BITS(k,c)mask^=C[t][j][k];
  return __builtin_popcount(mask);
 }
};
int main(int argc,char**argv){
 assert(argc==6);string file=argv[1];auto start=read(file),s=start,backup=start;
 int seed=stoi(argv[2]),rounds=stoi(argv[3]),stride=stoi(argv[4]);Dice rng{U(seed)};Shape sh(5,5,5);
 int base=s.size(),age=0,checks=0,flips=0,pluses=0,reds=0,forced=0,broken=0,restores=0;
 map<int,int>tests,visits;map<int,set<int>>ranks;
 ofstream log(argv[5]);assert(log);int lasti=-1,lastj=-1;
 for(int round=0;round<rounds;round++){
  if(round&&round%500==0){s=start;base=s.size();age=0;}
  Jac J(sh,s);auto ans=J.solve({},true,true);++checks;++tests[s.size()];ranks[s.size()].insert(ans.rank);
  log<<"{\"round\":"<<round<<",\"rank\":"<<s.size()<<",\"jacobian_rank\":"<<ans.rank<<",\"terms_bitmasks\":";dump(log,s);
  if(!ans.cert.size()){
   log<<",\"mod4_correction\":";arrayout(log,ans.lift);log<<"}"<<endl;
   cout<<"LIFT "<<round<<" "<<s.size()<<endl;break;
  }
  // The original addition DAG expresses one nonbasis row via independent pivots.
  Jac check(sh,s);check.verify(ans.cert);auto audit=check.solve(ans.cert);
  assert(audit.rank+1==(int)ans.cert.size());
  log<<",\"cells\":";arrayout(log,ans.cert);log<<"}\n";
  Detector D(ans.cert);
  for(int step=0;step<stride;step++){
   visits[s.size()]++;
   if(step&&int(s.size())>base&&++age>95){s=backup;age=0;restores++;continue;}
   bool sp=s.size()==size_t(base)&&((step==0&&round%7==3)||rng.draw(53)==0);
   int top=-1000,kill=0;Move best{};
   auto offer=[&](Move q){
    auto[i,j,t]=q;int b=(t+1)%3,c=(t+2)%3;
    int k=0;
    if(!step){
     k=sp?D.score(b,s[i][c],s[j][t])+D.score(c,s[j][t],s[i][b]):D.score(t,s[j][b],s[i][c]);
    }
    int cost=(k?800:0)+k*16+rng.draw(160);
    if((i==lasti&&j==lastj)||(i==lastj&&j==lasti))cost-=175;
    if(cost>top)top=cost,kill=k,best=q;
   };
   int r=s.size();
   if(sp){
    for(int k=0;k<128;k++){
     int i=rng.draw(r),j=rng.draw(r),t=rng.draw(3);
     if(s[i][0]!=s[j][0]&&s[i][1]!=s[j][1]&&s[i][2]!=s[j][2])offer({i,j,t});
    }
   }else for(int i=1;i<r;i++)for(int j=0;j<i;j++)for(int t=0;t<3;t++)
    if(s[i][t]==s[j][t]){offer({i,j,t});offer({j,i,t});}
   assert(top>-1000);
   if(!step){forced++;broken+=(kill!=0);}
   if(sp){
    backup=s;age=0;
    auto[i,j,t]=best;
    s.push_back(s[i]);s[r][t]=s[j][t];s[i][t]^=s[j][t];best.i=r;pluses++;
   }
   lasti=best.i;lastj=best.j;
   flip(s,best);flips++;reds+=reduce(s);
   if(int(s.size())<base){base=s.size();cout<<"DROP "<<base<<" "<<round<<" "<<step<<endl;break;}
  }
 }
 cout<<file<<" seed "<<seed<<" stride "<<stride<<" checked "<<checks<<" flips "<<flips<<" splits "<<pluses<<" reduced_terms "<<reds<<" timed_out "<<restores<<" guided "<<forced<<" nonzero_score "<<broken<<endl;
 for(auto [r,n]:tests)cout<<"R "<<r<<" pre_move_visits "<<visits[r]<<" tested "<<n<<" J "<<*ranks[r].begin()<<".."<<*ranks[r].rbegin()<<endl;
}
