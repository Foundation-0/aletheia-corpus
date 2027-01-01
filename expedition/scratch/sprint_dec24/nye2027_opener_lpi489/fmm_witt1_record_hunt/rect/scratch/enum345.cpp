#define main lift_main
#include "lift.cpp"
#undef main
using S=vector<T>;
vector<S> explore(S s){
 sort(s.begin(),s.end());set<S> seen;seen.insert(s);vector<S> all={s};
 for(int h=0;h<(int)all.size();h++){
  auto p=all[h];
  for(int i=0;i<(int)p.size();i++)for(int j=0;j<(int)p.size();j++)if(i!=j)
  for(int t=0;t<3;t++)if(p[i][t]==p[j][t]){
   auto q=p;q[i][(t+1)%3]^=q[j][(t+1)%3];q[j][(t+2)%3]^=q[i][(t+2)%3];
   sort(q.begin(),q.end());if(seen.insert(q).second)all.push_back(q);
  }
 }
 return all;
}
int main(){
 init("345.in");
 int groups[2][3]={{25,34,33},{28,31,39}};
 vector<S> states[2];
 for(int g=0;g<2;g++){
  S q;for(int i:groups[g])q.push_back(masks[i]);states[g]=explore(q);
 }
 for(int i=0;i<8;i++)for(int j=0;j<8;j++){
  for(int g=0;g<2;g++)for(int k=0;k<3;k++)masks[groups[g][k]]=states[g][g?j:i][k];
  char name[100];snprintf(name,sizeof name,"g345/g%d%d.in",i,j);ofstream out(name);
  out<<R<<" 3 4 5\n";for(int h=0;h<R;h++)out<<masks[h][0]<<' '<<masks[h][1]<<' '<<masks[h][2]<<'\n';
 }
}
