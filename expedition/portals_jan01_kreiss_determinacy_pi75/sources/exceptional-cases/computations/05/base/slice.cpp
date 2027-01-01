// Input: Hilbert basis in original E7 labels, 3 x 7 per line.
#define main unused_driver
#include "defects.cpp"
#undef main
int main(int argc,char**argv){
 init("E7");for(auto r:roots)rs.push_back(lab(r));
 for(int i=0;i<n;i++)rho[i]=1;
 map<pair<int,vec>,set<pair<vec,vec>>> S;
 int tot=0;
 while(cin.peek()!=EOF){
   array<vec,3>a{};
   if(!(cin>>a[0][0]))break;
   for(int i=1;i<21;i++){cin>>a[i/n][i%n];assert(cin.good());}
   for(auto v:a)for(int x:v)assert(x>=0);
   for(int x:wt(add(add(a[0],a[1],1),a[2],1)))assert(x%2==0);
   sort(a.begin(),a.end(),[](vec x,vec y){return make_pair(norm(x),x)<make_pair(norm(y),y);});
   S[{norm(a[0]),a[0]}].insert({a[1],a[2]});tot++;
 }
 int done=0;ll highest=0;
 for(auto &t:S){
    mult.clear();mu=t.first.second;mult[mu]=1;
    for(auto [x,y]:t.second){
      int bound=norm(mu)-norm(add(y,x,-1));assert(bound>=0&&bound%4==0);
      ll c=racah(add(x,rho,1),bound/4,add(y,rho,1));
      if(!c){for(auto v:{mu,x,y})for(int j=0;j<7;j++)cerr<<v[j]<<" ";cerr<<endl;}
      assert(c>0);highest=max(highest,c); ++done;
    }
    if(argc>1)cerr<<done<<" norm doubled "<<t.first.first<<" types "<<mult.size()<<endl;
 }
 cout<<"triples "<<tot<<" distinct "<<done<<" largest "<<highest<<endl;
}
