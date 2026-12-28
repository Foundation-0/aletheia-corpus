#define main replay_main
#include "deliverable/src/replay.cpp"
#undef main
int main(){
 unsigned seed, restart;int tail;Word before,offset;
 while(cin>>n>>k>>m>>seed>>restart>>samples>>tail>>before>>offset){
  for(auto &c:contain)c.clear();
  engine.seed(seed);engine.discard(before);frames();
  cout<<n<<" "<<k<<" "<<m<<" "<<seed<<" "<<restart<<" "<<samples<<" "<<tail<<" "<<before<<" "<<offset<<" ";
  for(int j=0;j<n;j++){
   int x;cin>>x;
   int i=0;while(i<n&&rows[i][1]!=x)i++;
   if(i==n)return 1;
   cout<<char('a'+i);
  }
  cout<<" 512 0"<<endl;
 }
 return 0;
}
