#define main othermain
#include "search.cpp"
#undef main
int main() {
 mt19937 rng(914247U);
 for(int m:{7,13,17,23,29,31})for(int r:{4,5,6,7,8}) {
  int p=m*13;
  Cost best{1,0,0};
  vector<int> sol;
  for(int it=0;it<10000;it++){
   vector<int>a(8);
   for(int&x:a)x=rng()%p;
   a[3]=(a[2]+m)%p;
   a[1]=(a[5]-a[6]+2*a[7]+m*(r-1)+2*p)%p;
   auto L=double_cover(8,p,0,a);
   auto score=evaluate(L);
   if(score<best){best=score;sol=a;}
  }
  cout<<p<<" r="<<r<<" "<<best[1]<<" "<<best[2]<<": ";
  for(int x:sol)cout<<x<<" ";
  cout<<endl;
 }
}
