#define main othermain
#include "search.cpp"
#undef main
int main(){
 mt19937 rng(286845U);
 for(int t=0;t<6;t++){
  int m=37,p=5*m;
  Cost best{1,0,0};
  vector<int> sol;
  for(int it=0;it<10000;it++){
   vector<int>a(6);
   for(int&x:a)x=rng()%p;
   auto set=[&](int i,int v){a[i]=(v%m+m)%m+(1+rng()%4)*m;};
   if(t==0){
    set(0,a[4]-a[5]);set(2,-a[4]-a[5]);
   }else if(t==1){
    set(1,a[4]+3*a[5]);set(2,a[4]+a[5]);
   }else if(t==2){
    set(0,-a[2]-a[3]);set(1,2*a[2]-a[4]);
   }else if(t==3){
    set(0,-3*a[2]-a[3]);set(1,-a[4]);
   }else if(t==4){
    set(0,a[1]-2*a[2]-a[5]);set(3,-a[4]);
   }else{
    set(0,a[2]-a[3]-a[4]);set(1,a[2]+a[3]+a[4]+a[5]);
   }
   auto L=double_cover(6,p,t/2,a);
   auto score=evaluate(L);
   if(score<best){best=score;sol=a;}
  }
  cout<<t<<" "<<best[1]<<" "<<best[2]<<": ";
  for(int x:sol)cout<<x<<" ";
  cout<<endl;
 }
}
