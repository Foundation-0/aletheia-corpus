#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<unsigned,3>;
using S=multiset<T>;
S read(string file){
 S s;
 if(file=="standard"){
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)s.insert(T{1u<<(5*i+j),1u<<(5*j+k),1u<<(5*i+k)});
 }else{
    ifstream f(file);int n,a;f>>n>>a>>a>>a;assert(f);
    while(n--){T x;for(auto&t:x)f>>t;assert(f);s.insert(x);}
 }
 return s;
}
void contract(const S&s){
 unsigned got[25][25]={};
 for(auto x:s){
   for(auto z:x)assert(z&&(z>>25)==0);
   for(unsigned a=x[0];a;a&=a-1)for(unsigned b=x[1];b;b&=b-1)got[__builtin_ctz(a)][__builtin_ctz(b)]^=x[2];
 }
 for(int i=0;i<25;i++)for(int j=0;j<25;j++){
    unsigned want=i%5==j/5?1u<<(5*(i/5)+j%5):0;assert(want==got[i][j]);
 }
}
bool merge(T a,T b,T c){
 for(int i=0;i<3;i++)if(a[(i+1)%3]==b[(i+1)%3]&&a[(i+2)%3]==b[(i+2)%3]){
   T x=a;x[i]^=b[i];if(x==c)return true;
 }
 return false;
}
bool flip(T a,T b,T c,T d){
 for(int t=0;t<3;t++)if(a[t]==b[t])for(int u=0;u<3;u++)if(u!=t){
    auto x=a,y=b;int v=3-u-t;x[u]^=y[u];y[v]^=x[v];
    if((x==c&&y==d)||(x==d&&y==c))return true;
 }
 return false;
}
int main(){
 string source,target;int peak,n;
 while(cin>>source>>target>>peak>>n){
    S s=read(source);int high=s.size();contract(s);
    int merges=0,splits=0,flips=0;
    for(int i=0;i<n;i++){
      int a,b;cin>>a>>b;assert(cin&&a>=1&&b>=1&&a<=2&&b<=2&&a+b>=3);
      T x[2],y[2];
      for(int h=0;h<a;h++){
        for(auto&v:x[h])cin>>v;
        auto it=s.find(x[h]);assert(it!=s.end());s.erase(it);
      }
      for(int h=0;h<b;h++){
        for(auto&v:y[h])cin>>v;s.insert(y[h]);
      }
      if(a==1){assert(merge(y[0],y[1],x[0]));splits++;}
      else if(b==1){assert(merge(x[0],x[1],y[0]));merges++;}
      else{assert(flip(x[0],x[1],y[0],y[1]));flips++;}
      assert(cin);high=max(high,int(s.size()));contract(s);
    }
    assert(s==read(target)&&high==peak);
    cout<<source<<" -> "<<target<<" peak="<<peak<<" steps="<<n<<" splits="<<splits<<" flips="<<flips<<" reductions="<<merges<<" verified="<<(n+1)<<"x15625"<<endl;
 }
}
