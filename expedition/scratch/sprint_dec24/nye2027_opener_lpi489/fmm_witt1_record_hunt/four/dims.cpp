#include "common.hpp"
int main(){
    auto s=readscheme(47);sort(s.begin(),s.end());
    int c,n;while(cin>>c>>n){
      vector<int>a(n);for(auto&i:a)cin>>i;if(n<=2)continue;
      cout<<c<<" ";
      for(int k=0;k<3;k++){
        set<int>h{0};for(int i:a){auto old=h;for(int t:old)h.insert(t^s[i][k]);}
        cout<<countr_zero(h.size())<<" ";
      }
      cout<<endl;
    }
}
