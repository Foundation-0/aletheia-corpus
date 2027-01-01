#define main unused_main
#include "defects.cpp"
#undef main
using r15=array<int,15>;
using x21=array<int,21>;
struct step4{r15 h;x21 x;};
r15 inverse4(const x21&x){
  r15 h{};h[0]=x[3];vec v{};
  for(int i=0;i<7;i++){
    assert(x[i]==0||i==3);h[1+i]=x[7+i];v[i]=x[i]+x[7+i]+x[14+i];
  }
  v=wt(v);
  for(int i=0;i<7;i++){assert(v[i]%2==0);h[8+i]=v[i]/2;}
  return h;
}
x21 image4(const r15&h){
 x21 x{};x[3]=h[0];vec v{};
 for(int i=0;i<7;i++){x[7+i]=h[1+i];v[i]=h[8+i];}
 v=lab(v);for(int i=0;i<7;i++)x[14+i]=v[i]-x[7+i]-x[i];
 assert(inverse4(x)==h);return x;
}
inline int val4(const r15&a,const r15&b){return inner_product(a.begin(),a.end(),b.begin(),0);}
int main(){
 init("E7");
 vector<r15>H;vector<step4>R;
 r15 h{};ifstream f("MQ4");
 while(f>>h[0]){for(int i=1;i<15;i++)f>>h[i];assert(f);for(int v:h)assert(abs(v)<100);H.push_back(h);}
 f.close();f.open("RQ4");
 while(f>>h[0]){
   for(int i=1;i<15;i++)f>>h[i];assert(f);
   int g=0;for(int v:h)g=gcd(g,v);assert(g>0);for(int&v:h)v/=g;
   for(int v:h)assert(abs(v)<50000);auto x=image4(h);for(int v:x)assert(v>=0);
   R.push_back({h,x});
 }
 assert(H.size()==36150&&R.size()==21169);
 auto sum=[](const x21&x){return accumulate(x.begin(),x.end(),0);};
 sort(R.begin(),R.end(),[&](const step4&a,const step4&b){return sum(a.x)<sum(b.x);});
 int seen=0,left=0;
 array<uint16_t,21> z{};
 while(cin.read((char*)&z,sizeof(z))){
    ++seen;x21 x{};copy(z.begin(),z.end(),x.begin());auto h=inverse4(x);assert(image4(h)==x);for(int v:h)assert(abs(v)<50000);
    vector<pair<int,int>> close;
    for(int i=0;i<int(H.size());i++){int k=val4(h,H[i]);assert(k>=0);if(k<=2)close.emplace_back(k,i);}
    sort(close.begin(),close.end());
    bool split=false;
    for(const auto&y:R){
       bool ok=true;
       for(int i=0;i<21;i++)if(x[i]<y.x[i]){ok=false;break;}
       if(!ok||x==y.x)continue;
       for(auto [k,i]:close)if(val4(y.h,H[i])>k){ok=false;break;}
       if(!ok)continue;
       r15 v=h;for(int i=0;i<15;i++)v[i]-=y.h[i];
       for(auto &a:H)if(val4(v,a)<0){ok=false;break;}
       if(ok){split=true;break;}
    }
    if(!split){left++;for(int v:x)cout<<v<<" ";cout<<"\n";}
    if(seen%10000==0)cerr<<seen<<" left "<<left<<endl;
 }
 cerr<<"input "<<seen<<" unsplit "<<left<<endl;
}
