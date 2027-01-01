#include <bits/stdc++.h>
using namespace std;
using u=uint32_t;
constexpr int n=21;
using row=array<int,n>;
using pt=array<uint16_t,n>;
int mask(const pt&x){int s=0;for(int j=0;j<n;j++)s|=int(x[j]>0)<<j;return s;}
int main(int argc,char**argv){
 ifstream f("E7");
 vector<row> H,g;vector<int> M;
 vector<vector<int>> I(1<<21);
 row r{};for(int j=0;j<n;j++)r[j]=(1<<((j+7)%21))|(1<<((j+14)%21));
 while(1){
  row a,b,c{};if(!(f>>a[0]))break;for(int i=1;i<n;i++)f>>a[i];assert(f);
  for(int i=0;i<n;i++){b[i]=2*a[i];c[i]=a[(i+7)%21]+a[(i+14)%21];assert(c[i]>=0&&c[i]%2==0);}
  for(int j:{0,7,14})for(auto [p,q]:array<pair<int,int>,6>{{{0,2},{1,3},{2,3},{3,4},{4,5},{5,6}}}){
    b[j+p]-=a[j+q];b[j+q]-=a[j+p];
  }
  int m=0;for(int i=0;i<n;i++)if(b[i]>0)m|=1<<i;
  I[m].push_back(H.size());H.push_back(a);g.push_back(c);M.push_back(m);
 }
 assert(H.size()==396120);
 vector<pt> A;pt x{};while(cin.read((char*)&x,sizeof x))A.push_back(x);
 sort(A.begin(),A.end(),[](const pt&a,const pt&b){return mask(a)<mask(b);});
 vector<pair<int,u>> cand;int last=-1,tot=0,ng=0;u pairs=0; long long eval=0,scan=0;
 for(auto &x:A){
  int S=mask(x);
  if(S!=last){
   ++ng;last=S;cand.clear();pairs=0;
   int U=((1<<n)-1)^S;
   vector<int> piv{0};
   for(int i=0;i<n;i++)if((S&r[i])==r[i]){pairs|=1U<<i;piv.push_back(r[i]);}
   if(pairs==0)continue;
   for(int i=0;i<n;i++)if(S&(1<<i))piv.push_back(1<<i);
   for(int p:piv){
     u av=0;for(u t=pairs;t;t&=t-1){int j=__builtin_ctz(t);if((r[j]&p)==p)av|=1U<<j;}
     if(!av)continue;
     for(int b=U;;b=(b-1)&U){
       for(int k:I[b|p]){
          u c=0;for(u t=av;t;t&=t-1){int j=__builtin_ctz(t);if(g[k][j]>2)c|=1U<<j;}
          if(c)cand.emplace_back(k,c);
       }
       if(b==0)break;
     }
   }
   scan+=cand.size();
  }
  if(!pairs)continue;
  int high=0;for(int j=0;j<21;j++)if(x[j]>1)high|=1<<j;
  u left=pairs;
  for(auto [k,c]:cand){
    if(!(left&c)||(M[k]&high))continue;
    eval++;
    int a=inner_product(H[k].begin(),H[k].end(),x.begin(),0);
    assert(a>=0&&a%2==0);
    if(a==0){left=~0U;break;}
    for(u t=left&c;t;t&=t-1){int j=__builtin_ctz(t);if(a<g[k][j])left^=1U<<j;}
    if(!left)break;
  }
  if(!left){tot++;cout.write((char*)x.data(),sizeof(x));}
 }
 cerr<<"in "<<A.size()<<" out "<<tot<<" groups "<<ng<<" scan "<<scan<<" eval "<<eval<<endl;
}
