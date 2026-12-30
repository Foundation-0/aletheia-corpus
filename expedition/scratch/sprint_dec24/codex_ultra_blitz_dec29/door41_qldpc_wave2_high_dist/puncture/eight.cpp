#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
using u=uint64_t;
using w=uint32_t;
struct Item { u h; w q; };
extern "C" int eight(int n,u* in,int m,w* out,int cap){
 if(n>122||n<8)return -1;
 vector<u>a(n);u seed=0xca676c9f1967cbf;
 for(int j=0;j<m;j++){
    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
    for(int i=0;i<n;i++)if((in[2*j+(i>>6)]>>(i%64))&1)a[i]^=seed;
 }
 vector<Item> v;v.reserve(n*(n-1)*(n-2)*(n-3)/24);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   u h=a[i]^a[j]^a[k];
   for(int l=k+1;l<n;l++)v.push_back({h^a[l], w((i<<24)|(j<<16)|(k<<8)|l)});
 }
 sort(v.begin(),v.end(),[](auto&a,auto&b){return a.h<b.h;});
 int c=0;
 for(int i=0;i<(int)v.size();i++){
   for(int j=i+1;j<(int)v.size()&&v[i].h==v[j].h;j++){
     w x=min(v[i].q,v[j].q),y=max(v[i].q,v[j].q);
     if((x&255)<(y>>24)){
       if(c>=cap)return -1;
       out[2*c]=x;out[2*c+1]=y;c++;
     }
   }
 }
 return c;
}
