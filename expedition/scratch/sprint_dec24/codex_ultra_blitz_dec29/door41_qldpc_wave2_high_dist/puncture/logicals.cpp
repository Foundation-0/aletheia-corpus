#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
using u=uint64_t;
using b=__uint128_t;
struct Item {u hash; int next;unsigned short i,j,k;};
extern "C" int find_alls(unsigned n,int d,u* in,int m,unsigned* out,int cap){
 vector<u>a(n);u seed=0xca676c9f1967cbf;
 vector<b>bits(n);for(int i=0;i<n;i++)bits[i]=b(1)<<i;
 for(int j=0;j<m;j++){
    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
    for(int i=0;i<n;i++)if((in[2*j+(i>>6)]>>(i%64))&1)a[i]^=seed;
 }
 int count=0;
 int bkt=1;while(bkt<n*n*(d>=6?n:2)/2)bkt<<=1;
 vector<int>head(bkt,-1);
 vector<Item>items;items.reserve(n*n*(d>=6?n:2)/5+2*n);
 auto insert=[&](u h,int i,int j,int k){
    auto r=h&(bkt-1);items.push_back({h,head[r],(unsigned short)i,(unsigned short)j,(unsigned short)k});head[r]=(int)items.size()-1;
 };
 auto query=[&](u h,int x,int y,int z,int t=-1){
   for(int ptr=head[h&(bkt-1)];ptr>=0;ptr=items[ptr].next){
      auto e=items[ptr];if(e.hash!=h||e.i<=x||count>=cap)continue;
      unsigned* p=out+7*count++;
      p[0]=z;p[1]=y;p[2]=x;p[3]=e.i;p[4]=e.j;p[5]=e.k;p[6]=t<0?n:t;
   }
 };
 // Include the empty right half for weights below three.
 insert(0,n,n,n);
 for(int i=0;i<n;i++){
   insert(a[i],i,n,n);
   for(int j=i+1;j<n;j++){
     auto h=a[i]^a[j];insert(h,i,j,n);
     if(d>=6)for(int k=j+1;k<n;k++)insert(h^a[k],i,j,k);
   }
 }
 // For each weight use a left half of min(3,weight) elements. Filter extra matches at output.
 for(int i=0;i<n;i++){
   query(a[i],i,n,n);
   for(int j=i+1;j<n;j++){
     u h=a[i]^a[j];query(h,j,i,n);
     for(int k=j+1;k<n;k++){query(h^a[k],k,j,i);if(d>=7)for(int l=k+1;l<n;l++)query(h^a[k]^a[l],l,k,j,i);}
   }
 }
 return count;
}
