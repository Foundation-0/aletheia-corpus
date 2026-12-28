#include <bits/stdc++.h>
using namespace std;
using B=bitset<512>;
int n,j,k;
B a[512];
void cl(B b, int d) {
 int r=b.count();
 k=max(k,d+(r>0));j=max(j,d+min(2,r));
 if(r<2)return;
 // need all common extensions, don't remove earlier vertices
 auto rec=[&](auto &&f,B c,int e,int lo)->void{
   int sz=c.count();
   k=max(k,e+(sz>0));j=max(j,e+min(2,sz));
   if(sz<=1)return;
   for(int v=c._Find_next(lo);v<n;v=c._Find_next(v))f(f,c&a[v],e+1,v);
 };
 rec(rec,b,d,0);
}
int bi(B b,int d,int x=0){
 if(d==0)return b.count();
 int r=0;
 for(int i=x+1;i<n;i++){B c=b&a[i];if((int)c.count()>r)r=max(r,bi(c,d-1,i));}
 return r;
}
int main(){
 for(n=13;n<315;n+=4){
 bool ok=true;for(int i=2;i*i<=n;i++)if(n%i==0)ok=false;
 if(!ok)continue;
 B sq;for(int i=1;i<n;i++)sq[i*i%n]=1;
 for(int i=0;i<n;i++)for(int l=0;l<n;l++)a[i][l]=sq[(l-i+n)%n];
 k=j=0;cl(a[0],1);cout<<n<<" K"<<k<<" J"<<j;if(n<145)for(int t=3;t<=5;t++)cout<<" "<<bi(a[0],t-1); cout<<endl;
 }
}
