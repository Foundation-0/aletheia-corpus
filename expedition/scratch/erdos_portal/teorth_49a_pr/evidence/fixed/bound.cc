#include <bits/stdc++.h>
using namespace std;
using I=__int128_t;
long long M[100];
int main(){
 ifstream f("../teorth_c49a/gupta.txt");
 int n,t,g;f>>n>>t;
 for(int i=0;i<3*t;i++)f>>g;
 f>>t;for(int i=0,a,b,k;i<t;i++){f>>a>>b>>k;M[10*a+b]=k;while(k--)f>>g;}
 int a,b,c,d,e; long long k,pass=0,fail=0;
 while(cin>>a>>b>>c>>d>>e>>k){
   M[a]--;if(b>=0)M[b]--;M[c]++;M[d]++;if(e>=0)M[e]++;
   I v[10],mv[10];
   fill(v,v+10,I(1000000000000000000LL));
   bool ok=false;
   for(int j=0;j<32;j++){
    ok=1;
    for(int i=0;i<10;i++){
      I w=0;
      for(int l=0;l<10;l++)w+=M[i*10+l]*v[l];
      if(w*1000000000000LL>=v[i]*881672406117030LL)ok=0;
      mv[i]=w;
    }
    if(ok)break;
    for(int i=0;i<10;i++)v[i]=1+mv[i]/882;
   }
   if(ok)pass+=k;
   else {fail+=k;cout<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<e<<" "<<k<<"\n";}
   M[a]++;if(b>=0)M[b]++;M[c]--;M[d]--;if(e>=0)M[e]--;
 }
 cerr<<"certified strictly below "<<pass<<" unresolved "<<fail<<"\n";
}
