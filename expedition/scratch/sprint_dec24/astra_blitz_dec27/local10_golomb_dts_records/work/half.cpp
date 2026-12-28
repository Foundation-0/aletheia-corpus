#include <bits/stdc++.h>
using namespace std;
int a[60],n,m; long long nodes;
using ull=unsigned long long;
struct Mask {
    ull a[8]{};
    bool insert(int x){ull b=1ull<<(x%64);ull &r=a[x/64]; if(r&b)return false;r|=b;return true;}
};
bool go(int i,Mask mask){
   if(i*2>=n)return 1;
   nodes++;
   int start=i?a[i-1]+1:0;
   for(int x=start; x<=(i?(m-1)/2-(n/2-i-1):0); x++){
     Mask b=mask;
     if(!b.insert(m-2*x)) continue;
     if(n%2&&!b.insert(m/2-x))continue;
     int j=i-1;
     for(;j>=0;j--)if(!b.insert(x-a[j])||!b.insert(m-x-a[j]))break;
     if(j>=0)continue;
     a[i]=x;a[n-1-i]=m-x;if(go(i+1,b))return 1;
   }
   return 0;
}
int main(){while(cin>>n>>m){
   for(;m>0;m-=1+n%2){
      if(n%2&&m%2)m--;
      if(n%2)a[n/2]=m/2;
      Mask empty; nodes=0;
      if(!go(0,empty))break;
      cout<<n<<" "<<m<<" "<<nodes<<" "<<clock()/1e6<<" :";for(int i=0;i<n;i++)cout<<" "<<a[i];cout<<endl;
   }
   cerr<<"stuck "<<n<<" "<<m<<" "<<clock()/1e6<<endl;
}}
