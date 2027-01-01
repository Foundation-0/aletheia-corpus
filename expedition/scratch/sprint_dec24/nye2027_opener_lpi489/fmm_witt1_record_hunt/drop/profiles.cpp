#include <bits/stdc++.h>
#include <cassert>
using namespace std;
int rk(int f[5][5],int p){
 int r=0;
 for(int i=0;i<5;i++){
   int k=r;while(k<5&&!f[k][i])k++;
   if(k==5)continue;
   swap(f[k],f[r]);
   for(int h=r+1;h<5;h++)for(int j=4;j>=i;j--)
      f[h][j]=(1LL*f[h][j]*f[r][i]-1LL*f[r][j]*f[h][i])%p;
   r++;
 }
 return r;
}
int main(){
 string file;int n;
 while(cin>>file>>n){
   array<map<array<int,3>,int>,2> m;
   for(int a=0;a<n;a++){
     int r[2][3];
     for(int t=0;t<3;t++){
       int f[5][5],g[5][5];
       for(int i=0;i<5;i++)for(int j=0;j<5;j++){
         cin>>f[i][j];assert(cin&&abs(f[i][j])<=3);g[i][j]=f[i][j]%2;
       }
       r[0][t]=rk(f,65537);r[1][t]=rk(g,2);
     }
     for(int b=0;b<2;b++){sort(r[b],r[b]+3);m[b][{r[b][0],r[b][1],r[b][2]}]++;}
   }
   for(int b=0;b<2;b++){
     cout<<file<<(b?" F2":" Q");
     for(auto [k,v]:m[b])cout<<" "<<k[0]<<k[1]<<k[2]<<"="<<v;cout<<endl;
   }
 }
}
