#include<algorithm>
#include<array>
#include<iostream>
#include<numeric>
#include<random>
using namespace std;
using L=long long;
using V=array<L,4>;
L dot(V a,V b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
int main(){
 mt19937 rng(2026);
 L best=1000000000, N=100000;
 auto norm=[&](V x){
 L lo=0,hi=1000000000;
 while(lo+1<hi){L m=(lo+hi)/2;if(m*m<=dot(x,x))lo=m;else hi=m;}
 for(auto& e:x)e=e*N/max(1LL,lo);
 return x;
 };
 for(int sym:{2,1,0})for(int r=0;r<40;r++){
 V a[16],z[16];int n=sym?8:16;
 for(int i=0;i<n;i++){for(auto& e:a[i])e=int(rng()%200001)-100000;a[i]=norm(a[i]);}
 for(int p=480;p>=386;p-=1)for(int step=0;step<120;step++){
 if(sym)for(int i=0;i<8;i++){a[i+8]=a[i];for(int j=sym;j<4;j++)a[i+8][j]*=-1;}
 L mx=0;
 for(int i=0;i<n;i++){
 V g={};
 for(int j=0;j<16;j++)if(i!=j){
 L d=dot(a[i],a[j]);
 mx=max(mx,d);
 L t=max(0LL,d/N-p*100);
 for(int k=0;k<4;k++)g[k]-=t*a[j][k];}
 for(int k=0;k<4;k++)z[i][k]=a[i][k]+g[k]/(N*4);
 z[i]=norm(z[i]);}
 if(mx/N<best){
 best=mx/N;
 if(best<40100){
 cout<<sym<<" "<<r<<" "<<best<<endl;
 for(auto& q:a){for(auto e:q)cout<<e<<" "; cout<<endl;}
 }
 }
 if(mx/N<=p*100+16)break;
 copy(z,z+n,a);
 }
 cerr<<sym<<" "<<r<<" "<<best<<endl;
 }
}
