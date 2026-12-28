#include<algorithm>
#include<array>
#include<cmath>
#include<vector>
#include<set>
#include<iostream>
#include<cstdint>
#include<numeric>
using namespace std;
using Q=array<int,4>;
Q ijk(Q q,int i){
 auto [a,b,c,d]=q;
 switch(i){
 case 1:return {-b,a,-d,c};
 case 2:return {-c,d,a,-b};
 case 3:return {-d,-c,b,a};
 default:return q;
 }
}
int peak(Q x,Q y){
 int m=0;
 for(int j=0;j<4;j++){auto z=ijk(y,j); m=max(m,abs(inner_product(x.begin(),x.end(),z.begin(),0)));}
 return m;
}
vector<Q> V;
int r,N,best,bden;
vector<vector<int>> gr;
vector<int> path;
void go(const vector<int>& c,int score){
 int k=N-path.size();
 for(int i=0;i+k<=(int)c.size();i++){
 int u=c[i],m=score;
 for(int p:path)m=max(m,gr[u][p]);
 if(m*bden>=best*r)continue;
 path.push_back(u);
 if(k==1){
 best=m;bden=r;
 cout<<N<<" "<<m<<"/"<<r<<" : ";
 for(int p:path){for(int v:V[p])cout<<v<<" ";cout<<", ";}cout<<endl;
 }else{
 vector<int> a;
 for(int j=i+1;j<(int)c.size();j++)if(gr[c[j]][u]*bden<best*r)a.push_back(c[j]);
 if((int)a.size()>=k-1)go(a,m);
 }
 path.pop_back();
 }
}
int main(){
 for(int k:{4,8}){
 N=k;best=k==4?7:8;bden=10;
 for(r=1;r<=125;r++){
 if(r%4==0)continue;
 V.clear();
 for(int a=1;a*a<=r;a++)for(int b=-a;b<=a;b++)for(int c=-a;c<=a;c++)for(int d=-a;d<=a;d++){
 if(a*a+b*b+c*c+d*d!=r)continue;
 Q x{a,b,c,d},z=x;
 for(int j=1;j<4;j++){Q y=ijk(x,j);if(y[0]<0)for(auto& v:y)v=-v;z=max(z,y);}
 if(x==z)V.push_back(x);
 }
 int n=V.size();gr.assign(n,vector<int>(n));
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)gr[i][j]=peak(V[i],V[j]);
 for(int i=0;i<n;i++){
 auto [a,b,c,d]=V[i];if(b<0||c<0||b<c||c<abs(d))continue;
 vector<int> u;
 for(int j=0;j<n;j++)if(i!=j&&gr[max(j,i)][min(j,i)]*bden<best*r)u.push_back(j);
 path={i};for(int j=0;j<i;j++)gr[j][i]=gr[i][j];go(u,0);
 }
 }
 }
}
