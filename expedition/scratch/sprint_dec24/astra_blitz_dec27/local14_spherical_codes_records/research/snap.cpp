#include<algorithm>
#include<array>
#include<iostream>
#include<cmath>
#include<numeric>
using namespace std;
using L=long long;
using V=array<L,4>;
L dot(V a,V b){return inner_product(a.begin(),a.end(),b.begin(),0LL);}
int main(){
 V a[16],z[16];
 int f,u,t;
 cin>>f>>u>>t;
 int n=f?8:16;
 for(auto& q:a)for(auto& x:q)cin>>x;
 int best=50000;
 for(int m=256;m<=16384;m+=1){
 if(m%2==0||m%3!=0||m%5!=0||m%7!=0)continue;
 L R=(L)m*m;
 int mx=0;
 for(int i=0;i<n;i++){
 V y=a[i];sort(y.begin(),y.end(),[](auto b,auto c){return abs(b)<abs(c);});
 L score=R*100000,mxrad=m/100+3;
 for(auto& x:y)x=abs(x);
 for(L x0=y[0]*m/100000-mxrad;x0<=y[0]*m/100000+mxrad;x0++)
 for(L x1=y[1]*m/100000-mxrad;x1<=y[1]*m/100000+mxrad;x1++)
 for(L x2=y[2]*m/100000-mxrad;x2<=y[2]*m/100000+mxrad;x2++){
 L v=R-x0*x0-x1*x1-x2*x2;
 L x3=y[3]*m/100000;
 if(v<=0)continue;
 x3=(x3+v/x3)/2;x3=(x3+v/x3)/2;x3=(x3+v/x3)/2;
 if(x3*x3!=v)continue;
 V q{x0,x1,x2,x3};
 L cost=m*100000LL-dot(q,y);
 if(cost>=score)continue;
 score=cost;
 for(int j=0;j<4;j++){
 int h=find(y.begin(),y.end(),abs(a[i][j]))-y.begin();z[i][j]=(a[i][j]<0?-1:1)*q[h];}
 }
 if(score>100*m){mx=100000;break;}
 if(f){z[i+n]=z[i];for(int j=f;j<4;j++)z[i+n][j]*=-1;}
 }
 for(int i=0;i<16&&mx<best;i++)for(int j=0;j<i;j++)mx=max(mx,int(dot(z[i],z[j])*100000/R));
 if(mx<best){best=mx;cout<<m<<" "<<mx<<" "<<R<<endl;
 for(auto& q:z){for(auto e:q)cout<<e<<" "; cout<<endl;}}
 if(mx<39250)break;
 }
}
