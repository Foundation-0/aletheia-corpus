#include<map>
#include<array>
#include<iostream>
#include<cmath>
using namespace std;
using A=array<int,9>;
int main(){
for(int r=3;r<=600;r+=3){
 map<A,array<int,4>> s;
 for(int a=0;a*a<=r;a++)
 for(int b=0;a*a+b*b<=r;b++)
 for(int c=0;a*a+b*b+c*c<=r;c++){
 int d0=r-a*a-b*b-c*c;
 for(int d=-d0;d<=d0;d++)if(d*d==d0){
 A x{a*a+b*b-c*c-d*d,2*b*c-2*a*d,2*b*d+2*a*c,2*b*c+2*a*d,a*a-b*b+c*c-d*d,2*c*d-2*a*b,2*b*d-2*a*c,2*c*d+2*a*b,a*a-b*b-c*c+d*d},y;
 for(int i=0;i<9;i++){x[i]*=x[i];y[i]=2*r*r/3-x[i];}
 if(s.count(y)){auto q=s[y];cout<<r<<": "<<a<<" "<<b<<" "<<c<<" "<<d<<" / "; for(auto k:q)cout<<k<<" ";cout<<"\n";return 0;}s[x]={a,b,c,d};
 }
 }
}
}
