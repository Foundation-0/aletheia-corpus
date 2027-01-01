// ISO C++20; exact integer arithmetic, no nonstandard dependencies.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
struct Big {
 static constexpr uint64_t base=1000000000;
 vector<uint32_t> a;
 Big(uint64_t v=0){do{a.push_back(v%base);v/=base;}while(v);}
 void norm(){while(a.size()>1 && !a.back())a.pop_back();}
 bool operator<(const Big& b)const{if(a.size()!=b.a.size())return a.size()<b.a.size();for(size_t i=a.size();i-->0;)if(a[i]!=b.a[i])return a[i]<b.a[i];return false;}
 Big operator+(const Big& b)const{Big z;z.a.assign(max(a.size(),b.a.size())+1,0);uint64_t c=0;for(size_t i=0;i<z.a.size();++i){uint64_t s=c+(i<a.size()?a[i]:0)+(i<b.a.size()?b.a[i]:0);z.a[i]=s%base;c=s/base;}z.norm();return z;}
 Big operator-(const Big& b)const{assert(!(*this<b));Big z=*this;int64_t c=0;for(size_t i=0;i<a.size();++i){int64_t s=int64_t(a[i])-(i<b.a.size()?b.a[i]:0)-c;c=s<0;s+=c*base;z.a[i]=s;}assert(!c);z.norm();return z;}
 Big operator*(const Big& b)const{Big z;z.a.assign(a.size()+b.a.size(),0);for(size_t i=0;i<a.size();++i){uint64_t c=0;for(size_t j=0;j<b.a.size()||c;++j){assert(i+j<z.a.size());uint64_t s=z.a[i+j]+c+(j<b.a.size()?uint64_t(a[i])*b.a[j]:0);z.a[i+j]=s%base;c=s/base;}}z.norm();return z;}
 uint32_t mod(uint32_t d)const{uint64_t r=0;for(size_t i=a.size();i-->0;)r=(r*base+a[i])%d;return r;}
 Big divide(uint32_t d)const{Big z=*this;uint64_t r=0;for(size_t i=a.size();i-->0;){uint64_t s=r*base+a[i];z.a[i]=s/d;r=s%d;}assert(!r);z.norm();return z;}
 friend ostream& operator<<(ostream& os,const Big& b){os<<b.a.back();for(size_t i=b.a.size()-1;i-->0;){auto s=to_string(b.a[i]);os<<string(9-s.size(),'0')<<s;}return os;}
};
Big powi(Big b,unsigned n){Big z=1;while(n){if(n&1)z=z*b;n>>=1;if(n)b=b*b;}return z;}
Big absdiff(const Big&a,const Big&b){return a<b?b-a:a-b;}
pair<Big,Big> double_x(Big u,Big v){Big a=u*u,b=Big(25)*v*v;Big F=powi(a+b,2),G=Big(4)*u*v*absdiff(a,b);uint32_t d=gcd(uint32_t(2500),gcd(F.mod(2500),G.mod(2500)));return {F.divide(d),G.divide(d)};}
Big height(int u,int v,int n){Big U=uint64_t(abs(u)),V=uint64_t(v);for(int i=0;i<n;++i){auto p=double_x(U,V);U=p.first;V=p.second;}return U<V?V:U;}
bool square(int64_t n){if(n<0)return false;int64_t i=0;while(i*i<n)++i;return i*i==n;}
int main(){
 constexpr int N=3;
 // Height window from H(P)<=log4+(log676)/3 and H(G)<=H(P)/4.
 Big norm=powi(Big(2500),4)*Big(676);
 assert(powi(Big(4),3)*norm<powi(Big(40),12));
 Big MP=height(-4,1,N); cout<<"n="<<N<<"; M_P="<<MP<<"\n";
 // (u,v) coprime. v^3 must be square independently of the numerator.
 // Compare exact logarithmic bounds by exponentiating, no floating point.
 Big rhs=norm*powi(MP,3);int count=0;
 for(int v=1;v<40;++v)for(int u=-39;u<40;++u){
   if(gcd(abs(u),v)!=1 || !square(v))continue;
   int64_t numerator=int64_t(u)*u*u-25LL*u*v*v;
   if(numerator<=0 || !square(numerator))continue;
   ++count;Big MQ=height(u,v,N);bool pass=rhs<powi(MQ,12);
   cout<<"x="<<u<<"/"<<v<<" M_Q="<<MQ<<" lower(H(Q))>upper(H(P))/4: "<<(pass?"PASS":"FAIL")<<"\n";
   assert(pass);
 }
 assert(count>0);cout<<"Exact saturation: "<<count<<" non-torsion x-coordinates; all excluded as proper divisors.\n";
 for(int p:{3,7}){int c=1;for(int x=0;x<p;++x)for(int y=0;y<p;++y)if((y*y-x*x*x+25*x)%p==0)++c;cout<<"#E(F_"<<p<<")="<<c<<"\n";assert(c==(p==3?4:8));}
 cout<<"All exact integer assertions PASS.\n";
}
