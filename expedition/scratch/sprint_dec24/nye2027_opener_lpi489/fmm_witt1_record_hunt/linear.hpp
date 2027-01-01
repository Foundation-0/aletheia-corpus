#pragma once
#include<bits/stdc++.h>
#include<cassert>
using namespace std;
using U=uint64_t;
using Term=array<unsigned,3>;
using Scheme=vector<Term>;
constexpr int N=15625;
#define BITS(i,x) for(unsigned rem##i=(x),i;rem##i&&((i=__builtin_ctz(rem##i)),1);rem##i&=rem##i-1)
struct Dice{
 U x;
 unsigned operator()(){U y=x+=0x9e3779b97f4a7c15ULL;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;return (y^(y>>31))>>32;}
 int draw(int n){return (U((*this)())*n)>>32;}
};
struct Shape {
 int m,n,p,d[3],stride[3],cells,l;
 Shape(int i,int j,int k):m(i),n(j),p(k),d{i*j,j*k,i*k},stride{d[1]*d[2],d[2],1},cells(d[0]*stride[0]),l(d[0]+d[1]+d[2]){assert(cells<=N);}
 vector<int> counts(const Scheme& s)const{
  vector<int>b(cells);
  for(auto f:s){
   for(int t=0;t<3;t++)assert(f[t] && !(f[t]>>d[t]));
   BITS(i,f[0])BITS(j,f[1])BITS(k,f[2])b[i*stride[0]+j*stride[1]+k]++;
  }
  for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++)
   assert((b[i*stride[0]+j*stride[1]+k]&1)==(i%n==j/p && k==i/n*p+j%p));
  return b;
 }
};
Scheme read(string path){int r,a,b,c;ifstream in(path);in>>r>>a>>b>>c;assert(in&&r>0);Scheme s(r);for(auto &f:s)in>>f[0]>>f[1]>>f[2];assert(in);return s;}
void dump(ostream&o,const Scheme &s){o<<"[";int i=0;for(auto a:s)o<<(i++?",[":"[")<<a[0]<<","<<a[1]<<","<<a[2]<<"]";o<<"]";}
template<class T> void arrayout(ostream&o,const T&v){o<<"[";int i=0;for(auto a:v)o<<(i++?",":"")<<a;o<<"]";}
struct Solve {
 int rank=0,vars=0;
 vector<int> cert;
 vector<int> lift;
};
struct Jac: Shape {
 int w,cols;vector<U> data;vector<int>b;
 Jac(const Shape&sh,const Scheme&s,int extra=0):Shape(sh),cols(l*s.size()+extra){
  w=(cols+64)/64;data.assign(cells*w,0);b=counts(s);
  for(int i=0;i<cells;i++)row(i)[0]=(b[i]>>1)&1;
  int h=0;
  for(auto f:s)for(int a=0;a<3;a++){
   int r=(a+1)%3,t=(a+2)%3;
   BITS(j,f[r])BITS(k,f[t]){
    int off=j*stride[r]+k*stride[t];
    for(int i=0;i<d[a];i++)set(off+i*stride[a],h+i+1);
   }
   h+=d[a];
  }
 }
 U *row(int i){return data.data()+i*w;}
 void set(int i,int col){row(i)[col/64]|=U(1)<<(col%64);}
 int slice(int h,int a,unsigned x){
  int r=(a+1)%3,t=(a+2)%3;
  for(int j=0;j<d[r];j++)for(int k=0;k<d[t];k++){
   ++h; BITS(i,x)set(i*stride[a]+j*stride[r]+k*stride[t],h);
  } assert(h<=cols);return h;
 }
 // Retain actual row additions only up to the first contradiction.
 Solve solve(const vector<int>&order={},bool full=true,bool sol=false){
  vector<int>idx(cols+1,-1),end(cells),seq,parents;
  vector<unsigned char>seen(cells);
  Solve ans;ans.vars=cols;bool trace=true;
  int n=order.size()?order.size():cells;
  for(int it=0;it<n;it++){
   int a=order.empty()?it:order[it];U*v=row(a);
   for(int k=w-1;k>=0;k--){
    while(v[k]){
     int j=64*k+63-__builtin_clzll(v[k]);
     if(!j){
      if(trace){
       seq.push_back(a);end[a]=parents.size();seen[a]=1;
       for(int t=(int)seq.size()-1;t>=0;--t)if(seen[seq[t]]){
        ans.cert.push_back(seq[t]);
        for(int z=t?end[seq[t-1]]:0;z<end[seq[t]];z++)seen[parents[z]]^=1;
       }
       sort(ans.cert.begin(),ans.cert.end());trace=false;
       if(!full)return ans;
      }
      goto done;
     }
     int i=idx[j];if(i<0){idx[j]=a;ans.rank++;goto done;}
     if(trace)parents.push_back(i);
     U*__restrict__ p=row(i);
     for(int z=0;z<=k;z++)v[z]^=p[z];
    }
   }
   done:if(trace){end[a]=parents.size();seq.push_back(a);}
  }
  if(ans.cert.empty()&&sol){
   vector<U>x(w,0);x[0]=1;ans.lift.resize(cols);
   for(int j=1;j<=cols;j++)if(idx[j]>=0){
    U v=0;for(int k=0;k<=j/64;k++)v^=row(idx[j])[k]&x[k];
    if(__builtin_parityll(v)){x[j/64]|=U(1)<<(j%64);ans.lift[j-1]=1;}
   }
  }
  return ans;
 }
 void verify(const vector<int>&c){
  assert(c.size()&&is_sorted(c.begin(),c.end())&&adjacent_find(c.begin(),c.end())==c.end());
  vector<U>v(w);v[0]=1;
  for(int i:c){assert(0<=i&&i<cells);for(int k=0;k<w;k++)v[k]^=row(i)[k];}
  assert(count(v.begin(),v.end(),U(0))==w);
 }
};
