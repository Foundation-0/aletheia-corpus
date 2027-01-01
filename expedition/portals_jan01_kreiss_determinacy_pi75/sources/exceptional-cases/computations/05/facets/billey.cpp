
// Equivariant Chevalley at rho, in prime characteristic.
#include<bits/stdc++.h>
using namespace std;

struct Big {
 array<uint32_t,8> a{};
 Big(uint64_t x=0){a[0]=x;a[1]=x>>32;}
 Big operator+(const Big& b)const{
   Big t;uint64_t c=0;for(int i=0;i<8;i++){c+=uint64_t(a[i])+b.a[i];t.a[i]=c;c>>=32;}assert(!c);return t;
 }
 Big operator*(const Big& b)const{
   Big t;for(int i=0;i<8;i++)if(a[i]){
     uint64_t c=0;
     for(int j=0;j<8;j++){
       uint64_t v=uint64_t(a[i])*b.a[j]+c;
       if(i+j>=8){assert(!v);continue;}
       v+=t.a[i+j];t.a[i+j]=v;c=v>>32;
     }
     assert(c==0);
   }
   return t;
 }
 bool operator<(const Big& b)const{for(int i=7;i>=0;i--)if(a[i]!=b.a[i])return a[i]<b.a[i];return false;}
};
using vec=array<int,8>;
int n,det;
vec A[8],B[8];
int dot(vec x,vec y){return inner_product(x.begin(),x.end(),y.begin(),0);}
vec add(vec x,vec y,int a){for(int i=0;i<n;i++)x[i]+=a*y[i];return x;}
vec basis(int i){vec x{};x[i]=1;return x;}
vec lab(vec x){vec m{};for(int i=0;i<n;i++)m[i]=dot(x,A[i]);return m;}
vec wt(vec x){vec m{};for(int i=0;i<n;i++)m[i]=dot(x,B[i]);return m;}
vector<vec> roots;
void init(string group){
 n=group[1]-'0'; assert(n>=2&&n<=8);
 for(int i=0;i<n;i++)A[i][i]=2;
 for(int j=1;j<n;j++){
   int i=j-1;
   if(group[0]=='D'&&j==n-1)i=n-3;
   if(group[0]=='E'){if(j==1)i=3;if(j==2)i=0;}
   A[i][j]=A[j][i]=-1;
 }
 det=group[0]=='E'?9-n:group[0]=='D'?4:n+1;
 for(int i=0;i<n;i++){
   vec x{};bool done=false;
   for(int k=0;k<10000&&!done;k++){
     done=true;
     for(int j=0;j<n;j++){
       int diff=(i==j?det:0)-dot(A[j],x);
       if(diff>0){x[j]+=(diff+1)/2;done=false;}
     }
   }
   assert(lab(x)==add({},basis(i),det));B[i]=x;
 }
 set<vec>s;
 for(int i=0;i<n;i++)s.insert(basis(i));
 for(vec u:s)for(int j=0;j<n;j++)if(dot(u,A[j])<0)s.insert(add(u,basis(j),1));
 roots.assign(s.begin(),s.end());

}
#ifndef PRIME
#define PRIME 1000003
#endif
const int p=PRIME;
int inv(int t){assert(t>0);return t==1?1:(p-1LL*p/t*inv(p%t)%p)%p;}
struct point{int len,ht;vec weight,labels;int num,den;};
void run(int i){
 vector<point> U;
 set<vec> seen;
 vector<vec> v{basis(i)};
 seen.insert(v[0]);
 for(size_t j=0;j<v.size();j++)for(int k=0;k<n;k++)if(v[j][k]>0){
    vec w=add(v[j],A[k],-v[j][k]);
    if(seen.insert(w).second)v.push_back(w);
 }
 int N=0,h=0;
 for(auto u:v){
    vec m=wt(u); int ht=0;
    for(int j=0;j<n;j++){int diff=B[i][j]-m[j];assert(diff%det==0);ht+=diff/det;}
    int l=0,den=1,num=1;
    for(auto r:roots){
      int c=dot(u,r);
      if(c==0)continue;
      int z=0;for(int j=0;j<n;j++)z+=(j+1)*r[j];
      if(c<0){l++;num=(long long)num*z%p;}else z=p-z;
      den=(long long)den*z%p;
    }
    U.push_back({l,ht,m,u,num,inv(den)});
    N=max(N,l);h=max(h,ht);
 }
 int t=U.size();
 cerr<<i+1<<" n="<<t<<" dim="<<N<<" height="<<h<<endl;
 if(t>11000)throw runtime_error("supply a smaller node");
 map<vec,int> idx;
 vector<vector<pair<int,int>>> down(t);
 for(int j=0;j<t;j++){
   assert(j==0||U[j-1].len<=U[j].len);
   idx[U[j].labels]=j;
   for(vec r:roots){
     int c=dot(U[j].labels,r);
     if(c>=0)continue;
     int k=idx.at(add(U[j].labels,lab(r),-c));
     if(U[k].len+1==U[j].len)down[j].emplace_back(k,-c);
   }
 }
 vector<Big> deg(t); deg[0]=1;
 for(int j=1;j<t;j++)for(auto [a,d]:down[j])deg[j]=deg[j]+deg[a]*Big(d);
 auto bound=[&](int a,int b,int c){assert(deg.back()<deg[a]*deg[b]*deg[c]*Big(1000000000000ULL));};
 vector<vector<int>> f(t,vector<int>(t));
 array<vector<pair<int,int>>,8> updates;
 for(int k=0;k<t;k++)for(int s=0;s<n;s++)if(U[k].labels[s]>0){
   int a=idx.at(add(U[k].labels,A[s],-U[k].labels[s]));
   assert(U[a].len==U[k].len+1);
   updates[s].push_back({k,a});
 }
 for(int j=0;j<t;j++){
   vec a=U[j].labels;
   vector<pair<int,int>> w;
   vec H{};for(int h=0;h<n;h++)H[h]=h+1;
   while(a!=basis(i)){
     int s=0;while(a[s]>=0)++s;
     assert(H[s]>0);
     w.emplace_back(s,H[s]);
     H=add(H,A[s],-H[s]);
     a=add(a,A[s],-a[s]);
   }
   assert(int(w.size())==U[j].len);
   reverse(w.begin(),w.end());
   vector<int> X(t);X[0]=1;
   for(auto [s,d]:w)for(auto [a,b]:updates[s])if(X[a])X[b]=(X[b]+d*X[a])%p;
   for(int k=0;k<t;k++)f[k][j]=X[k];
   assert(f[j][j]==U[j].num);
 }
 map<pair<int,int>,vector<int>> by;
 for(int a=0;a<t;a++)by[{U[a].len,U[a].ht}].push_back(a);
 int triples=0,num=0;
 for(int a=0;a<t;a++)for(int b=a;b<t;b++){
    int k=N-U[a].len-U[b].len;if(k<U[b].len)break;
    auto it=by.find({k,h-U[a].ht-U[b].ht});if(it==by.end())continue;
    for(int c:it->second){
      if(c<b)continue;
      ++triples;
      long long acc=0;
      for(int j=c;j<t;j++)if(f[c][j]&&f[b][j]&&f[a][j])
        acc+=((long long)f[c][j]*f[b][j]%p)*((long long)f[a][j]*U[j].den%p);
      if(acc%p!=1)continue;
      bound(a,b,c);
      array<int,3> o{a,b,c};
      using tri=array<vec,3>;
      map<int,tri> ri;
      for(int j=0;j<3;j++)for(int k=0;k<n;k++)if(U[o[j]].labels[k]>0){
        auto refl=[&](int r,int l){return idx.at(add(U[r].labels,A[l],-U[r].labels[l]));};
        auto y=o;y[j]=refl(o[j],k);tri r{};
        for(int j2=0;j2<3;j2++)for(int k2=0;k2<n;k2++)if(U[y[j2]].labels[k2]<0){
            auto z=y;z[j2]=refl(y[j2],k2);
            int aa=z[0],bb=z[1],cc=z[2];
            long long a1=0;
            for(int i1=max({aa,bb,cc});i1<t;i1++)if(f[aa][i1]&&f[bb][i1]&&f[cc][i1])
              a1+=((long long)f[aa][i1]*f[bb][i1]%p)*((long long)f[cc][i1]*U[i1].den%p);
            r[j2][k2]=a1%p;
            bound(aa,bb,cc);
            assert(r[j2][k2]<100);
        }
        assert(r[j][k]==1);
        ri[n*j+k]=r;
      }
      cout<<"A ";for(auto x:o)for(int jt=0;jt<n;jt++)cout<<U[x].weight[jt]<<" ";cout<<"\n";
      auto out=[&](tri v){for(vec x:v)for(int h=0;h<n;h++)cout<<x[h]<<' ';};
      for(auto [_,v]:ri){cout<<"R ";out(v);cout<<"\n";}
      cout<<"F "<<i<<" ";
      for(int j=0;j<3;j++){
         vec labj=U[o[j]].labels;
         vector<int>word;
         while(labj!=basis(i)){
           int l=0;while(labj[l]>=0)++l;
           labj=add(labj,A[l],-labj[l]);word.push_back(l);
         }
         reverse(word.begin(),word.end());
         for(int l=0;l<n;l++){
            vec v=add({},basis(l),B[i][i]);v[i]-=B[l][i];
            for(int k:word)v=add(v,A[k],-v[k]);
            tri y{};y[j]=v;
            for(auto [key,r]:ri)if(key/n==j){
               for(int h=0;h<3;h++)y[h]=add(y[h],r[h],-v[key%n]);
            }
            out(y);
         }
      }
      cout<<"\n";
    }
 }
 cerr<<"ok"<<endl;
}
int main(int argc,char**argv){for(int z=2;z*z<=p;z++)assert(p%z);init(argv[1]);for(int j=0;j<n;j++)run(j);}
