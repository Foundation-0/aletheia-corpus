// Equivariant Chevalley at rho, in prime characteristic.
#include<bits/stdc++.h>
using namespace std;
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
const int p=1000003;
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
      int z=accumulate(r.begin(),r.end(),0);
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
 vector<vector<int>> f(t,vector<int>(t));
 for(int j=0;j<t;j++){
   f[j][j]=U[j].num;
   for(int k=j;k>=0;k--)if(f[k][j]){
     if(j!=k)f[k][j]=(long long)f[k][j]*inv(U[j].ht-U[k].ht)%p;
     for(auto [a,d]:down[k])f[a][j]=(f[a][j]+d*f[k][j])%p;
   }
   assert(f[0][j]==1);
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
      array<int,3> o{a,b,c};
      do{
        num++;
        for(auto j:o)for(int l=0;l<n;l++)cout<<U[j].weight[l]<<" ";
        cout<<"\n";
      }while(next_permutation(o.begin(),o.end()));
    }
 }
 cerr<<"  tests "<<triples<<" rows "<<num<<endl;
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);init(argv[1]);
 for(int i=0;i<n;i++)if(argc==2||i+1==atoi(argv[2]))run(i);
}
