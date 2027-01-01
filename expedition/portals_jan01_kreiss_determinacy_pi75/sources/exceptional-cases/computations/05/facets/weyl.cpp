#include <bits/stdc++.h>
using namespace std;
using ll=long long;using V=array<int,7>;using M=array<V,7>;
V add(V x,V y,int c=1){for(int i=0;i<7;i++)x[i]+=c*y[i];return x;}
int dot(V x,V y){return inner_product(x.begin(),x.end(),y.begin(),0);}
M C{},B{};
V rho{1,1,1,1,1,1,1};
V mat(M const&a,V x){V y;for(int i=0;i<7;i++)y[i]=dot(a[i],x);return y;}
int norm(V x){return dot(x,mat(B,x));}
struct Word{M a{};V s{};int h=0;int sign=1;};
vector<Word> W(1);
void init(int limit){
 for(int i=0;i<7;i++)C[i][i]=2;
 for(auto [i,j]:{pair<int,int>{0,2},{1,3},{2,3},{3,4},{4,5},{5,6}})C[i][j]=C[j][i]=-1;
 for(int i=0;i<7;i++){
   V x{};x[i]=2;
   while(mat(C,B[i])!=x){
     V y=mat(C,B[i]);int j=0;while(y[j]>=x[j])++j;B[i][j]++;
   }
 }
 set<V> seen{{}};
 for(size_t k=0;k<W.size();k++){
   Word w=W[k];
   for(int i=0;i<7;i++){
     int d=1-dot(C[i],w.s);
     if(d<=0||d+w.h>limit)continue;
     V s=w.s;s[i]+=d;
     if(!seen.insert(s).second)continue;
     Word v=w;v.s=s;v.sign=-v.sign;v.h+=d;
     v.a[i][i]++;
     for(int j=0;j<7;j++)v.a[i]=add(v.a[i],w.a[j],-C[i][j]);
     for(int x:v.a[i])assert(x>=0);
     assert(mat(v.a,rho)==v.s);W.push_back(v);
   }
 }
 for(auto&w:W)assert(norm(add(rho,mat(C,w.s),-1))==norm(rho));
 sort(W.begin(),W.end(),[](auto&x,auto&y){return x.h<y.h;});
}
V dom(V z){
 for(int j=0;j<7;)if(z[j]<0){z=add(z,C[j],-z[j]);j=0;}else j++;
 return z;
}
map<V,ll> cache1;V m;
ll multi(V z){
 z=dom(z);if(z==m)return 1;
 for(int x:mat(B,add(m,z,-1))){if(x<0)return 0;assert(x%2==0);}
 auto it=cache1.find(z);if(it!=cache1.end())return it->second;
 int d=(norm(m)-norm(z))/4;assert(d>0);
 ll c=0;
 for(auto&w:W){
    if(w.h>d)break;
    if(!w.h||w.h+dot(z,w.s)>d)continue;
    c-=w.sign*multi(add(z,mat(C,w.s)));
 }
 assert(c>0);return cache1[z]=c;
}
int main(){
 init(0);
 map<V,vector<pair<V,V>>> tasks;
 int limit=0,n=0;
 while(true){
   array<V,3>a{};
   if(!(cin>>a[0][0]))break;
   for(int j=1;j<21;j++){cin>>a[j/7][j%7];assert(cin.good());}
   for(auto&x:a)for(int y:x)assert(y>=0);
   for(int x:mat(B,add(add(a[0],a[1]),a[2])))assert(!(x%2));
   sort(a.begin(),a.end(),[](V x,V y){return pair(norm(x),x)<pair(norm(y),y);});
   tasks[a[0]].emplace_back(a[1],a[2]);limit=max(limit,norm(a[0])/4);n++;
 }
 init(limit);
 cerr<<"limit "<<limit<<" words "<<W.size()<<" groups "<<tasks.size()<<endl;
 int done=0;ll maximum=0;
 map<ll,int>hist;
 for(auto&t:tasks){
   m=t.first;cache1.clear();
   for(auto [x,y]:t.second){
     int d=norm(m)-norm(add(y,x,-1));assert(d>=0&&d%4==0);d/=4;
     V X=add(x,rho),Y=add(y,rho);
     ll c=0;
     for(auto&w:W){
       if(w.h>d)break;
       if(w.h+dot(w.s,y)>d)continue;
       V a=mat(w.a,X);
       if(dot(Y,a)>d)continue;
       c+=w.sign*multi(add(add(y,x,-1),mat(C,a)));
     }
     assert(c>0);maximum=max(maximum,c);hist[c]++;
     if(++done%10000==0)cerr<<done<<endl;
   }
 }
 assert(done==n&&n);
 cout<<"positive "<<done<<" highest "<<maximum<<endl;
 for(auto [x,y]:hist)cout<<x<<" "<<y<<endl;
}
