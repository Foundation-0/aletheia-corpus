#include <bits/stdc++.h>
using namespace std;
int n,r,d[3];int id[5][5];int P;
using V=array<int,4>;
struct Term{int f[3][16];};
using T=array<Term,32>;
int rem(int x){return (x%P+P+1)%P-1;}
T src;
vector<V> points;
V p[4],q[4];
int best=99999,nb=0,bestlb=9999;
int dot(V a,V b){int v=0;for(int i=0;i<n;i++)v+=a[i]*b[i];return rem(v);}
void dump(const T &w,ostream &f){
 f<<"ss "<<n<<" "<<r<<"\n";for(int l=0;l<r;l++){
  for(int s=0;s<3;s++)for(int j=0;j<d[s];j++)f<<w[l].f[s][j]<<" ";
  f<<"\n";
 }
}
string name;
int stats(const T &w){
 int lb=0,total=0;
 for(int s=0;s<3;s++){
  set<long> v;
  for(int l=0;l<r;l++){
   long a=0;int c=0;
   for(int j=0;j<d[s];j++){int x=w[l].f[s][j];a=3*a+x;c+=x!=0;}
   total+=c;if(c>1)v.insert(abs(a));
  }
  lb+=v.size();
 }
 lb+=r-n*n;
 if(total<best||lb<bestlb){
  cerr<<nb<<" "<<total<<" "<<lb<<" ";
  for(int i=0;i<n;i++){for(int j=0;j<n;j++)cerr<<"-0+"[1+p[i][j]];cerr<<" ";}
  cerr<<"\n";
  if(total<best){best=total;ofstream os(name+".min");dump(w,os);}
  if(lb<bestlb){bestlb=lb;ofstream os(name+".lb");dump(w,os);}
 }
 return total;
}
void explore(int k,int lo){
 if(k<n){for(int i=lo;i<(int)points.size();i++){p[k]=points[i];explore(k+1,i+1);}return;}
 int mask=0;
 for(auto &x:points){
  int t=-1,c=0;
  for(int i=0;i<n;i++){
   int a=dot(x,p[i]);if(!a)continue;
   if(t>=0){t=-2;break;}
   t=i;c=a;
  }
  if(t>=0){
   mask|=1<<t;
   for(int i=0;i<n;i++)q[t][i]=x[i]*c;
  }
 }
 if(mask!=(1<<n)-1)return;
 nb++;
 T w{};
 for(int l=0;l<r;l++)for(int s=0;s<3;s++){
  auto a=s==0?p:q,b=s==1?q:p;
  for(int i=0;i<n;i++)for(int j=s==2?0:i;j<n;j++){
   auto c=src[l].f[s][s==2?i*n+j:id[i][j]];
   if(!c)continue;
   for(int u=0;u<n;u++)if(a[u][i])for(int v=0;v<n;v++)
    w[l].f[s][s==2?u*n+v:id[u][v]]+=c*a[u][i]*b[v][j];
  }
  for(int j=0;j<d[s];j++)w[l].f[s][j]=rem(w[l].f[s][j]);
 }
 if(n==3){cout<<nb<<" ";for(int i=0;i<n;i++)for(int j=0;j<n;j++)cout<<p[i][j]<<" ";cout<<"\n";dump(w,cout);}stats(w);
}
int main(int,char**argv){
 cin>>name>>n>>r;
 name=argv[1];P=atoi(argv[2]);
 int cnt=0;for(int i=0;i<n;i++)for(int j=i;j<n;j++)id[i][j]=id[j][i]=cnt++;
 d[0]=d[1]=cnt;d[2]=n*n;
 for(int l=0;l<r;l++)for(int s=0;s<3;s++)for(int j=0;j<d[s];j++){int t;cin>>t;src[l].f[s][j]=rem(t);}
 for(int x=0;x<(n==4?81:27);x++){
  V v={};int y=x,sg=0;
  for(int i=0;i<n;i++){v[i]=y%3-1;y/=3;if(v[i]&&!sg)sg=v[i];if(P==2&&v[i]<0)sg=-1;}
  if(sg==1)points.push_back(v);
 }
 explore(0,0);cerr<<nb<<" bases\n";
}
