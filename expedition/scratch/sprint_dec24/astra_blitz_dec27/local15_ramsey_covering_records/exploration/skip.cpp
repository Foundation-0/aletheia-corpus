#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,q,typ[8],C[60][60],idx[60][60];
U masks[8][60];
int pc(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
U f(int i){return 1ULL<<i;}
mt19937 engine(3351); uint64_t draws=0; uint32_t rng(){ ++draws; return engine();}
int cost(int i,int j,int c){
 U *a=masks[c],x=a[i],y=a[j],z=x&y;
 if(typ[c]==3)return pc(z);
 int t=0;
 if(typ[c]==4){
  for(;x;x&=x-1)t+=pc(a[bit(x)]&y);
 }else{
  while(z){int l=bit(z);z&=z-1;t+=pc(a[l]&z);}
 }
 return t;
}
struct Edge{int i,j;};
struct Orb{vector<Edge> edges;int val;};
vector<Orb> orb;
int conv[60][8];
int setv(Orb& o,int c){
 int t=0;
 for(int h=0;h<(int)o.edges.size();h++){
  auto [i,j]=o.edges[h];
  int k=C[i][j],l=conv[h][c];
  if(k>=0){
   masks[k][i]^=f(j);masks[k][j]^=f(i);
   t-=cost(i,j,k);
  }
  t+=cost(i,j,l);
  masks[l][i]^=f(j);masks[l][j]^=f(i);
  C[i][j]=C[j][i]=l;
 }
 o.val=c;return t;
}
int best=INT_MAX;
void print(int rep,int it,int val,vector<int>& perm,int rot){
 cout<<"rep "<<rep<<" step "<<it<<" cost "<<val<<" rot "<<rot<<" perm";
 for(int i:perm)cout<<" "<<i;
 cout<<" colors ";for(auto&o:orb)cout<<o.val;
 cout<<endl;
 if(!val){
  for(int i=0;i<n;i++){
   for(int j=0;j<n;j++)cout<<(i==j?'-':char('0'+C[i][j]));cout<<endl;
  }
  exit(0);
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);q=strlen(argv[2]);for(int i=0;i<q;i++)typ[i]=argv[2][i]-'0';
 int H=atoi(argv[3]),reps=atoi(argv[4]);
 for(int rep=0;rep<reps;rep++){
  vector<int> perm;
  if(rep==2236)cerr<<draws<<endl;
  int p=argc>5?atoi(argv[5]):1+rng()%min(12,n/2);
  int fixed=n%p;
  while(perm.size()+p<=n-fixed){
   int l=perm.size();for(int i=0;i<p;i++)perm.push_back(l+(i+1)%p);
  }
  while((int)perm.size()<n){
   int l=perm.size(),s=1;
   for(int u=min(p,n-l);u>1;u--)if(p%u==0&&rng()%2==0){s=u;break;}
   for(int i=0;i<s;i++)perm.push_back(l+(i+1)%s);
  }
  memset(idx,-1,sizeof idx);memset(C,-1,sizeof C);memset(masks,0,sizeof masks);
  orb.clear();
  int rot=0;
  if(p%3==0)rot=3;
  if(!rot&&p%2==0&&rng()%2==0)rot=2;
  for(int i=0;i<60;i++)for(int j=0;j<q;j++){
   int z=j;
   if(rot==3&&j<3)z=(j+i)%3;
   if(rot==2&&(i&1)&&typ[j]==typ[j^1])z=j^1;
   conv[i][j]=z;
  }
  int val=0;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(idx[i][j]<0){
   Orb o;int x=i,y=j;
   do{
    idx[x][y]=idx[y][x]=orb.size();
    o.edges.push_back({x,y});x=perm[x];y=perm[y];
   }while(idx[x][y]<0);
   if(rot&&o.edges.size()%rot!=0){
    for(auto e:o.edges){
     Orb one;one.edges.push_back(e);val+=setv(one,rng()%q);orb.push_back(one);
    }
   }else{val+=setv(o,rng()%q);orb.push_back(o);}
  }
  double T0=0.65*p,Tf=0.052*p;
  double factor=pow(Tf/T0,1./H);
  for(int it=0;it<H;it++){
   T0*=factor;
   auto &o=orb[rng()%orb.size()];int old=o.val,c=(old+1+rng()%(q-1))%q;
   int d=setv(o,c);
   if(d<=0||rng()<exp(-d/T0)*4294967296.)val+=d;
   else setv(o,old);
   if(val<best){best=val;if(val<=200)print(rep,it,val,perm,rot);}
  }
 }
}
