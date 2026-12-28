#include <bits/stdc++.h>
using namespace std;
using F=uint64_t;
using B=uint32_t;
const int D[3]={10,10,25};
int wt(F x){return __builtin_popcountll(x);}
F neg(F x){return (x<<32)|(x>>32);}
F canon(F x){return min(x,neg(x));}
F plusF(F x,F y){if(x&y)return 0; F z=x|y;return z&~neg(z);}
F signF(F x,int s){return s>0?x:neg(x);}
struct Term{F f[3];};
using State=array<Term,45>;
mt19937_64 gen;
int pick(int n){return gen()%n;}
int coef(F x,int i){return ((x>>i)&1)-int((x>>(i+32))&1);}
F atom(int i){return F(1)<<i;}
int index5[5][5];
struct Shear{int s,u,v;};
F shear(F x,int k,Shear g){
 auto [s,u,v]=g;
 if(k<2){
  if(k==1){swap(u,v);s=-s;}
  F y=0;
  for(int t=0;t<5;t++)if(t!=u&&t!=v){
   int i=index5[u][t],j=index5[v][t];
   int a=coef(x,abs(i)-1);
   if(a)y|=signF(atom(abs(j)-1),s*a*i*j);
  }
  return plusF(x,y);
 }
 // G^-1 W G
 B y=0,z=0;
 for(int t=0;t<5;t++){
  int a=coef(x,v*5+t);
  if(a){if(-s*a>0)y|=1U<<(u*5+t);else z|=1U<<(u*5+t);}
 }
 x=plusF(x,F(y)|(F(z)<<32));
 if(!x)return 0;
 y=z=0;
 for(int t=0;t<5;t++){
  int a=coef(x,5*t+u);
  if(a){if(s*a>0)y|=1U<<(5*t+v);else z|=1U<<(5*t+v);}
 }
 return plusF(x,F(y)|(F(z)<<32));
}
int nnz(const State& a){
 int n=0;for(auto &t:a)for(F x:t.f)n+=wt(x);return n;
}
struct Move{int i,j,s,sg;};
int moves(const State &a, Move *m){
 int n=0;
 for(int s=0;s<3;s++)for(int i=0;i<45;i++)for(int j=0;j<i;j++){
  auto x=a[i].f[s],y=a[j].f[s];
  if(canon(x)==canon(y))m[n++]={i,j,s,x==y?1:-1};
 }
 return n;
}
bool flip(State &a,Move m){
 auto [i,j,s,sg]=m;
 if(pick(2))swap(i,j);
 int b=(s+1)%3,c=(s+2)%3,k=pick(2)?1:-1;
 auto &x=a[i].f[b],&y=a[j].f[c];
 x=plusF(x,signF(a[j].f[b],k));y=plusF(y,signF(a[i].f[c],-sg*k));
 return x&&y;
}
void dump(const State &a,ostream &f){
 f<<"kk 5 45\n";
 for(auto &t:a){
  for(int s=0;s<3;s++)for(int j=0;j<D[s];j++)f<<coef(t.f[s],j)<<" ";
  f<<"\n";
 }
}
State read(){
 State a{};
 string name;int n,r;
 cin>>name>>n>>r;
 for(auto &t:a)for(int s=0;s<3;s++)for(int i=0;i<D[s];i++){
  int j;cin>>j;if(abs(j)>1||!cin)throw runtime_error("data");
  if(j)t.f[s]|=signF(atom(i),j);
 }
 return a;
}
int extra(const State &a){
 int e=0;
 for(int s=0;s<3;s++){
  F v[45];int d=0;
  for(auto &t:a){
   F x=canon(t.f[s]);if(wt(x)==1)continue;
   int i=0;while(i<d&&v[i]!=x)i++;
   if(i==d)v[d++]=x;
  }
  e+=d;
 }
 return e;
}
int main(int,char**argv){
 int idx=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)index5[i][j]=++idx,index5[j][i]=-idx;
 gen.seed(atoi(argv[1]));
 int penalty=atoi(argv[4]);
 State start=read(),best=start,cur=start;
 Move m[3100];int n=0;
 auto val=[&](const State &a){return nnz(a)+penalty*extra(a);};
 int low=100000,score=0;
 for(int it=0;it<atoi(argv[2]);it++){
  if(it%3000==0){cur=pick(3)?best:start;n=moves(cur,m);score=val(cur);}
  State a=cur;
  if(pick(10)==0){
   int u=pick(5),v=pick(4);if(v>=u)v++;
   Shear g{pick(2)?1:-1,u,v};
   bool ok=true;
   for(auto &t:a){
    for(int s=0;s<3;s++){t.f[s]=shear(t.f[s],s,g);if(!t.f[s]){ok=false;break;}}
    if(!ok)break;
   }
   if(!ok)continue;
  }else if(!n||!flip(a,m[pick(n)]))continue;
  int sc=val(a),diff=sc-score;
  int p=100000;
  for(int i=0;i<diff&&p;i++)p=p*(50+8*((it/3000)%6))/100;
  if(diff>0&&pick(100000)>=p)continue;
  score=sc;cur=a;n=moves(cur,m);
  if(sc<low){
   low=sc;best=cur;
   cerr<<it<<" "<<sc<<" nnz "<<nnz(cur)<<" lb "<<extra(cur)+20<<"\n";
   ofstream out(argv[3]);dump(cur,out);
  }
 }
}
