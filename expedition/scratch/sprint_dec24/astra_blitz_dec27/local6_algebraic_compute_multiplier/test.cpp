#include<cassert>
#include<bits/stdc++.h>
using namespace std;
using Term=array<int,3>;
using Scheme=array<Term,8>;
int t[4],d[256],a[65536],b[65536];
vector<int> v,cls[65536];
long long sl[128],tests[128],total,cost[64],liftable[64];int shown;
int add[65536];
void costs(){
fill(add,add+65536,30);add[(1<<1)|(1<<2)|(1<<4)|(1<<8)]=0;
for(int m=0;m<65536;m++)if(add[m]!=30){
for(int i=1;i<=15;i++)if(m>>i&1)for(int j=1;j<i;j++)if(m>>j&1){int n=m|1<<(i^j);add[n]=min(add[n],1+add[m]);}}
for(int m=65535;m>=0;m--)for(int i=1;i<=15;i++)add[m]=min(add[m],add[m|1<<i]);}
using Word=__uint128_t;
int best=100;
bool lift(Scheme s,int val){
 Word eq[64]={};int delta[64]={};int fr[8][3][4]={};int n=0;
 for(int r=0;r<8;r++){
 for(int i=0;i<3;i++)for(int j=0;j<4;j++)if(s[r][i]>>j&1){
 if(i<2&&j==__builtin_ctz(s[r][i]))continue;
 fr[r][i][j]=++n;}
 for(int i=0;i<4;i++)if(s[r][0]>>i&1)for(int j=0;j<4;j++)if(s[r][1]>>j&1)for(int k=0;k<4;k++)if(s[r][2]>>k&1){
 int h=(i*4+j)*4+k;delta[h]++;for(int g:{fr[r][0][i],fr[r][1][j],fr[r][2][k]})if(g)eq[h]|=Word(1)<<g;
 }}
 Word mat[100]={};
 for(int u=0;u<64;u++){
 if(delta[u]&2)eq[u]|=1;
 Word e=eq[u];
 while(e>1){int g=(e>>64)?127-__builtin_clzll(e>>64):63-__builtin_clzll(e);if(!mat[g]){mat[g]=e;break;}e^=mat[g];}
 if(e==1)return false;
 }
 static bool done=false;
 if(val!=19||done)return true;
 vector<int> freev;
 for(int i=1;i<=n;i++)if(!mat[i])freev.push_back(i);
 assert(freev.size()<20);
 for(int c=0;c<(1<<(int)freev.size());c++){
 Word sol=1;
 for(int j=0;j<(int)freev.size();j++)if(c>>j&1)sol|=Word(1)<<freev[j];
 for(int i=1;i<=n;i++)if(mat[i]){
 Word w=sol&mat[i];if(__builtin_parityll(w)^__builtin_parityll(w>>64))sol|=Word(1)<<i;}
 int F[3][8][4];
 for(int k=0;k<3;k++)for(int i=0;i<8;i++)for(int j=0;j<4;j++)
 F[k][i][j]=(s[i][k]>>j&1)?(fr[i][k][j]&&(sol>>fr[i][k][j]&1)?-1:1):0;
 bool exact=true;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){
 int h=0;for(int r=0;r<8;r++)h+=F[0][r][i]*F[1][r][j]*F[2][r][k];
 if(h!=((i^j)==k))exact=false;}
 if(!exact)continue;
 int score=4;
 for(int k=0;k<3;k++){
 using Vec=array<int,4>;
 set<Vec> basis,goal;
 auto norm=[](Vec p){for(int v:p)if(v){if(v<0)for(int&x:p)x=-x;break;}return p;};
 for(int i=0;i<4;i++){Vec p{};p[i]=1;basis.insert(p);}
 for(int r=0;r<8;r++){Vec p;copy_n(F[k][r],4,p.begin());goal.insert(norm(p));}
 for(;;){auto q=basis;
 for(Vec x:basis)for(Vec y:basis)for(int s:{-1,1}){Vec p;for(int i=0;i<4;i++)p[i]=x[i]+s*y[i];if(goal.count(norm(p)))q.insert(norm(p));}
 if(q==basis)break;
 basis=q;}
 if(!includes(basis.begin(),basis.end(),goal.begin(),goal.end())){score=100;break;}
 score+=basis.size()-4;
 }
 if(score>19)continue;
 for(int k=0;k<3;k++){for(int i=0;i<8;i++){for(int j=0;j<4;j++)cerr<<setw(3)<<F[k][i][j];cerr<<endl;}cerr<<endl;}done=true;break;
 }
 return true;
}
void process(int *orig,int *basis,int *index){
 total++;
 Scheme s;
 for(int i=0;i<8;i++)s[i]={a[orig[i]],b[orig[i]],0};
 for(int k=0;k<4;k++){int h=t[k];while(h){int g=__builtin_ctz(h);assert(basis[g]);h^=basis[g];int m=index[g];for(int i=0;i<8;i++)s[i][2]^=((m>>i)&1)<<k;}}
 int val=4;
 for(int i=0;i<3;i++){int m=0;for(auto p:s)m|=1<<p[i];val+=add[m];}
 cost[val]++;if(lift(s,val))liftable[val]++;
}
void enumerate(int *l,int m){
 int basis[16]={},index[16]={},orig[8];
 auto rec=[&](auto&&self,int j,int z)->void{
 if(z==8){process(orig,basis,index);return;}
 for(;j<=m-(8-z);j++){int h=l[j],idx=1<<z;while(h){int k=__builtin_ctz(h);if(basis[k]){h^=basis[k];idx^=index[k];}else{basis[k]=h;index[k]=idx;orig[z]=l[j];self(self,j+1,z+1);basis[k]=0;break;}}}
 };rec(rec,0,0);
}
int main(){
costs();for(int i=0;i<4;i++)for(int j=0;j<4;j++)t[i^j]|=1<<(4*i+j);
for(int x=1;x<=15;x++)for(int y=1;y<=15;y++){int h=0;for(int i=0;i<4;i++)if(x>>i&1)h|=y<<(4*i);
int u=h;for(int i=0;i<4;i++)if(u>>i&1)u^=t[i];cls[u].push_back(h);a[h]=x;b[h]=y;}
for(int i=1;i<65536;i++)if(cls[i].size())v.push_back(i);
auto rec=[&](auto&&self,int j,int z,int c)->void{
if(z==16){tests[c]++;if(c<8)return;int basis[16]={},n=0,l[32],m=0;
for(int i=0;i<z;i++)for(int g:cls[d[i]]){l[m++]=g;int h=g;while(h){int k=__builtin_ctz(h);if(basis[k])h^=basis[k];else{basis[k]=h;n++;break;}}}
if(n==8){sl[c]++;enumerate(l,m);}return;}
for(;j<(int)v.size();j++){int m=c;int x=v[j];bool ok=true;
for(int l=0;l<z;l++){int y=d[l]^x;if(y<x&&cls[y].size()){ok=false;break;}d[z+l]=y;m+=cls[y].size();}
if(ok)self(self,j+1,z*2,m);}
};
rec(rec,0,1,1);cout<<"total "<<total<<endl;for(int i=0;i<64;i++)if(cost[i])cout<<i<<" "<<cost[i]<<" "<<liftable[i]<<endl;}
