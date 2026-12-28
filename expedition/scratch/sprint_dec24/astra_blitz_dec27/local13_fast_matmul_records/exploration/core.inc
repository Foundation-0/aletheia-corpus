// Search in characteristic two. Publish only exact integer certificates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using B=uint32_t;
int wt(B x){return __builtin_popcount(x);}
B one(int i){return B(1)<<i;}
int take(B &x){int i=__builtin_ctz(x);x&=x-1;return i;}
struct Term{B f[3];};
struct State{int r;Term a[24];};
constexpr int n=4, d[3]={6,6,16}, r=22;
void require(bool ok,string reason){if(!ok)throw runtime_error(reason);}
int T[6][6][16];
struct Transform{B f[3][16];};
vector<Transform> shears;
// Coordinates above the diagonal, then full row-major output.
// Elementary G = I + t E_uv acts by (G A G^T, G^-T B G^-1).
// Pulling the result back by G^-1 and G keeps the tensor fixed.
struct Signed{int v[24][3][16];};
using Matrix = array<array<int,4>,4>;
int pairID(int i,int j){return i*(7-i)/2+j-i-1;}
int entry(int i,int j,int x){
 if(i==j)return 0;
 if(i>j)return -entry(j,i,x);
 return pairID(i,j)==x;
}
void init(){
 for(int i=0;i<n;i++)for(int k=0;k<n;k++)for(int j=0;j<n;j++)
  for(int x=0;x<6;x++)for(int y=0;y<6;y++)
  T[x][y][i*n+j]+=entry(i,k,x)*entry(k,j,y);
 for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v){
  Transform g{};
  for(int s=0;s<3;s++){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    if(s!=2&&i>=j)continue;
    B &x=g.f[s][s==2?4*i+j:pairID(i,j)];
    auto add=[&](int a,int b){
     if(s==2)x^=one(4*a+b);
     else if(a!=b)x^=one(pairID(min(a,b),max(a,b)));
    };
    add(i,j);
    int p=s==0?u:v,q=s==0?v:u;
    bool a=i==p,b=j==(s==2?u:p);
    if(a)add(q,j);
    if(b)add(i,s==2?v:q);
    if(a&&b)add(q,s==2?v:q);
   }
  }
  shears.push_back(g);
 }
}
Signed read_seed(){
 string tag;int dim=0,count=0;cin>>tag>>dim>>count;
 require(tag=="kk"&&dim==n&&count==r,"reference header");
 Signed out{};
 for(int i=0;i<r;i++)for(int s=0;s<3;s++)for(int j=0;j<d[s];j++){
  int k=0;cin>>k;require(cin&&-2<=k&&k<=2,"coefficient");out.v[i][s][j]=k;
 }
 string extra;require(!(cin>>extra),"trailing data");
 return out;
}
State parity(const Signed &x){
 State a{};a.r=r;
 for(int l=0;l<r;l++)for(int s=0;s<3;s++)for(int j=0;j<d[s];j++)
 if(x.v[l][s][j]%2)a.a[l].f[s]|=one(j);
 return a;
}
void trans(State &a,const Transform &g){
 for(int l=0;l<a.r;l++)for(int s=0;s<3;s++){
  B x=a.a[l].f[s],y=0;while(x)y^=g.f[s][take(x)];a.a[l].f[s]=y;
 }
}
mt19937_64 gen;
int pick(int m){return gen()%m;}
int nnz(const State &a){
 int v=0;for(int i=0;i<a.r;i++)for(B x:a.a[i].f)v+=wt(x);return v;
}
// Merge summands sharing two factors and erase zero terms.
void reduce(State &a){
 for(int i=0;i<a.r;i++){
  if(!a.a[i].f[0]||!a.a[i].f[1]||!a.a[i].f[2]){a.a[i--]=a.a[--a.r];continue;}
  for(int j=0;j<i;j++){
   int t=-1;
   for(int s=0;s<3;s++)if(a.a[i].f[s]!=a.a[j].f[s]){if(t>=0){t=-2;break;}t=s;}
   if(t>=-1){
    if(t==-1)t=0;
    a.a[j].f[t]^=a.a[i].f[t];a.a[i]=a.a[--a.r];i=j-1;break;
   }
  }
 }
}
struct Move{int i,j,s;};
int moves(const State &a,Move *v){
 int l=0;
 for(int i=0;i<a.r;i++)for(int j=0;j<i;j++)for(int s=0;s<3;s++)
  if(a.a[i].f[s]==a.a[j].f[s])v[l++]={i,j,s};
 return l;
}
// x*y*z + x*v*w = x*(y+v)*z + x*v*(w+z) over F2.
void flip(State &a,Move m){
 int b=(m.s+1)%3,c=(m.s+2)%3;
 a.a[m.i].f[b]^=a.a[m.j].f[b];a.a[m.j].f[c]^=a.a[m.i].f[c];
}
// Split one factor into two by adding a copy of another, then flip.
void plus_step(State &a){
 int i=pick(a.r),j=pick(a.r-1);if(j>=i)j++;
 int s=pick(3);
 a.a[a.r]=a.a[i];a.a[a.r++].f[s]^=a.a[j].f[s];
 a.a[i].f[s]=a.a[j].f[s];flip(a,{i,j,s});
}
constexpr int MAXV=1024;
struct Row{
 uint64_t a[MAXV/64];
 void toggle(int i){a[i/64]^=1ULL<<(i%64);}
 int test(int i)const{return (a[i/64]>>(i%64))&1;}
};
// One support-restricted Hensel step. Each present bit becomes
// 1 - 2e. Modulo four each active monomial contributes 1 - 2(e+f+g).
// Free variables are sampled. The final residual test is over Z.
bool lift(const State &a,Signed &out){
 static Row system[576],basis[MAXV];
 static int residual[576],index[24][3][16];
 int nvar=nnz(a),count=d[0]*d[1]*d[2];
 if(nvar>=MAXV)return false;
 int words=nvar/64+1;
 bool piv[MAXV]={};
 for(int i=0;i<count;i++)memset(system[i].a,0,words*8);
 int q=0;
 for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++)residual[q++]=-T[i][j][k];
 int id=0;
 for(int l=0;l<a.r;l++){
  const B *f=a.a[l].f;
  for(int s=0;s<3;s++)for(B w=f[s];w;)index[l][s][take(w)]=id++;
  for(B x=f[0];x;){int i=take(x);for(B y=f[1];y;){int j=take(y);for(B z=f[2];z;){
   int k=take(z),h=(i*d[1]+j)*d[2]+k;residual[h]++;
   system[h].toggle(index[l][0][i]);system[h].toggle(index[l][1][j]);system[h].toggle(index[l][2][k]);
  }}}
 }
 for(int h=0;h<count;h++){
  Row &w=system[h];
  if(residual[h]%2)throw runtime_error("parity");
  if((residual[h]/2)%2)w.toggle(nvar);
  for(int p=0;p<words;p++){
   while(w.a[p]){
    int col=64*p+__builtin_ctzll(w.a[p]);
    if(col==nvar)return false;
    if(!piv[col]){
     piv[col]=true;memcpy(basis[col].a,w.a,8*words);goto next;
    }
    for(int k=p;k<words;k++)w.a[k]^=basis[col].a[k];
   }
  }
  next:;
 }
 for(int trial=0;trial<6;trial++){
  Row sol{};sol.toggle(nvar);
  for(int i=nvar-1;i>=0;i--){
   if(!piv[i]){if(trial&&pick(2))sol.toggle(i);continue;}
   int v=0;for(int k=i/64;k<words;k++)v^=__builtin_parityll(basis[i].a[k]&sol.a[k]);
   if(v)sol.toggle(i);
  }
  q=0;
  for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++)residual[q++]=-T[i][j][k];
  for(int l=0;l<a.r;l++){
   const B *f=a.a[l].f;
   for(int s=0;s<3;s++)for(int i=0;i<d[s];i++)out.v[l][s][i]=!(f[s]&one(i))?0:1-2*sol.test(index[l][s][i]);
   for(B x=f[0];x;){int i=take(x);for(B y=f[1];y;){int j=take(y);for(B z=f[2];z;){
    int k=take(z);residual[(i*d[1]+j)*d[2]+k]+=out.v[l][0][i]*out.v[l][1][j]*out.v[l][2][k];
   }}}
  }
  if(all_of(residual,residual+count,[](int x){return !x;}))return true;
 }
 return false;
}
void dump(const Signed &out,ostream &os){
 os<<"kk 4 22\n";
 for(int l=0;l<r;l++){
  for(int s=0;s<3;s++)for(int i=0;i<d[s];i++)os<<out.v[l][s][i]<<(s==2&&i==15?'\n':' ');
 }
}
// Integer thresholds floor(100000 exp(-20 delta / (20+17 j))).
// Values beyond the end round down to zero.
const int limits[6][61]={
{100000,36787,13533,4978,1831,673,247,91,33,12,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
{100000,58243,33922,19757,11507,6702,3903,2273,1324,771,449,261,152,88,51,30,17,10,5,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
{100000,69047,47676,32919,22730,15694,10836,7482,5166,3567,2463,1700,1174,810,559,386,266,184,127,87,60,41,28,19,13,9,6,4,3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
{100000,75450,56928,42952,32408,24452,18449,13920,10502,7924,5979,4511,3403,2568,1937,1462,1103,832,627,473,357,269,203,153,115,87,65,49,37,28,21,16,12,9,6,5,3,2,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
{100000,79670,63473,50569,40289,32098,25572,20374,16232,12932,10303,8208,6539,5210,4151,3307,2634,2099,1672,1332,1061,845,673,536,427,340,271,216,172,137,109,87,69,55,44,35,27,22,17,14,11,8,7,5,4,3,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0},
{100000,82656,68321,56471,46677,38582,31890,26359,21788,18009,14885,12304,10170,8406,6948,5743,4747,3923,3243,2680,2215,1831,1513,1251,1034,854,706,584,482,399,329,272,225,186,153,127,105,86,71,59,49,40,33,27,22,18,15,12,10,8,7,6,4,4,3,2,2,1,1,1,1}};
Signed walk(const Signed &seed,int key,int steps){
 gen.seed(key);
 State initA=parity(seed),best=initA,cur=initA;
 int hi=100000,low=nnz(best);Move v[900];Signed out{},winner{};
 int m=moves(cur,v);
 int flips=0,plus=0,gl=0,merges=0,lifts=0,last=-1;
 for(int it=0;it<=steps;it++){
  if(it%1000==0){cur=pick(2)?initA:best;m=moves(cur,v);}
  State a=cur;
  int k=pick(100);
  if(it){
   if(k<10){++gl;trans(a,shears[pick(shears.size())]);}
   else if(k<13||!m){if(a.r>=r+2)continue;++plus;plus_step(a);}
   else {++flips;Move z=v[pick(m)];if(pick(2))swap(z.i,z.j);flip(a,z);}
   int before=a.r;reduce(a);merges+=before-a.r;
  }
  int size=nnz(a);
  if(a.r<=r&&size+1000*a.r<hi&&(size<=low+20||it%100==0)&&lift(a,out)){
   require(a.r==r,"unexpected new rank");
   ++lifts;last=it;hi=size+1000*a.r;winner=out;
  }
  int diff=size-nnz(cur)+(a.r-cur.r)*12;
  if(diff<=0||pick(100000)<(diff>60?0:limits[(it/1000)%6][diff])){
   cur=a;m=moves(cur,v);
   if(a.r<best.r||(a.r==best.r&&size<low)){
    best=a;low=size;
   }
  }
 }
 require(last>=0,"no lift");
 cout<<"seed "<<key<<" flips "<<flips<<" plus "<<plus<<" GL "<<gl<<" terms removed "<<merges<<" improving lifts "<<lifts<<" best step "<<last<<" nnz "<<hi-1000*r<<"\n";
 return winner;
}
