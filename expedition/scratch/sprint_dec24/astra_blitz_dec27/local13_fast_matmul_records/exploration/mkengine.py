from decimal import Decimal
src=open('structured.cpp').read()
def cut(a,b,s):
 global src
 src=src[:src.index(a)]+s+src[src.index(b,src.index(a)):]
cut('#include','using namespace', '''// Search in characteristic two. Publish only exact integer certificates.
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
''')
src=src.replace('int n,d[3],r;\nstring kind;', '''constexpr int n=4, d[3]={6,6,16}, r=22;
void require(bool ok,string reason){if(!ok)throw runtime_error(reason);}''')
src=src.replace('Term a[80]', 'Term a[24]').replace('[80][3][25]','[24][3][16]').replace('[25][25][25]','[6][6][16]').replace('[15625]', '[576]').replace('[5][5]', '[4][4]').replace('f[3][25]', 'f[3][16]')
cut('void init()', 'void trans(', '''// Coordinates above the diagonal, then full row-major output.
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
''')
src=src.replace(', ind[3][4][4],sgn[3][4][4]','')
src=src.replace('struct Signed{int v[24][3][16];};\nbool lift','''// One support-restricted Hensel step. Each present bit becomes
// 1 - 2e. Modulo four each active monomial contributes 1 - 2(e+f+g).
// Free variables are sampled. The final residual test is over Z.
bool lift''')
src=src.replace('void reduce(State &a){','// Merge summands sharing two factors and erase zero terms.\nvoid reduce(State &a){')
src=src.replace('void flip(State &a,Move m){','// x*y*z + x*v*w = x*(y+v)*z + x*v*(w+z) over F2.\nvoid flip(State &a,Move m){')
src=src.replace('void plus_step(State &a){','// Split one factor into two by adding a copy of another, then flip.\nvoid plus_step(State &a){')
cut('void dump(', ' for(int it=0;', '''void dump(const Signed &out,ostream &os){
 os<<"kk 4 22\\n";
 for(int l=0;l<r;l++){
  for(int s=0;s<3;s++)for(int i=0;i<d[s];i++)os<<out.v[l][s][i]<<(s==2&&i==15?'\\n':' ');
 }
}
// Integer thresholds floor(100000 exp(-20 delta / (20+17 j))).
// Values beyond the end round down to zero.
const int limits[6][61]={
'''+',\n'.join('{'+','.join(str(int(100000*Decimal(-20*i/(20+17*j)).exp())) for i in range(61))+'}' for j in range(6))+'''};
Signed walk(const Signed &seed,int key,int steps){
 gen.seed(key);
 State initA=parity(seed),best=initA,cur=initA;
 int hi=100000,low=nnz(best);Move v[900];Signed out{},winner{};
 int m=moves(cur,v);
 int flips=0,plus=0,gl=0,merges=0,lifts=0,last=-1;
''')
src=src.replace('atoi(argv[2])','steps').replace('if(k<10)trans(a,shears[pick(shears.size())]);','if(k<10){++gl;trans(a,shears[pick(shears.size())]);}').replace('continue;plus_step(a);','continue;++plus;plus_step(a);').replace('else {Move z','else {++flips;Move z').replace('   reduce(a);','   int before=a.r;reduce(a);merges+=before-a.r;')
cut('   cerr<<it<<" lift','  int diff=', '''   require(a.r==r,"unexpected new rank");
   ++lifts;last=it;hi=size+1000*a.r;winner=out;
  }
''')
src=src.replace('100000*exp(-diff/(1.0+((it/1000)%6)*0.85))','(diff>60?0:limits[(it/1000)%6][diff])')
src=src[:src.index('    cerr<<it<<" low')]+'''   }
  }
 }
 require(last>=0,"no lift");
 cout<<"seed "<<key<<" flips "<<flips<<" plus "<<plus<<" GL "<<gl<<" terms removed "<<merges<<" improving lifts "<<lifts<<" best step "<<last<<" nnz "<<hi-1000*r<<"\\n";
 return winner;
}
'''
open('core.inc','w').write(src)
