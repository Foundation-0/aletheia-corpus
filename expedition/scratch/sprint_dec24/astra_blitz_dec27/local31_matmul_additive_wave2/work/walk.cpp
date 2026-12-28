#include <cstdio>
#include <cstdint>
#include <algorithm>
using namespace std;
using u32=uint32_t;
struct M{int v[3];int& operator[](int i){return v[i];}};
int id(int i,int j){return i>j?id(j,i):(i==0?j:i==1?j+2:5);}
uint64_t seed=317;
u32 rand32(){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed>>26;}
int gen(int n){return (uint64_t(rand32())*n)>>32;}
u32 s[3][512];
u32 dup[3];
M terms[32];int N;
void add(int x,int r){
 auto &m=s[r][terms[x][r]];
 if(m)dup[r]|=m|(1u<<x);
 m|=1u<<x;
}
void del(int x,int r){
 auto &m=s[r][terms[x][r]];m^=1u<<x;
 dup[r]&=~(1u<<x);if(m && !(m&(m-1)))dup[r]&=~m;
}
void setM(int i,M a){terms[i]=a;for(int k=0;k<3;k++)add(i,k);}
void popM(int i){for(int k=0;k<3;k++)del(i,k);if(--N!=i){for(int k=0;k<3;k++)del(N,k);setM(i,terms[N]);}}
void flip(int x,int y,int a,int b){
 del(x,a);del(y,b);terms[x][a]^=terms[y][a];terms[y][b]^=terms[x][b];add(x,a);add(y,b);
 if(terms[x][a]==0 ||terms[y][b]==0){
 bool u=!terms[x][a],v=!terms[y][b];if(u&&v){popM(max(x,y));popM(min(x,y));}else popM(u?x:y);
 }
}
int choose(u32 m){
 int i=gen(N); u32 z=(m>>i);return z?i+__builtin_ctz(z):__builtin_ctz(m);
}
int main(int argc,char**argv){
 if(argc>1)seed=atoi(argv[1]);
 int best=40,found=0;
 for(int run=0;run<30000;run++){
 while(N)popM(N-1);
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)setM(N++,{1<<id(i,k),1<<id(k,j),1<<(3*i+j)});
 int last=0,interval=(run%4==0?200:run%4==1?2000:run%4==2?20000:5000);
 for(int step=1;step<=120000;step++){
 int r=gen(3);
 if(!dup[r])r=(r+1)%3;
 if(!dup[r])r=(r+1)%3;
 int a=(r+1)%3,b=(r+2)%3;
 if(!dup[r] || step-last>=interval){
 if(N>28)break;
 int x=gen(N),y=gen(N);r=gen(3);a=(r+1)%3;b=(r+2)%3;
 if(terms[x][r]==terms[y][r])continue;
 M extra=terms[y];extra[r]^=terms[x][r];setM(N++,extra);
 del(y,r);terms[y][r]=terms[x][r];add(y,r);
 flip(x,y,a,b);last=step;
 }else{
 int x=choose(dup[r]);u32 m=s[r][terms[x][r]]^(1u<<x);int y=choose(m);
 if(gen(2))swap(x,y);
 flip(x,y,a,b);
 }
 if(N<best){best=N;fprintf(stderr,"best %d %d %d\n",best,run,step);}
 if(N==15){
 for(int x=0;x<N;x++)printf("%d %d %d ",terms[x][0],terms[x][1],terms[x][2]);puts("");fflush(stdout);found++;
 break;
 last=step-interval+1;
 }
 }
 }
}
