#include <stdio.h>
#include <time.h>
#include <assert.h>
#include <string.h>
#define PC __builtin_popcount
#define FOR(i,x) for(int u##i=(x),i;u##i&&(i=__builtin_ctz(u##i),1);u##i&=u##i-1)
typedef unsigned long long Bits;
int n,a[24],g[24][24],fac[6],k,all,conn,wall,types[4],steps[25];
int betti(void){ // rank of triangle boundaries over F2
 static Bits base[276][5]; int id[24][24],r=0; char used[276]={0};
 for(int i=0;i<n;i++)FOR(j,a[i])if(i<j)id[i][j]=r++;
 for(int i=0;i<n;i++)FOR(j,a[i])if(i<j)FOR(l,a[i]&a[j])if(j<l){
  Bits t[5]={0};int e[]={id[i][j],id[i][l],id[j][l]};
  for(int w=0;w<3;w++)t[e[w]/64]|=1ULL<<(e[w]%64);
  for(int w=4;w>=0;w--)while(t[w]){
   int h=64*w+63-__builtin_clzll(t[w]);
   if(!used[h]){used[h]=1;memcpy(base[h],t,sizeof t);r--;goto next;}
   for(int b=0;b<=w;b++)t[b]^=base[h][b];
  }next:;
 }return r-n+1;
}
void sweep(int di){
 int m=0,t[24],s=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  int z=0;for(int h=0,b=1;h<k;b*=fac[h++])z+=((i/b+j/b)%fac[h])*b;
  if(di)z=(i/di^j/di)*di+(i+(i<di?j:-j)+n)%di;
  g[i][j]=z;if(!z&&i&&i<=j)t[m++]=(1<<i)|(1<<j);
 }
 for(int mask=1;mask<(1<<m);mask++){
  all++;s^=t[__builtin_ctz(mask)];
  for(int i=0;i<n;i++){a[i]=0;FOR(j,s)a[i]|=1<<g[i][j];}
  int v=1;for(int w=1;w;){int i=__builtin_ctz(w);w=(w|a[i])&~v;v|=a[i];}
  if(v!=(1<<n)-1)continue;
  conn++;int d=PC(s),tw=1,b[24]={0},ok=1;
  FOR(i,s){if((a[i]|(1<<i))==(s|1))tw++;if(4-2*d+3*PC(s&a[i])< -1)ok=0;}
  if(!ok)continue;
  wall++;int h=betti(),r=0;
  for(;;r++){
   for(int i=0;i<n;i++){b[i]=0;FOR(j,a[i])if(4-2*PC(a[i])+3*PC(a[i]&a[j])>=0)b[i]|=1<<j;}
   if(!r){int type=d+1==3*tw?1:0;
    if(d==4&&n>=7&&PC(b[0])==2){int x=b[0];FOR(i,b[0])x|=b[i];if(x==(s|1))type=2;}
    if(d==4&&n==9&&!b[0])type=3;
    assert(h==(type==3?4:!!type));types[type]++;}
   if(a[0]==b[0])break;
   memcpy(a,b,sizeof a);
  }steps[r]++;
 }
}
void rec(int p,int y){if(y>1){n=y;sweep(0);}
 for(int f=p==1?2:p;f*y<=24;f+=p){fac[k++]=f;rec(f,y*f);k--;}}
int main(void){clock_t start=clock();rec(1,1);for(n=6;n<=24;n+=2)sweep(n/2);
 assert(all==466390&&conn==373034&&wall==23706&&types[1]==689&&types[2]==267&&types[3]==6);
 n=8;for(int i=0;i<n;i++)a[i]=(1<<(i^1))|(1<<(i^2))|(1<<(i^4));
 FOR(i,a[0])assert(4-2*PC(a[0])+3*PC(a[0]&a[i])== -2);
 assert(betti()==5); puts("Cube at F=-2 has beta1=5");
 printf("masks %d connected %d F>=-1 %d beta1_zero %d blowups %d squares %d rook %d\n",all,conn,wall,types[0],types[1],types[2],types[3]);
 for(int i=0;i<25;i++)if(steps[i])printf("%d pruning rounds: %d\n",i,steps[i]);
 printf("CPU %.6fs\n",(double)(clock()-start)/CLOCKS_PER_SEC);}
