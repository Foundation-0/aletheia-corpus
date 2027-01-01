#define main origmain
#include "lift.c"
#undef main
int rep[M],ns[M],list[M],pa[M],nt[M],idx[M],nc;
unsigned short hits[40][M],dir[40][17];
U op(int i,int j){
 U y=0;
 if(j<4){int t=1<<j;U mask=65535/(1+(1<<t));return i^((i&mask)<<t);}
 if(j<8){int t=1<<(j-4);U mask=65535/(1+(1<<t));return ((i&mask)<<t)|(i>>t&mask);}
 int t=1<<(j-8);
 for(int a=0;a<16;a++)if(i>>a&1)y|=1<<(((a>>1^a)&t)?a^(3*t):a);
 return y;
}
void fib(int k,int lo,U s,U c,int d){
 if(rep[s]==s){
  int id=idx[s];dir[id][d]++;int m=1;list[0]=c;
  for(int i=0;i<16;i++)if(basis[i]){
   for(int a=0;a<m;a++)list[a+m]=list[a]^basis[i];m*=2;
  }
  for(int i=0;i<m;i++)hits[id][list[i]]++;
  nt[s]++;
 }
 if(k==6)return;
 for(int j=lo;j<81;j++){
 U y=s^pt[j];
 if(dist[y]!=k+1)continue;
 int l[5],n=0;
 for(int a=0;a<5;a++){
 int v=reduce(tanv[j][a]);
 if(v){int i=__builtin_ctz(v);basis[i]=v;l[n++]=i;}
 }
 fib(k+1,j+1,y,c^(s&pt[j]),d+n);
 while(n)basis[l[--n]]=0;
 }
}
int main(){
 for(int i=0;i<81;i++){
 pt[i]=tanv[i][4]=atom(i);
 for(int j=0,f=1;j<4;j++,f*=3)tanv[i][j]=atom(i+(i/f%3?-1:1)*f);
 }
 int n=1;
 for(int i=0;i<n;i++)for(int j=0;j<81;j++){
 U y=q[i]^pt[j];if(y&&!dist[y])dist[y]=dist[q[i]]+1,q[n++]=y;}
 for(int i=1;i<M;i++)if(!rep[i]){
 rep[i]=i;pa[0]=i;int m=1;
 for(int a=0;a<m;a++)for(int j=0;j<11;j++){
 U y=op(pa[a],j);if(!rep[y])rep[y]=i,pa[m++]=y;}
 ns[i]=m;idx[i]=++nc;
 }
 fib(0,0,0,0,0);
 for(int i=0;i<M;i++)if(ns[i]){
 int j=idx[i],w=0;
 for(int a=0;a<M;a++)w+=!!hits[j][a];
 printf("%04x r=%d #=%d sols=%d lift=%d",i,dist[i],ns[i],nt[i],w);
 for(int a=0;a<=16;a++)if(dir[j][a])printf(" d%d:%d",a,dir[j][a]);puts("");
 }
 for(int x=0;x<M;x++)if(!hits[idx[0x660]][x])printf("missing %04x\n",x);
 printf("cpu %ld / %ld\n",(long)clock(),(long)CLOCKS_PER_SEC);
}
