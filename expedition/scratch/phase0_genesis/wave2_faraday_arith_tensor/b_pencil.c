#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include <stdlib.h>
typedef unsigned U;
enum {M=262144};
U pt[147],tanv[147][6],basis[18],dist[M],q[M],ok[M],hitr[9],bad[9],found[M];
long long sols[9],tests[9],paths[9];
U atom(int k){
 int u=k%3+1,v=k/3%7+1,w=k/21+1;
 U m=u*((v&1)+((v&2)<<1)+((v&4)<<2));
 return m*((w&1)+((w&2)<<5)+((w&4)<<10));
}
int reduce(U x){
 while(x){int i=__builtin_ctz(x); if(!basis[i])break;x^=basis[i];}return x;
}
void run(int k,int lo,U s,U c,int d){
 if(!ok[s]){
 tests[k]++;
 if(!reduce(c))ok[s]=1;
 }
 paths[k]++;
 if(k==6)return;
 for(int j=lo;j<147;j++){
 U y=s^pt[j];
 if(dist[y]!=k+1)continue;
 int l[6],n=0;
 for(int a=0;a<6;a++){
 int v=reduce(tanv[j][a]);
 if(v){int i=__builtin_ctz(v);basis[i]=v;l[n++]=i;}
 }
 run(k+1,j+1,y,c^(s&pt[j]),d+n);
 while(n)basis[l[--n]]=0;
 }
}
int main(){
 for(int i=0;i<147;i++){
 pt[i]=tanv[i][5]=atom(i);
 tanv[i][0]=atom(i+(i%3?-1:1));
 for(int j=1,f=3;j<=3;j+=2,f*=7){
  int h=(i/f)%7+1,p=__builtin_ctz(h),a=0;
  for(int k=0;k<3;k++)if(k!=p)tanv[i][j+a++]=atom(i+((1<<k)-h)*f);
 }
 }
 int n=1;
 for(int i=0;i<n;i++)for(int j=0;j<147;j++){
 U y=q[i]^pt[j];if(y&&!dist[y])dist[y]=dist[q[i]]+1,q[n++]=y;}
 run(0,0,0,0,0);
 for(int i=0;i<M;i++){
 int r=dist[i];hitr[r]++;
 if(!ok[i]){if(bad[r]++<12)printf("bad %d %04x\n",r,i);}
 }
 for(int i=0;i<8;i++)printf("rank %d %u paths %lld tests %lld bad %u\n",i,hitr[i],paths[i],tests[i],bad[i]);
 printf("cpu %ld / %ld\n",(long)clock(),(long)CLOCKS_PER_SEC);
}
