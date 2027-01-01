#include <stdint.h>
#include <stdio.h>
#include <time.h>
#include <stdlib.h>
typedef unsigned U;
enum {M=65536};
U pt[81],tanv[81][5],basis[16],dist[M],q[M],ok[M],hitr[9],bad[9],found[M];
long long sols[9],tests[9],paths[9];
U atom(int k){
 U v=1;
 for(int i=0;i<4;i++,k/=3) v=(k%3!=1?v:0)|(k%3?v<<(1<<i):0);
 return v;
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
 for(int j=lo;j<81;j++){
 U y=s^pt[j];
 if(dist[y]!=k+1)continue;
 int l[5],n=0;
 for(int a=0;a<5;a++){
 int v=reduce(tanv[j][a]);
 if(v){int i=__builtin_ctz(v);basis[i]=v;l[n++]=i;}
 }
 run(k+1,j+1,y,c^(s&pt[j]),d+n);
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
 run(0,0,0,0,0);
 for(int i=0;i<M;i++){
 int r=dist[i];hitr[r]++;
 if(!ok[i]){if(bad[r]++<12)printf("bad %d %04x\n",r,i);}
 }
 for(int i=0;i<8;i++)printf("rank %d %u paths %lld tests %lld bad %u\n",i,hitr[i],paths[i],tests[i],bad[i]);
 printf("cpu %ld / %ld\n",(long)clock(),(long)CLOCKS_PER_SEC);
}
