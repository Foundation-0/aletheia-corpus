#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N 4782969
int r[9],A[N],B[N],t[N],d[N],q[N],ps[N];
long gcd(long x,long y){return y?gcd(y,x%y):x;}
void comp(int l){
 int n=1;for(int i=0;i<l;i++) n*=3;
 int j=1;
 for(int i=0;i<n;i++){
  int a=0,m=1;
  for(int v=i;m<n;v/=9,m*=9)a+=m*r[v%9];
  A[i]=a;t[i]=0;d[i]=-1;
 }
 for(int i=0;i<n;i++){
  int a=A[i],b=A[a/3+a%3*(n/3)];
  B[i]=b*3%n+b/(n/3);
 }
 int ht=0,mp=0,cc=0,rc=0;long lcm=1;
 for(int i=0;i<n;i++) if(!t[i]){
  int x=i,k=0;
  while(!t[x]){q[k++]=x;t[x]=k;x=B[x];}
  if(d[x]<0){
   int h=t[x]-1,p=k-h;
   cc++;rc+=p;
   if(p>mp)mp=p;
   lcm=lcm/gcd(lcm,p)*p;
   while(k>h)d[q[--k]]=0;
  }
  int f=d[x];
  if(f+k>ht)ht=f+k;
  while(k)d[q[--k]]=++f;
 }
 printf(" %d %d %ld %d %d",ht,mp,lcm,cc,rc);
}
int main(int c,char**v){char s[10];int rank;while(scanf("%s%d",s,&rank)==2){
 for(int i=0;i<9;i++)r[i]=s[i]-48;
 printf("%s %d",s,rank);for(int l=2;l<=atoi(v[1]);l+=2)comp(l);
 puts("");
}}
