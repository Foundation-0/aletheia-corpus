#include<stdio.h>
#include<stdlib.h>
#include<time.h>
#include<stdint.h>
typedef unsigned U;
unsigned char label[1<<27],rankT[256];
U rep[256],queue[900000],sizeT[256],p[343],tg[343][7],bs[27],orbits,sz[28];
U red(U t){
 U a=t&511,b=t>>9&511,c=t>>18;U x;
 if(a<b)x=a,a=b,b=x;
 if(a<c)x=a,a=c,c=x;
 if((a^b)<b)b^=a;
 if((a^c)<c)c^=a;
 if(b<c)x=b,b=c,c=x;
 if((a^b)<a)a^=b;
 if((b^c)<c)c^=b;
 if((b^c)<b)b^=c;
 if((a^c)<a)a^=c;
 return a|(b<<9)|(c<<18);
}
U neworbit(U t,int r){
 U id=++orbits;
 if(id>250){fprintf(stderr,"orbits overflow %07x %d\n",t,r);exit(1);}
 rep[id]=t;rankT[id]=r;
 queue[0]=t;label[t]=id;int n=1;
 for(int j=0;j<n;j++){
  U u=queue[j];sizeT[id]++;
  for(int h=1;h<=3;h+=2){
   U m=h==1?0x1249249:0x1c0e07;
   U a=u&m,b=(u>>h)&m,c=(u>>(2*h))&m;
   U v=red(b|(c<<h)|(a<<(2*h)));
   if(!label[v])label[v]=id,queue[n++]=v;
   v=red(u^(a<<h));if(!label[v])label[v]=id,queue[n++]=v;
  }
 }
 return id;
}
U atom(U i){
 U a=i%7+1,b=i/7%7+1,c=i/49+1;
 return a*((b&1)+((b&2)<<2)+((b&4)<<4))*((c&1)+((c&2)<<8)+((c&4)<<16));
}
void dfs(U t,int r,int lo,int d){
 if(!r){sz[d]++;return;}
 for(int i=lo;i<343;i++){
  U v=t^p[i];if(rankT[label[red(v)]]!=r-1)continue;
  int nx=0,ar[7];
  for(int j=0;j<7;j++){
   U x=tg[i][j];while(x){
    U k=__builtin_ctz(x);if(!bs[k]){bs[k]=x;ar[nx++]=k;break;}x^=bs[k];
   }
  }
  dfs(v,r-1,i+1,d+nx);while(nx)bs[ar[--nx]]=0;
 }
}
int main(){
 for(int i=0;i<343;i++){
  p[i]=tg[i][6]=atom(i);
  for(int j=0,f=1;j<6;j+=2,f*=7){
   int x=i/f%7+1,idx=j;
   for(int k=0;k<3;k++)if(k!=__builtin_ctz(x))tg[i][idx++]=atom(i+((1<<k)-x)*f);
  }
 }
 neworbit(0,0);
 for(int i=1;i<=orbits;i++)for(int j=0;j<343;j++){
  U t=red(rep[i]^p[j]);if(!label[t])neworbit(t,rankT[i]+1);
 }
 fprintf(stderr,"orbits %d cpu %ld\n",orbits,clock());
 for(int i=1;i<=orbits;i++){
  for(int j=0;j<=27;j++)sz[j]=0;
  dfs(rep[i],rankT[i],0,0);
  printf("%2d %07x %d %6u",i,rep[i],rankT[i],sizeT[i]);
  for(int j=0;j<=27;j++)if(sz[j])printf(" %d=%u",j,sz[j]);
  puts("");fflush(stdout);
  if(clock()>8000000)break;
 }
 fprintf(stderr,"cpu %ld\n",clock());
}
