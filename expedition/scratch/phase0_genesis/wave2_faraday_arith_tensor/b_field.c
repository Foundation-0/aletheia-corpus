#include <stdio.h>
#include <assert.h>
#include <time.h>
typedef unsigned U;
U mul(U x,U y){
 U v=0;while(y){if(y&1)v^=x;x=x*2^((x&4)?11:0);y>>=1;}return v;
}
U col(U u,U v,U w){
 U t=0;
 for(U j=0;j<3;j++){
  U x=1<<j,z=mul(x,x);
  t|=(mul(u,x)^mul(v,z)^mul(w,mul(z,z)))<<(3*j);
 }
 return t;
}
U h[512],p[49],b[18],decs;
U reduce(U x){
 for(int j=17;j>=0;j--)if(x>>j&1)x^=b[j];
 return x;
}
void run(U k,U lo){
 if(k==5){
  if(reduce(273)||reduce(226))return;
  decs++;
  for(U t=0;t<512;t++)h[t]+=!reduce(t);
  return;
 }
 for(U i=lo;i<49;i++){
  U x=reduce(p[i]);if(!x)continue;
  U j=31-__builtin_clz(x);
  b[j]=x;run(k+1,i+1);b[j]=0;
 }
}
int main(){
 for(U x=1,i=0;x<8;x++)for(U y=1;y<8;y++)
  p[i++]=x*((y&1)+((y&2)<<2)+((y&4)<<4));
 run(0,0);printf("decs %u\n",decs);
 U bad=0,dim=0;
 for(U u=0;u<8;u++)for(U v=0;v<8;v++)for(U w=0;w<8;w++){
  U a=col(u,v,w),fail=(u>=4?!v&&!w:mul(v,mul(w,w))==6);
  assert((h[a]==0)==fail);
  if(!fail)continue;
  U near=0;for(U j=0;j<49;j++)near+=!!h[a^p[j]];
  assert(near>0);bad++;
  U x=reduce((u>=4?0:64)+8*v+w);if(x)b[31-__builtin_clz(x)]=x,dim++;
 }
 assert(bad==32 && decs==378 && dim==7);
 for(int i=0;i<18;i++)b[i]=0;
 U t=273+512*226;dim=0;
 for(U r=1;r<=9;r*=3)for(U i=0;i<(r==9?2:3);i++)for(U j=0;j<(r==9?2:3);j++){
  U m=r==1?0x9249:r==3?0xe07:511,x=reduce(((t>>(r*i))&m)<<(r*j));
  if(x)b[31-__builtin_clz(x)]=x,dim++;
 }
 assert(dim==18);printf("bad %u/512, affine dimension 7, tangent 18, cpu %ld ticks\n",bad,clock());
}
