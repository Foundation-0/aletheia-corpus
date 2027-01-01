#include <stdbool.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define N 12
#define T 1000
static int a,b,c,e,f,g,mode,tuples,scales,calls,updates;
static int step(int *z,int *x,int n){
 updates++;
 int u[N];
 for(int i=0;i<n;i++) {
  int l=x[(i+n-1)%n],r=x[(i+1)%n],s=x[(i+2)%n];
  int v=x[i];
  u[i]=(a*v+b*l+c*r+e*s+f*abs(v)+g*abs(l));
  if(mode==1)u[i]=(a*v+b*l+c*r+e*s+f*abs(v-l)+g*abs(v-r));
  if(mode==2)u[i]=(a*v+b*l+c*r+e*s+f*abs(v+l)+g*abs(v+r));
  if(mode==3)u[i]=a*v+b*l+c*r+e*s+(f*((v-l)>0?v-l:0))+(g*((r-v)>0?r-v:0));
  if(mode==4)u[i]=a*v+b*l+c*r+e*s+(f*((v+l)>0?v+l:0))+(g*((r+v)>0?r+v:0));
  if(mode==5)u[i]=a*v+b*l+c*r+e*s+(f*(v>0?v:0))+(g*(l>0?l:0));
  if(mode==6)u[i]=a*v+b*l+c*r+e*s+(f*((v+2*l)>0?v+2*l:0))+(g*((r+2*v)>0?r+2*v:0));
  if(mode==7)u[i]=a*v+b*l+c*r+e*s+(f*((2*v-l)>0?2*v-l:0))+(g*((2*r-v)>0?2*r-v:0));
 }
 for(int i=0;i<n;i++) {
  int j=(i+1)%n;
  int v=x[i]+u[j]-u[i];
  if(abs(v)>1000000)return 0;
  z[i]=v;
 }
 return 1;
}
static int X[T][N],tab[4096];
static int cycle(int d,int k){
 calls++; scales+=(k==0);
 int *x=X[0];int sum=0;
 for(int i=1;i<d;i++){
    x[i]=((i*(3+2*k)+k+1)%9)-4;
    sum+=x[i];
 }
 x[0]=5-sum;
 memset(tab,0,sizeof(tab));
 for(int i=0;i<T-1;i++) {
  uint32_t h=0;
  for(int j=0;j<d;j++) h=h*12347u+X[i][j];
  h=(h*2654435761u)>>20;
  while(tab[h]){
    int t=tab[h]-1;
    if(!memcmp(X[t],X[i],d*sizeof(int))) {
       int p=i-t, changed=0;
       for(int u=t;u<i;u++){
        int s=0;
        for(int j=0;j<d;j++)s+=abs(X[u][j])-abs(X[u+1][j]);
        if(s)changed++;
       }
       if(!changed)return -p;
       return p;
    }
    h=(h+1)&4095;
  }
  tab[h]=i+1;
  if(!step(X[i+1],X[i],d))return 0;
 }
 return 0;
}
int main(){
 int hits=0;
 for(mode=0;mode<8;mode++)
 for(a=-2;a<=2;a++)for(b=-2;b<=2;b++)for(c=-2;c<=2;c++)for(e=-1;e<=1;e++)
 for(f=-2;f<=2;f++)for(g=-2;g<=2;g++){
   if((!a&&!b&&!c&&!e)||(!f&&!g))continue;
   tuples++;
   int scores[8][6]={0},score=0,ok=1;
   for(int d=8;d>=3&&ok;d--) for(int k=0;k<8;k++) {
     int p=scores[k][d-3]=cycle(d,k);
     if(!p){ok=0;break;}
     score+=p>0;
   }
   if(ok&&score>5){
    printf("m%d [%d %d %d %d %d %d] score%d\n",mode,a,b,c,e,f,g,score);
    for(int k=0;k<8;k++){for(int d=0;d<6;d++)printf(" %3d",scores[k][d]);puts("");}
    hits++;
   }
 }
 fprintf(stderr,"tuples=%d scales=%d calls=%d updates=%d\n",tuples,scales,calls,updates);
 fprintf(stderr,"hits=%d cpu=%.4f\n",hits,(double)clock()/CLOCKS_PER_SEC);
}
