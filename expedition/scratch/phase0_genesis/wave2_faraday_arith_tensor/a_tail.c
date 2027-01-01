#define main oldmain
#include "a_bin.c"
#undef main
int main(int argc,char**argv){
t=atoi(argv[1]);u=atoi(argv[2]);c=atoi(argv[3]);m=atoi(argv[4]);
for(k=2;k<=atoi(argv[5]);k++){
M=(1<<k)-1;
memset(seen,0,4*(M+1));int ma=0,ct[3]={0},arg=0,count=0,max[3]={0};
for(int x=0;x<=M;x++)if(!seen[x]){
int y=x,n=0;
while(!seen[y])seen[y]=-1,y=f(y),n++;
if(seen[y]<0){
int h=y==0?1:y==M?2:3;
int z=y;do{seen[z]=h;z=f(z);ct[h-1]++;n--;}while(z!=y);
}
int v=seen[y]+3*n,h=(v-1)%3;
if(v/3>max[h])max[h]=(v-1)/3;
if((v-1)/3>ma){ma=(v-1)/3;arg=x;count=0;}
if((v-1)/3==ma)count++;
y=x;while(seen[y]<0)seen[y]=v,y=f(y),v-=3,ct[h]++;
}
printf("%2d %d %d %d \t %d %d %d %d %x\n",k,ct[0],ct[1],ct[2],max[0],max[1],max[2],count,arg);
}
fprintf(stderr,"CPU %.6f\n",(double)clock()/CLOCKS_PER_SEC);
}
