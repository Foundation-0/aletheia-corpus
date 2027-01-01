#define main walker
#include "walk.c"
#undef main
int main(int argc,char**argv){
 D[0]=D[1]=D[2]=25;L=75;M[0]=625;M[1]=25;M[2]=1;N=15625;
 int minm[98],minh[98],zero[98]={0},total[98]={0};
 for(int r=0;r<98;r++)minm[r]=minh[r]=999;
 for(int j=1;j<argc;j++){
  FILE*f=fopen(argv[j],"rb");State s={0};init(&s);int r,i;
  while((r=getc(f))!=EOF){
   for(i=r;i<s.r;i++)upd(s.f[i],-1);
   while((i=getc(f))!=255){
    assert(i>=0&&i<r);if(i<s.r)upd(s.f[i],-1);
    assert(fread(s.f+i,sizeof(Term),1,f)==1);upd(s.f[i],1);
   }
   s.r=r;int m=mx();if(m<minm[r])minm[r]=m;if(hi<minh[r])minh[r]=hi;
   if(r==96&&!hi){int g;int rank=calc(&s,&g);printf("low %d %d %d %d\n",j,total[r],rank,g);if(!g)dump(&s,"lift",total[r]);}
   zero[r]+=hi==0;total[r]++;
  }
  fclose(f);
 }
 for(int r=95;r<98;r++)printf("%d visits %d minMax %d minHi %d zeroHi %d\n",r,total[r],minm[r],minh[r],zero[r]);
}
