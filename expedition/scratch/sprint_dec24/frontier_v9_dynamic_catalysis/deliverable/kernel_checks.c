#include "catalysis_kernel.c"
#include <stdio.h>
#include <limits.h>
#define TEST(cond) do { if (!(cond)) { fprintf(stderr,"line %d failed\n",__LINE__);return 1;} } while(0)
int main(void) {
  double dt[128], rates[128*14], x[128*14], start[128*8], mean[128*8];
  int a[14], b[14];
  for(int i=0;i<128;i++)dt[i]=.001;
  for(int i=0;i<14;i++){a[i]=i%8;b[i]=(i+1)%8;}
  for(int i=0;i<128*14;i++)rates[i]=5;
  TEST(!dc_linear_cycle(8,14,128,a,b,rates,rates,dt,x,start,mean));
  TEST(dc_linear_cycle(8,14,129,a,b,rates,rates,dt,x,start,mean));
  a[13]=-1;
  TEST(dc_linear_cycle(8,14,128,a,b,rates,rates,dt,x,start,mean));
  a[13]=INT_MAX;
  TEST(dc_linear_cycle(8,14,128,a,b,rates,rates,dt,x,start,mean));
  a[13]=1; dt[0]=INFINITY;
  TEST(dc_linear_cycle(8,14,128,a,b,rates,rates,dt,x,start,mean));
  dt[0]=.001; rates[0]=NAN;
  TEST(dc_linear_cycle(8,14,128,a,b,rates,rates,dt,x,start,mean));
  double cfg[31]={1000,100,1000,1000,10,1.3,.6,.6,.1,20,.0256926,1.5e15,1.229,6,.056,0,1,5,1,1,0,.5,.1,.5,.5,1,0,0,0,1e6,0};
  double p[260]={-.439,-.19,.036,-6.25,-4.59,-.859},score[10];int N;
  TEST(!dc_nitrogen(cfg,1,0,2,24,1,1e-7,5e-11,p,score,&N,NULL,dt,x,start));
  TEST(N==2 && score[0]>.05);
  cfg[C_WHH]=.2;cfg[C_WHA]=.1;
  for(int i=0;i<16;i++)start[i]=NAN;
  TEST(!dc_nitrogen(cfg,1,0,2,24,1,1e-7,5e-11,p,score,&N,NULL,dt,x,start));
  TEST(isfinite(start[7]) && start[7]!=start[3]);
  TEST(dc_nitrogen(cfg,2,0,2,24,1,1e-7,5e-11,p,score,&N,NULL,dt,x,start));
  TEST(dc_nitrogen_search(cfg,1,0,2,24,1,0,.5,6,p,p,INT_MAX,1,1,0,NULL,x,score));
  TEST(dc_nitrogen_search(cfg,1,0,2,24,1,0,.5,3,p,p,10,1,1,0,NULL,x,score));
  TEST(dc_cycle_search(p,1,1,2,3,8,p,p,16,3,1,-1,NULL,x,score));
  puts("Boundary and orbit probes passed");
}
