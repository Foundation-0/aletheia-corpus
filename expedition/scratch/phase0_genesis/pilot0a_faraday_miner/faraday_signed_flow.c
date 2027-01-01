// gcc -std=c11 -O3 -Wall -Wextra faraday_signed_flow.c -o faraday_signed_flow
// Exact signed mass transport. All coefficient and orbit decisions use integers.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
#include <time.h>
#define N 64
#define H (1<<24)
#define RING 128
#define CAP 10000000
static int pos(int x){return x>0?x:0;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int a,b,c,e,f,g,m;
static uint64_t steps,tests,grown,timeout,found,configs,allpass,shortpass,flags;
static int x0[9][12][8];
static int signed_all(void){
 // Stencil -1,0,1,2,3. For d=3 and 4 wrap and combine coefficients.
 int v[]={-b,1+b-a,a-c,c-e,e};
 for(int d=3;d<=5;d++){
   int w[5]={0};
   for(int i=0;i<5;i++)w[i%d]+=v[i];
   int negative=0;
   for(int i=0;i<d;i++)negative|=w[i]<0;
   if(!negative)return 0;
 }
 return 1;
}
static int h(int l,int v,int r) {
 switch(m) {
  case 0:return abs(l);
  case 1:return abs(v-l);
  case 2:return abs(v+l);
  case 3:return pos(v-l);
  case 4:return pos(v+l);
  case 5:return pos(l);
  case 6:return pos(v+2*l);
  case 7:return pos(2*v-l);
  case 8:return pos(v-r-l);
  default:return pos(v-2*r+l);
 }
}
static int update(int *x,int n){
 int u[8]={0};
 for(int i=0;i<n;i++){
  int l=x[(i+n-1)%n],v=x[i],r=x[(i+1)%n],s=x[(i+2)%n];
  u[i]=a*v+b*l+c*r+e*s+f*h(l,v,r)+g*h(v,r,s);
 }
 for(int i=0;i<n;i++){
  x[i]+=u[(i+1)%n]-u[i];
  if(abs(x[i])>CAP)return 0;
 }
 return 1;
}
static int64_t square(const int *x,int n){
 int64_t s=0;
 for(int i=0;i<n;i++)s+=(int64_t)x[i]*x[i];
 return s;
}
// Brent cycle search. The last block is recurrent when a repeat is observed.
static int classify(int d,int k,int *change){
 int x[8],y[8],p=0;
 tests++;
 memcpy(x,x0[d][k],d*sizeof(int));
 int64_t norm=0;
 for(int t=1;t<=512;t++){
  if(!(t&(t-1))){
   memcpy(y,x,d*sizeof(int));
   p=0; *change=0; norm=square(y,d);
  }
  p++;steps++;
  if(!update(x,d)){grown++;return 0;}
  *change|=norm!=square(x,d);
  if(!memcmp(x,y,d*sizeof(int))){found++;return p;}
 }
 timeout++;return 0;
}
static void sweep(void){
 for(int d=3;d<=8;d++)for(int k=0;k<12;k++){
   int *x=x0[d][k];
   x[0]=97;
   for(int i=1;i<d;i++){
     x[i]=(83*i*i+311*k*k+137*i*k+59)%503-251;
     x[0]-=x[i];
   }
   if(k==11){memcpy(x,x0[d][0],d*sizeof(int));x[0]++;x[1]--;}
 }
 for(m=0;m<=9;m++)for(a=-3;a<=3;a++)for(b=-3;b<=3;b++)
 for(c=-3;c<=3;c++)for(e=-2;e<=2;e++)for(f=-3;f<=3;f++)for(g=-3;g<=3;g++){
   if((!f&&!g)||!signed_all())continue;
   configs++;
   int ok=1,shortp=1,varied=0,pm[9]={0};
   for(int d=3;d<=8;d++){
    int changed=0;
    for(int k=0;k<12;k++){
      int z=0,p=classify(d,k,&z);
      if(!p){ok=0;break;}
      if(p/gcd(p,d)>d/2)shortp=0;
      if(p>pm[d])pm[d]=p;
      changed|=z;
    }
    varied+=changed;
   }
   if(!ok)continue;
   allpass++;
   shortpass+=shortp;
   printf("%s m=%d a,b,c,e,f,g=%d,%d,%d,%d,%d,%d varied=%d max_p=",
          !shortp?"REJECT_PERIOD":varied>=4?"FLAG":"KILLED_TRIVIAL",m,a,b,c,e,f,g,varied);
   for(int d=3;d<=8;d++)printf("%d%c",pm[d],d==8?'\n':',');
   flags+=shortp&&varied>=4;
 }
 printf("SWEEP rules=%lu size_runs=%lu tests=%lu steps=%lu cap=%lu timeout=%lu cycle=%lu allpass=%lu short=%lu flags=%lu\n",
   configs,configs*6,tests,steps,grown,timeout,found,allpass,shortpass,flags);
}
// For the two-speed hypothesis, store only the last 128 states.
static int64_t X[RING][N];
static inline int64_t min2(int64_t a,int64_t b){return a<b?a:b;}
static inline int64_t step_at(const int64_t*x,int i,int n) {
 int64_t l=x[i?i-1:n-1],r=x[(i+1)%n],s=x[(i+2)%n],v=x[i];
 return min2(r,s)+(l>v?l-v:0);
}
// y=R^j x, where R rotates to the right.
static int equal(const int64_t*x,const int64_t*y,int d,int j){
 return !memcmp(x,y+j,(d-j)*sizeof(*x))&&!memcmp(x+(d-j),y,j*sizeof(*x));
}

static uint64_t r=0x5ea4c16f;
static int rnd(void){r^=r<<13;r^=r>>7;r^=r<<17;return (int)(r%2000001)-1000000;}
static void holdout(int d,int bases,int trials) {
 int maxt=0,maxp=0,maxk=0,B=0,A=0,ex=0,drift=0,fail=0;
 int periods[4096]={0};
 for(int q=0;q<trials;q++){
  int total=0;
  if(bases>0){
    int code=q;
    for(int i=0;i<d;i++){X[0][i]=code%bases;total+=X[0][i];code/=bases;}
    for(int i=0;i<d;i++)X[0][i]=X[0][i]*d-total+1;
  }else{
    for(int i=1;i<d;i++){X[0][i]=rnd();total+=X[0][i];}
    X[0][0]=97-total;
  }
  int t=0,k=0,j=0;
  for(t=0;t<H;t++){
   const int64_t *x=X[t%RING];
   for(int i=0;i<d;i++)X[(t+1)%RING][i]=step_at(x,i,d);
   for(k=(d+2)/3;k<=d/2&&k<=t+1;k++){
     int64_t *xp=X[(t+1-k)%RING],*y=X[(t+1)%RING];
     if(equal(xp,y,d,k)){A++;j=k;goto match;}
     if(equal(xp,y,d,d-2*k)){B++;j=d-2*k;goto match;}
   }
  }
  if(++fail<2)fprintf(stderr,"TIMEOUT d=%d q=%d\n",d,q);
  continue;
  match:;
  int u=t+1-k;
  if(u>maxt)maxt=u;
  if(k>maxk)maxk=k;
  int p=k*d/gcd(j,d);
  if(bases>0){
   assert(u+p<RING);
   for(int i=1;i<=p;i++){
     if(i>k)for(int r=0;r<d;r++)X[u+i][r]=step_at(X[u+i-1],r,d);
     if(!memcmp(X[u],X[u+i],d*sizeof(int64_t))){p=i;break;}
   }
   periods[p]++;
   long long a=0,b=0;
   for(int i=0;i<d;i++){a+=(int64_t)X[u][i]*X[u][i];b+=(int64_t)X[u+1][i]*X[u+1][i];}
   ex+=a!=b;
   drift+=p>d;
  }
  if(p>maxp)maxp=p;
 }
 printf("%s d=%d n=%d fail=%d A=%d B=%d max_u=%d max_k=%d max_%s=%d",bases?"grid":"hold",d,trials,fail,A,B,maxt,maxk,bases?"p":"return",maxp);
 if(bases){
  printf(" L2diff=%d longer_d=%d periods",ex,drift);
  for(int i=1;i<=maxp;i++)if(periods[i])printf(" %d:%d",i,periods[i]);
 }
 puts("");fflush(stdout);
}
int main(void){
 clock_t start=clock();
 sweep();
 printf("Sweep CPU %.6f s\n",(double)(clock()-start)/CLOCKS_PER_SEC);
 for(int d=3,q=216;d<=8;d++,q*=6)holdout(d,6,q);
 for(int d=3;d<=64;d++)holdout(d,0,1024);
 printf("TOTAL CPU %.6f s\n",(double)(clock()-start)/CLOCKS_PER_SEC);
}
