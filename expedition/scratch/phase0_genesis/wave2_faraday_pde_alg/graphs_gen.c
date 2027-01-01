#include <assert.h>
#define main scratch
#include "graphs_explore.c"
#undef main
int add[M][M],inv[M],D[8],nd,dihedral;
int gen(void){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  int k=0;
  for(int p=0,z=1;p<nd;z*=D[p],p++)k+=(i/z%D[p]+j/z%D[p])%D[p]*z;
  if(dihedral) k=(i/(n/2)^j/(n/2))*(n/2)+(i+(i<n/2?j:-j)+n)%(n/2);
  add[i][j]=k;if(!k)inv[i]=j;
 }
 unsigned ts[M];int q=0;
 for(int i=1;i<n;i++) if(i<=inv[i])ts[q++]=(1<<i)|(1<<inv[i]);
 int count=0,surv=0,hits=0;
 sub=0;
 for(int u=1;u<(1<<q);u++){
  sub^=ts[__builtin_ctz(u)]; d=B(sub);
  minf=99;maxf=-99;t=0;
  for(int i=0;i<n;i++){a[i]=0;FOR(j,sub)a[i]|=1<<add[i][j];}
  unsigned seen=1,open=1;while(open){int i=__builtin_ctz(open);open=(open|a[i])&~seen; seen|=a[i];}
  if(seen!=(1u<<n)-1)continue;
  count++;
  FOR(i,sub){int z=B(sub&a[i]);t+=z;z=4-2*d+3*z;if(z>maxf)maxf=z;if(z<minf)minf=z;}
  if(minf < -1)continue;
  surv++;
  b=betti();if(!b)continue;
  hits++;
  printf("%c %d %d %d %d %d %d %d ",dihedral?'D':'A',n,sub,d,t,minf,maxf,b);
  for(int p=0;p<nd;p++)printf("%dx",D[p]);puts("");
 }
 fprintf(stderr,"%c ",dihedral?'D':'A');for(int p=0;p<nd;p++)fprintf(stderr,"%dx",D[p]);
 fprintf(stderr," %d %d %d %d %d\n",n,(1<<q)-1,count,surv,hits);return count;
}
void rec(int prev,int ord){
 if(ord>=2){n=ord;card+=gen();}
 for(int f=prev;f*ord<=24;f+=prev==1?1:prev){if(f<2)continue;D[nd++]=f;rec(f,ord*f);nd--;}
}
int main(){
 clock_t start=clock();rec(1,1);
 dihedral=1;nd=1;for(n=6;n<=24;n+=2){D[0]=n;card+=gen();}
 fprintf(stderr,"%d in %.6fs\n",card,(double)(clock()-start)/CLOCKS_PER_SEC);
}
