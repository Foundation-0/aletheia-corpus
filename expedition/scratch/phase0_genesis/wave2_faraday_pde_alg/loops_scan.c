#include <stdio.h>
#include <stdlib.h>
#include <time.h>
int n,T[9][9],R[9],C[9],id;
#define m(a,b) T[a][b]
#define each(i) for(int i=0;i<n;i++)
int delta(int x){return x==0;}
void calc() {
  int shapes[32]={},dist[6]={},s[9]={},a=0,k=0,l=0,j=0,t=0,f=0,co=0;
  each(x) each(y){
    int xy=m(x,y);
    k+=xy!=m(y,x);
    l+=xy==0&&m(y,x)!=0;
    j+=m(xy,x)!=m(x,m(y,x));
    t+=m(m(x,x),y)!=m(x,xy);
    f+=m(y,m(x,x))!=m(m(y,x),x);
    co+=m(xy,m(y,x))!=m(m(y,x),xy);
    each(z) {
      int yz=m(y,z),p=m(xy,z),q=m(x,yz); a+=p!=q;
      s[p]+=p!=q;
      each(w){
         int zw=m(z,w);
         int A=m(p,w),B=m(q,w),D=m(x,m(yz,w)),E=m(x,m(y,zw)),F=m(xy,zw);
         int b=(A==B)+2*(B==D)+4*(D==E)+8*(E==F)+16*(F==A);
         shapes[b]++;
         dist[__builtin_popcount((1<<A)|(1<<B)|(1<<D)|(1<<E)|(1<<F))]++;
      }
    }
  }
  printf("%d %d %d %d %d %d %d %d %d",n,id++,a,k,l,j,t,f,co);
  for(int h=1;h<=5;h++)printf(" %d",dist[h]);
  for(int h=0;h<32;h++) printf(" %d",shapes[h]);
  each(x)printf(" %d",s[x]);
  printf(" ");each(x)each(y)printf("%d",T[x][y]);puts("");
}
void search(int i, int j) {
  if(i>=n){ calc();return;}
  int v=((1<<n)-1)&~(R[i]|C[j]);
  while(v){ int b=v&-v; v-=b; R[i]^=b; C[j]^=b; T[i][j]=__builtin_ctz(b);
    if(j+1==n)search(i+1,1);else search(i,j+1);
    R[i]^=b; C[j]^=b;
  }
}
int main(void){for(n=1;n<=6;n++){
  id=0;each(i){ T[0][i]=T[i][0]=i; R[i]=C[i]=1<<i;} search(1,1);
}fprintf(stderr,"cpu %.6f\n",clock()*1./CLOCKS_PER_SEC);}
