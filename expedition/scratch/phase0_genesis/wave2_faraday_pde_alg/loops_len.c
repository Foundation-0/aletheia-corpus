#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <string.h>
int n,T[9][9],R[9],C[9],id;
#define m(a,b) T[a][b]
#define each(i) for(int i=0;i<n;i++)
int M[1<<8][1<<8],P[9][9],seen[1<<8],d[9],full[9],p[9];
int root(int i){return i==p[i]?i:(p[i]=root(p[i]));}
int join(int i,int j){i=root(i);j=root(j);if(i==j)return 0;p[i]=j;return 1;}
int prod(int a,int b){if(M[a][b])return M[a][b];int t=0;
  for(int i=a;i;i&=i-1)for(int j=b;j;j&=j-1)t|=1<<m(__builtin_ctz(i),__builtin_ctz(j));return M[a][b]=t;}
void word(int j,int k,int lim){
  for(int x=1;x<n;x++){
    P[j][j+1]=1<<x;
    for(int i=j-1;i>=0;i--){int t=0;
      for(int h=i+1;h<=j;h++)t|=prod(P[i][h],P[h][j+1]);P[i][j+1]=t;
    }
    int c=__builtin_popcount(P[0][j+1]);if(d[j+1]<c)d[j+1]=c;full[j+1]+=c==k;
    if(j+1<lim)word(j+1,k,lim);
  }
}
void calc() {
  int a=0,k=0,l=0,j=0,t=0,f=0,co=0,z;
  each(x)p[x]=x;
  each(x) each(y){
    int xy=m(x,y);
    k+=xy!=m(y,x);
    l+=xy==0&&m(y,x)!=0;
    j+=m(xy,x)!=m(x,m(y,x));
    t+=m(m(x,x),y)!=m(x,xy);
    f+=m(y,m(x,x))!=m(m(y,x),x);
    co+=m(xy,m(y,x))!=m(m(y,x),xy);
    each(z) {
      int yz=m(y,z),u=m(xy,z),q=m(x,yz); a+=u!=q;
      join(u,q);
    }
  }
  int w=0;each(x)w+=root(x)==root(0);
  do{ z=0; each(x)each(y)if(root(x)==root(y))each(u){
     z|=join(m(x,u),m(y,u)); z|=join(m(u,x),m(u,y));
  }}while(z);
  int K=0;each(x)K+=root(x)==root(0);
  memset(M,0,sizeof M);memset(d,0,sizeof d);memset(full,0,sizeof full);
  word(0,K,5);
  printf("%d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d ",n,id++,a,k,l,j,t,f,co,w,K,d[3],d[4],d[5],full[3],full[4],full[5]);
  each(x)each(y)printf("%d",T[x][y]);puts("");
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
