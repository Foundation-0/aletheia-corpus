// Signed copy in the frame moving by a. Plane 0 is sign, planes 1..5 are unique tag bits.
#include <stdio.h>
#include <time.h>
#include <assert.h>
#include <string.h>
static int gcd(int a,int b){return b?gcd(b,a%b):a;}
int main(void){
 int nc=0,marked=0;
 clock_t start=clock(); int sets=0,starts=0,multi=0,split=0;
 for(int g=1;g<=9;g++) for(int L=2;g*L<=18;L++) for(int k=0;k<L;k++){
  int N=g*L, K=1<<N,mask=(1<<L)-1,top=(K-1)/mask<<(L-1);
  int d=g>1||k==0?0:(k-1<L-k?k-1:L-k);
  int T=L-1-d, U=L>=3*d+2?T:d-(L==2*d+1);
  int sharp=0,binary=0;
  unsigned p[38][6]={{0}};
  for(int i=0;i<N;i++)for(int j=0;j<5;j++)p[0][j+1]|=((i>>j)&1)<<i;
  for(int x=0;x<K;x++){
   p[0][0]=x;
   for(int t=0;t<T+L;t++){
    unsigned z=p[t][0],r=z&mask;
    unsigned s=(z>>L)|((((r>>k)|(r<<(L-k)))&mask)<<(N-L));
    unsigned fixed=0,drift=0;
    for(int j=0;j<6;j++){
     unsigned y=p[t][j],b=((y>>1)&~top)|((y<<(L-1))&top);
     p[t+1][j]=y^((b^y)&s);
     fixed|=(b^y)&~s;drift|=(b^y)&s;
    }
    if(t==T&&fixed&&drift){
     split++;
     for(int i=0;i<N;i+=L)assert(!((fixed>>i)&mask)||!((drift>>i)&mask));
    }
   }
   assert(!memcmp(p[T],p[T+L],sizeof *p));
   assert(p[U][0]==p[U+L][0]);
   if(!T||memcmp(p[T-1],p[T+L-1],sizeof *p))sharp++;
   if(!U||p[U-1][0]!=p[U+L-1][0])binary++;
  }
  assert(sharp&&binary);
  sets++;starts+=K;if(g>1)multi+=K;
  if(gcd(gcd(g,L),k)>1){nc+=K;marked++;}
 }
 assert(nc==1262864&&marked==19&&sets==259&&starts==15554912&&multi==6642016&&split==1568670);
 printf("Noncyclic subset: %d tori with %d starts\n",marked,nc);
 printf("%d marked tori, %d sign masks with unique tags (%d multi-row), %d split at T, %.4f CPU s\n",
        sets,starts,multi,split,(double)(clock()-start)/CLOCKS_PER_SEC);
}
