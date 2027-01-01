#include <stdio.h>
#include <stdlib.h>
#include <time.h>
// Run with argv "2 300", "3 300", "4 250" for the three screens.
// A digit D codes a branch (x,y) -> (y,S*x+A*y+B*q) mod M*q.
// Reject once the order exceeds the cap on any grid. Require
// P7|P17, P11|P17 and P17=P31, where Pq is the order at scale q.
static int D[8],A[8],B[8],S[8],M;
static int G[1000000];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int period(int q,int bound){
 int n=M*q, P=1;
 int H[1000];
 for(int y=0;y<n;y++)H[y]=5*n+y*A[y/q]+B[y/q]*q;
 for(int k=0;k<n*n;k++)G[k]=0;
 for(int i=0;i<n*n;i++)if(!G[i]){
 int x=i/n,y=i%n,j=i,l=0; do{
 G[j]=1;
 int z=(x*S[y/q]+H[y])%n;x=y;y=z;j=x*n+y;
 if(++l>bound)return 0;
 }while(j!=i);
 P=P/gcd(P,l)*l;if(P>bound)return 0;
 }
 return P;
}
int main(int argc,char**argv){
 clock_t t=clock();
 if(argc!=3 || atoi(argv[1])<2 || atoi(argv[1])>4 || atoi(argv[2])<1 || atoi(argv[2])>300) return 2;
 M=atoi(argv[1]);int b=atoi(argv[2]),lim=1,ok=0,c=0,d=0;
 for(int i=0;i<M;i++)lim*=10*M;
 for(int u=0;u<lim;u++){
 int v=u,a=0,same=1;
 for(int i=0;i<M;i++){
    D[i]=v%(10*M);v/=10*M;
    A[i]=(D[i]>>1)%5-2;B[i]=D[i]/10;S[i]=D[i]%2?1:-1;
    a+=abs(A[i]);same&=A[i]==A[0]&&S[i]==S[0];
 }
 if(!a||same)continue;
 c++;
 int p=period(7,b);if(!p)continue;
 d++;
 int r=period(11,b);if(!r)continue;
 int z=period(17,b);if(!z || z%p || z%r)continue;
 if(period(31,z)!=z)continue;
 ok++;
 printf("%d %d",z,u);for(int i=0;i<M;i++)printf(" %2d,%2d,%d",S[i],A[i],B[i]);printf("\n");
 }
 fprintf(stderr,"M=%d total=%d sampled=%d pass7=%d pass=%d %.6f CPU s\n",M,lim,c,d,ok,(double)(clock()-t)/CLOCKS_PER_SEC);
}
