// F(x)_i = x_{x_i>0 ? B(i):A(i)}. All initial binary sign assignments.
#include <stdio.h>
#include <time.h>
#include <assert.h>
static int A[24],B[24],total;
static int step(int n,int x){
 int y=0;
 for(int i=0;i<n;i++)y|=((x>>((x>>i&1)?B[i]:A[i]))&1)<<i;
 return y;
}
static int gcd(int a,int b){return b?gcd(b,a%b):a;}
static int order(int *p,int n){
 int m=1;
 for(int i=0;i<n;i++){int j=i,k=0; do{k++;j=p[j];}while(j!=i);m=m/gcd(m,k)*k;}
 return m;
}
static void run(const char*name,int n){
 int e[24],ta=0,pa=0,w=0;
 for(int i=0;i<n;i++) e[A[i]]=B[i];
 int L=order(e,n);
 for(int x=0;x<(1<<n);x++){
  int a=step(n,x),b=step(n,a),t=0,p=1;
  while(a!=b){a=step(n,a);b=step(n,step(n,b));}
  for(b=x;a!=b;t++){a=step(n,a);b=step(n,b);}
  for(b=step(n,a);a!=b;p++)b=step(n,b);
  if(t>ta){ta=t;w=x;}if(p>pa)pa=p;
 }
 total+=1<<n;
 if(n==12)assert(L==3&&ta==9&&w==330&&pa==3);
 printf("%s n=%d ord(A^-1 B)=%d maxT=%d witness=%d maxP=%d\n",name,n,L,ta,w,pa);
}
int main(void){
 clock_t start=clock();
 for(int q=0;q<3;q++){ // r^i s^j, s r = r^{-1} s, s^2=1 (or r^2 for Q8)
  int m=q==0?3:4;
  for(int i=0;i<2*m;i++){
   A[i]=i/m*m+(i%m+m+(i<m?1:-1))%m;
   B[i]=i<m?i+m:(i+(q==2?2:0))%m;
  }
  run(q==0?"S3":q==1?"D4":"Q8",2*m);
 }
 for(int i=0;i<12;i++){ // A4 = Klein four by C3, order-three action cycles nonzero vectors
  A[i]=(i+4)%12;B[i]=i^(1+i/4);
 }
 run("A4",12);
 for(int i=0;i<10;i++){A[i]=i<5?(i+1)%5:5+(i+2)%5;B[i]=(i+5)%10;}
 run("Petersen",10);
 for(int n=3;n<=15;n+=2){
  for(int i=0;i<n;i++){A[i]=(i+1)%n;B[i]=(i+n-1)%n;}
  run("odd",n);
 }
 assert(total==49384);
 printf("%d starts, %.4f CPU s\n",total,(double)(clock()-start)/CLOCKS_PER_SEC);
}
