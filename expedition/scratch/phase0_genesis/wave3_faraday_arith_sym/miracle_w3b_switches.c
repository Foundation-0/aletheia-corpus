// gcc -O3 miracle_w3b_switches.c && ./a.out
#include <stdio.h>
#include <stdlib.h>
#define CHECK(p) do { if (!(p)) return __LINE__; } while (0)
static int n; // colors 0..n-2 ordered by bit inclusion, vacancy n-1
static int R(int x, int y) {
    if (x==n-1 || y==n-1) return n*y+x;
    return n*x+(x & y);
}
static int left(int w) { return n*R(w/n/n,w/n%n) + w%n; }
static int right(int w) { return n*n*(w/n/n) + R(w/n%n,w%n); }
static int sharp(int m, int a, int b) {
    if (!a || !b) return 0;
    int q=(a-1)/b, r=(a-1)%b;
    return 2*m-a+1 + q*m + r + (r ? m-b : 0);
}
static int test(int limit) {
    for (int w=0; w<n*n*n; w++)
        CHECK(left(right(left(w))) == right(left(right(w))));
    for (int m=1,p=n; m<=limit; m++,p*=n) {
        int N=p*p, *f=malloc(sizeof(int)*N), max[8][8]={{0}}, rec=0;
        CHECK(f);
        for (int x=0; x<N; x++) {
            int y=0;
            for (int k=1; k<N; k*=n*n) y+=k*R(x/k/n%n,x/k%n);
            f[x]=y/n + y%n*(N/n); // shift origin for the next layer
        }
        for (int x=0; x<N; x++) {
            int a=0,b=0;
            for (int k=1; k<N; k*=n*n) {
                a+=x/k/n%n!=n-1;
                b+=x/k%n!=n-1;
            }
            int y=x,z=x,t=0;
            for (int i=0; i<2*m; i++) z=f[z]; // origin restored
            while (y!=z) {
                CHECK(++t<=m*m+1);
                y=f[y]; z=f[z];
            }
            rec+=t==0;
            if (t>max[a][b]) max[a][b]=t;
        }
        free(f);
        for (int a=0; a<=m; a++) for (int b=0; b<=m; b++)
            CHECK(max[a][b]==sharp(m,a,b));
        int s=(1<<m)-1;
        CHECK(rec==2*p-1+(n-1)*s*s);
        printf("C  n=%d L=%d states=%d recurrent=%d max layers=%d\n",n,2*m,N,rec,max[m][1]);
    }
    return 0;
}
int main(void) {
    int limit[]={0,0,0,7,5,5,4};
    for (n=3; n<=6; n++) CHECK(test(limit[n])==0);
}
