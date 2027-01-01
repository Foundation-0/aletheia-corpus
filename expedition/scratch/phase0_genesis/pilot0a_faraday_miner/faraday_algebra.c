// gcc -O3 -std=c11 -Wall -Wextra faraday_algebra.c -o faraday_algebra
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <time.h>
enum {N=12, P=1000000007, R=998244353};
typedef int64_t i64;
typedef i64 Mat[2*N][N];
static void make(int id, int n, int delta, Mat a, Mat b, Mat u, Mat v) {
    int s[20];
    for (int i=0;i<20;i++) s[i]=2*((id>>i)&1)-1;
    for (int i=0;i<n;i++) {
        int j=i%4, l=(i+n-1)%n, r=(i+1)%n;
        a[i][i]=s[j]; b[i][i]=s[4+j];
        a[i][l]=s[12+j]; a[i][r]=1;
        b[i][l]=s[16+j]; b[i][r]=s[8+j];
    }
    a[0][0]+=delta;
    for (int i=0;i<n;i++) {
        u[i][i]=v[i][i]=-1;
        for (int k=0;k<n;k++) if(a[i][k]||b[i][k])
            for (int j=0;j<n;j++) {
                u[i][j]+=a[i][k]*b[k][j]; v[i][j]+=b[i][k]*a[k][j];
            }
    }
}
// Fraction-free elimination. For q=±2, delta=0 or −1, row l1 norm ≤30.
// Each intermediate minor ≤30^12. Products and subtraction fit signed 128 bits.
static int zrank(int n, Mat a) {
    int r=0;
    i64 d=1;
    for (int j=0;j<n;j++) {
        int k=r;
        while (k<n && !a[k][j]) k++;
        if (k==n) continue;
        if (k!=r) for (int t=j;t<n;t++) {
            i64 z=a[r][t]; a[r][t]=a[k][t]; a[k][t]=z;
        }
        i64 p=a[r][j];
        for (int i=r+1;i<n;i++) for (int t=j+1;t<n;t++)
            a[i][t]=((__int128)p*a[i][t]-(__int128)a[i][j]*a[r][t])/d;
        d=p; r++;
    }
    return r;
}
// Inversion-free elimination. Signed residues have magnitude below p.
static inline __attribute__((always_inline)) int prank(int m,int n,Mat a,i64 p){
    int r=0;
    for(int j=0;j<n;j++){
        int k=r;
        while(k<m&&!a[k][j]) k++;
        if(k==m) continue;
        if(k!=r) for(int t=j;t<n;t++){
            i64 z=a[r][t]; a[r][t]=a[k][t]; a[k][t]=z;
        }
        for(int i=r+1;i<m;i++) if(a[i][j])
            for(int t=j+1;t<n;t++)
                a[i][t]=(a[r][j]*a[i][t]-a[i][j]*a[r][t])%p;
        r++;
    }
    return r;
}
static long checks, extra;
static int rank3(int n, Mat u,Mat v,int q, int *tr) {
    Mat a,b,c;
    *tr=0;
    for(int i=0;i<n;i++) {
        for(int j=0;j<n;j++) a[i][j]=b[i][j]=c[i][j]=u[i][j]-q*v[i][j];
        *tr+=a[i][i];
    }
    int r=zrank(n,a);
    int rp=prank(n,n,b,P),rr=prank(n,n,c,R);
    checks++;
    if(r!=rp||r!=rr) extra++;
    assert(rp<=r&&rr<=r);
    return r;
}
static int fixed_kernel(int n,Mat u, Mat v, int transpose){
    Mat a,b;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        a[i][j]=b[i][j]=transpose?u[j][i]:u[i][j];
        a[i+n][j]=b[i+n][j]=transpose?v[j][i]:v[i][j];
    }
    int x=prank(2*n,n,a,P),y=prank(2*n,n,b,R);
    assert(x==y);
    return x<n;
}
int main(void) {
    clock_t start=clock();
    FILE *f=fopen("B_screen.tsv","w"); assert(f);
    fprintf(f,"id\tstatus\tnullity_minus2\tnullity_plus2\tnullity_minus2_delete_A00\n");
    int count[7]={0};
    const char *status[]={"FLAG","KILLED_TRIVIAL_fixed_right","KILLED_TRIVIAL_fixed_left",
      "FILTER_singular_input","FILTER_zero_trace","KILLED_TRIVIAL_low_rank_gap","FILTER_q_changed"};
    for(int id=0;id<(1<<20);id++){
        char mainseq[10]={0},alt[10]={0},pert[10]={0};
        int all=1;
        for(int n=4;n<=N;n++){
            Mat a={{0}},b={{0}},u={{0}},v={{0}};
            make(id,n,0,a,b,u,v);
            int tr,nu=n-rank3(n,u,v,-2,&tr);
            mainseq[n-4]='0'+nu;
            if(!nu) all=0;
        }
        if(!all) continue;
        int right=0,left=0,bad=0,zero=0,gap=0,altbad=0;
        for(int n=4;n<=N;n++){
            Mat a={{0}},b={{0}},u={{0}},v={{0}},d;
            make(id,n,0,a,b,u,v);
            right|=fixed_kernel(n,u,v,0); left|=fixed_kernel(n,u,v,1);
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=a[i][j]-b[i][j];
            if(n>=7 && zrank(n,d)<=1)gap=1;
            if(zrank(n,a)<n||zrank(n,b)<n)bad=1;
            int tr,nu=n-rank3(n,u,v,2,&tr);
            if(!tr)zero=1;
            alt[n-4]='0'+nu;
            if(alt[n-4]!=mainseq[n-4])altbad=1;
            Mat a1={{0}},b1={{0}},u1={{0}},v1={{0}};
            make(id,n,-a[0][0],a1,b1,u1,v1);
            pert[n-4]='0'+n-rank3(n,u1,v1,-2,&tr);
        }
        int k=right?1:left?2:bad?3:zero?4:gap?5:altbad?6:0;
        count[k]++;
        fprintf(f,"%d\t%s\t%s\t%s\t%s\n",id,status[k],mainseq,alt,pert);
        if(!k)printf("FLAG %d %s %s %s\n",id,mainseq,alt,pert);
    }
    fclose(f);
    for(int k=0;k<7;k++)printf("%s %d\n",status[k],count[k]);
    printf("families %d primary_matrices %d rank3_total %ld cross_prime_mismatches %ld CPU_seconds %.6f\n",
           1<<20,9<<20,checks,extra,(double)(clock()-start)/CLOCKS_PER_SEC);
    return 0;
}
