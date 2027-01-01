/*
 * cc -O3 -std=c11 -Wall -Wextra check_cubic.c -o /tmp/check_cubic
 * /tmp/check_cubic > cubic.csv
 * Deterministic check of the transversal cubic identity in two fields.
 * In F_p[t]_{<m} the i-th space is cut out by evaluations on a disjoint
 * block of m-a_i consecutive field elements.
 */
#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

enum { M=8, D=M*(M+1)*(M+2)/6 };
typedef int64_t scalar;
static int index3[M][M][M];
static scalar echelon[D][D];

static scalar inverse(scalar x, scalar p) {
    scalar y=1;
    for (scalar e=p-2; e; e/=2) {
        if (e&1) y=y*x%p;
        x=x*x%p;
    }
    return y;
}

static int insert(scalar *row,int dim, scalar p) {
    for (int i=0;i<dim;i++) {
        scalar t=row[i]%p;
        if (t==0) continue;
        if (echelon[i][i]==0) {
            scalar u=inverse(t,p);
            for (int j=i;j<dim;j++) echelon[i][j]=(row[j]%p)*u%p;
            return 1;
        }
        for (int j=i+1;j<dim;j++) row[j]+=(p-t)*echelon[i][j];
    }
    return 0;
}

static int cube(int n) { return n>0 ? n*(n+1)*(n+2)/6 : 0; }

static int kernel(int m, const int *a, scalar p) {
    int dim=0, dep=0;
    for (int i=0;i<m;i++) for (int j=i;j<m;j++) for (int k=j;k<m;k++) {
        index3[i][j][k]=index3[i][k][j]=index3[j][i][k]=
        index3[j][k][i]=index3[k][i][j]=index3[k][j][i]=dim++;
    }
    assert(dim==cube(m));
    memset(echelon,0,sizeof echelon);
    for (int i=0;i<4;i++) {
        int q=m-a[i];
        scalar g[M]={1};
        for (int s=1;s<=q;s++) {
            scalar z=i*m+s;
            for (int j=s;j>=0;j--)
                g[j]=((j ? g[j-1]:0)+(p-z)*g[j])%p;
        }
        for (int b=0;b<a[i];b++) for (int c=b;c<a[i];c++)
            for (int d=c;d<a[i];d++) {
                scalar row[D]={0};
                for (int u=0;u<=q;u++) for (int v=0;v<=q;v++)
                    for (int w=0;w<=q;w++)
                        row[index3[b+u][c+v][d+w]]+=g[u]*g[v]%p*g[w];
                /* At most M^3+D products below p^2 are ever added per cell. */
                dep+=1-insert(row,dim,p);
            }
    }
    return dep;
}

static int overlap(int m,const int *a, int bits) {
    int h=m;
    for (int j=0;j<4;j++) if (bits&(1<<j)) h-=m-a[j];
    return cube(h);
}

static int max(int x,int y) {return x>y ? x:y;}

int main(void) {
    int count=0, excess=0, fail=0;
    puts("m,a,b,c,d,naive_cap,inclusion_exclusion,kernel_1000003,kernel_1000033");
    for (int m=1;m<=M;m++) for (int a=1;a<=m;a++) for (int b=1;b<=a;b++)
        for (int c=1;c<=b;c++) for (int d=1;d<=c;d++) {
            int A[]={a,b,c,d};
            int naive=max(0,cube(a)+cube(b)+cube(c)+cube(d)-cube(m));
            int exact=overlap(m,A,15);
            for (int i=0;i<4;i++) {
                int star=0, triangle=-overlap(m,A,15^(1<<i));
                exact+=triangle;
                for (int j=0;j<4;j++) {
                    if (j!=i) star+=overlap(m,A,(1<<i)|(1<<j));
                    for (int k=j+1;k<4;k++) {
                        int x=overlap(m,A,(1<<j)|(1<<k));
                        if (i==0) exact+=x;
                        if (j!=i && k!=i) triangle+=x;
                    }
                }
                naive=max(naive,max(star,triangle));
            }
            int r=kernel(m,A,1000003), s=kernel(m,A,1000033);
            printf("%d,%d,%d,%d,%d,%d,%d,%d,%d\n",m,a,b,c,d,naive,exact,r,s);
            count++;
            excess+=(naive<exact);
            int criterion=a<m && a+b+c+d<=3*m-3 && a+d>m && b+c>m;
            fail+=(r!=exact || s!=exact || naive>exact || (naive<exact)!=criterion);
        }
    fprintf(stderr,"tested=%d naive_undercounts=%d failures=%d\n",count,excess,fail);
    return fail!=0;
}
