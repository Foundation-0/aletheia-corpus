// Exact opposite-corner walk counts. Rows of each K use at most 256 bits.
#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <time.h>
#define FOR(i,n) for(int i=0;i<(n);++i)
int m,p[8],a[16][16],b[16][16],s[16][16],cnt,eq,extra;
long trace4(int h[][16]){
    int n=2*m,N=n*n;
    uint64_t w[256][4]={{0}};
    FOR(i,n)FOR(j,n)FOR(k,n)FOR(l,n)if(h[i][l]==h[k][j])
        w[i*n+j][(k*n+l)/64]|=UINT64_C(1)<<((k*n+l)%64);
    long r=N*n*n;
    FOR(i,N)FOR(j,i){
        int c=0;
        FOR(t,4)c+=__builtin_popcountll(w[i][t]&w[j][t]);
        r+=2*c*c;
    }
    return r;
}
long gap(void){ // additive energies of the displacement and of the permutation graph
    int d[8]={0},sum[8]={0},graph[8][8]={{0}},D=0,E=0,H=0;
    FOR(i,m)D+=1+2*d[(p[i]+m-i)%m]++;
    FOR(i,m)FOR(j,m){
        int x=(i+j)%m,y=(p[i]+p[j])%m;
        E+=1+2*sum[(y+m-x)%m]++;
        H+=1+2*graph[x][y]++;
    }
    return 4L*m*(m*m*m*m-2*m*m*D+2*E-m*H);
}
void check(int twist){
    FOR(x,2*m)FOR(y,2*m){
        int i=x/m,j=y/m;
        int z=(i^j)*m+(x+(i?p[y%m]:y%m)+(twist>>(4*(2*i+j))&15))%m;
        s[x][y]=z; a[z][y]=x; b[x][z]=y;
    }
    long u=trace4(a),v=trace4(b),w=trace4(s);
    int affine=1,split=!(m%2);
    FOR(i,m){affine&=p[i]==p[1]*i%m; split&=p[i]==(p[i%2]+i-i%2)%m;}
    assert(u==w && u>=v && u-v==gap() && (u==v)==(affine||split));
    cnt++; eq+=u==v; extra+=u==v&&!affine;
    if(m==3&&p[1]==2)assert(u==3888);
}
void perm(int i,int used){
    if(i==m){check(0x3120);return;}
    FOR(j,m)if(!(used>>j&1)){p[i]=j;perm(i+1,used|(1<<j));}
}
int main(void){
    for(m=2;m<=8;m++){
        cnt=eq=extra=0;
        perm(1,1);
        int ties[]={0,0,1,2,2,4,4,6,6}; assert(eq==ties[m]);
        printf("m=%d tested=%d ties=%d nonlinear=%d\n",m,cnt,eq,extra);
    }
    m=3; p[1]=2; p[2]=1;
    FOR(i,3)FOR(j,3)FOR(k,3)FOR(l,3)check(i+16*j+256*k+4096*l);
    printf("81 twists, CPU %.3fs\n",(double)clock()/CLOCKS_PER_SEC);
}
