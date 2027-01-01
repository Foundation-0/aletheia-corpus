// Search all reduced Latin squares of order six. Check the collision by a matrix polynomial.
#include <stdio.h>
#include <time.h>
#include <assert.h>
#define N 6
#define M 36
#define FOR(i,n) for(int i=0;i<(n);i++)
int a[N][N],b[N][N],s[N][N],r[N],c[N],hist[46],eq,less,more,all;
int moment(int h[N][N],int *special){
    unsigned long long v[M]={0};
    int p[M][M],q[M][M]={{0}},d[M][N],m=0;
    FOR(i,N)FOR(j,N){
        int len=0,x=N*i+j;
        FOR(k,N)FOR(l,N)if(h[i][l]==h[k][j]){
            d[x][len++]=N*k+l;
            v[x]|=1ULL<<(N*k+l);
        }
        assert(len==N);
    }
    FOR(i,M)FOR(j,M){
        p[i][j]=__builtin_popcountll(v[i]&v[j]);
        m+=p[i][j]*p[i][j];
    }
    if(m!=3888){*special=0;return m;}
    FOR(i,M)FOR(j,M)FOR(t,N)q[i][j]+=p[d[i][t]][j];
    FOR(i,M)FOR(j,M){
        int u=0;
        FOR(t,N)u+=q[d[i][t]][j];
        if(u-6*q[i][j]-9*p[i][j]+54*(int)(v[i]>>j&1))*special=0;
    }
    return m;
}
void check(void){
    int I=0,special=1;
    FOR(i,N)FOR(j,N){
        a[s[i][j]][j]=i; b[i][s[i][j]]=j;
        FOR(k,i)FOR(l,j)I+=s[i][j]==s[k][l]&&s[i][l]==s[k][j];
    }
    int A=moment(a,&special),B=moment(b,&special),S=moment(s,&special);
    all++; eq+=A==B&&B==S;less+=S<B;more+=S>B;
    if(special) hist[I]++;
}
void rec(int i,int j){
    if(i==N){check();return;}
    for(int m=63&~(r[i]|c[j]);m;m&=m-1){
        int u=m&-m;r[i]^=u;c[j]^=u;s[i][j]=__builtin_ctz(u);
        rec(i+(j==5),j==5?1:j+1);r[i]^=u;c[j]^=u;
    }
}
int main(void){
    FOR(i,N){s[0][i]=s[i][0]=i;r[i]=c[i]=1<<i;}
    rec(1,1);
    assert(all==9408&&eq==3000&&less==2136&&more==2136);
    FOR(i,46)assert(hist[i]==(i==0?40:i==27?20:0));
    printf("%d reduced, %d all equal, S<B %d, S>B %d\n",all,eq,less,more);
    FOR(i,46)if(hist[i])printf("collision I=%d count=%d\n",i,hist[i]);
    printf("CPU %.4fs\n",(double)clock()/CLOCKS_PER_SEC);
}
