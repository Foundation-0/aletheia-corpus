#include <assert.h>
#include <stdio.h>
#include <string.h>
typedef unsigned U; typedef unsigned long long Count;
#define deg(x) __builtin_popcount((unsigned)(x))
static U n, row[9], max_tail;
static Count sorted, labels, periods[10];
static const U fact[]={1,1,2,6,24,120,720,5040,40320,362880};
static void orbit(Count weight) {
    U state[64][9]={{0}}, t=0;
    memcpy(state[0],row,n*sizeof(U));
    for (;;) {
        U *r=state[t], win=0;
        for (U i=0;i<n;i++) if (2*deg(r[i])>=n) win|=1u<<i;
        t++; assert(t<64);
        for (U i=0;i<n;i++) state[t][i]=(win>>i&1) ? r[i]&win : r[i]|win;
        for (U s=0;s<t;s++) if (!memcmp(state[t],state[s],n*sizeof(U))) {
            U m=t-s;
            assert(2*s<=n*(n-1) && (m==2 || ((n&1) && !(n%m))));
            if (m==2) for (U i=0;i<n;i++) {
                U block=(win>>i&1) ? win : ((1u<<n)-1)^win, d=deg(r[i]&block);
                assert((block==win || !(r[i]&win)) && d+n/2>=deg(block) && d<n-n/2);
            } else { // Equal regular blocks have these score multiplicities.
                U b=n/m, sizes[9]={0};
                for (U i=0;i<n;i++) { U x=deg(r[i]); assert(x%b==b/2); sizes[x/b]++; }
                for (U i=0;i<m;i++) assert(sizes[i]==b);
            }
            periods[m]+=weight; sorted++; labels+=weight;
            if (max_tail<s) max_tail=s;
            return;
        }
    }
}
static void enumerate(U i,U lower,U ties,Count weight) {
    if (i==n) { orbit(weight); return; }
    U fixed=row[i], rest=((1u<<n)-1)&~((2u<<i)-1);
    for (U j=rest;;j=(j-1)&rest) { // only nondecreasing degrees, upper bound by suffix mean
        U d=deg(fixed|j);
        if (d>=lower && 2*d<=n+i-1) {
            row[i]=fixed|j;
            for (U k=i+1;k<n;k++) row[k]=(row[k]&((1u<<i)-1))|(!(j>>k&1)<<i);
            U same=d==lower ? ties+1 : 1;
            enumerate(i+1,d,same,weight/same);
        }
        if (!j) return;
    }
}
int main(void) {
    for (n=1;n<=9;n++) {
        row[0]=0; sorted=labels=max_tail=0; memset(periods,0,sizeof periods);
        enumerate(0,0,0,fact[n]); assert(labels==(1ull<<(n*(n-1)/2)));
        printf("n=%u sorted=%llu labeled=%llu tail=%u",n,sorted,labels,max_tail);
        for (U m=1;m<=n;m++) {
            assert(!!periods[m]==((m==2 && n!=3)||((n&1)&&!(n%m))));
            if (periods[m]) printf(" P%u=%llu",m,periods[m]);
        }
        puts("");
    }
}
