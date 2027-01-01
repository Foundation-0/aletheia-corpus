// gcc -O3 miracle_2.c -o miracle_2 && ./miracle_2
// Exact independent check by leaf peeling and forward basin aggregation.
#include <assert.h>
#include <stdio.h>
#include <time.h>
enum { N=14348907 };
static int succ[N],deg[N],queue[N],dist[N],mass[N];
int main(void) {
    int a=2,b=3,n=81;
    puts("L recurrent max cycles transient worst_count worst_seed fixed_basin");
    for(int L=4;L<=15;L++,n*=3) {
        for(int i=0;i<n;i++) deg[i]=dist[i]=0,mass[i]=1;
        for(int i=0;i<n;i++) {
            int s=0;
            for(int k=1;k<n;k*=3) {
                int x=i/k%3, y=(k*3==n?i:i/(3*k))%3;
                s+=k*((1+(x==0)-(y==2)+(k==1))%3);
            }
            succ[i]=s; deg[s]++;
        }
        int end=0,period=0,cycles=0,fixed=0;
        for(int i=0;i<n;i++) if(!deg[i]) queue[end++]=i;
        for(int i=0;i<end;i++) {
            int u=queue[i],v=succ[u];
            mass[v]+=mass[u];
            if(!--deg[v]) queue[end++]=v;
        }
        for(int i=0;i<n;i++) if(deg[i]) {
            int length=0,t=i;
            do { deg[t]=0; t=succ[t]; length++; } while(t!=i);
            assert((2*(L-1))%length==0);
            if(length>period) period=length;
            if(length==1) { assert(i==(n-3)/2); fixed=mass[i]; }
            cycles++;
        }
        int worst=0,count=0,seed=0;
        for(int i=end;i-->0;) {
            int u=queue[i],d=dist[u]=1+dist[succ[u]];
            if(d>worst) { worst=d; count=0; seed=u; }
            if(d==worst) count++;
        }
        assert(n-end==(1<<L)+1 && period==2*(L-1) && fixed==b);
        assert(worst==(L-1)*(L-1)+1 && count==1);
        printf("%d %d %d %d %d %d ",L,n-end,period,cycles,worst,count);
        for(int i=0;i<L;i++,seed/=3) {
            assert(seed%3==(i==0?1:i<=L/2?2:0));
            printf("%d",seed%3);
        }
        printf(" %d\n",fixed);
        int c=a+b; a=b; b=c;
    }
    printf("cpu_seconds=%.6f\n",(double)clock()/CLOCKS_PER_SEC);
}
