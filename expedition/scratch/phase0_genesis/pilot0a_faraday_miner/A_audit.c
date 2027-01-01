// Audit every CHECK and NEIGHBOR row via a separate direct-digit graph and indegree peeling.
// gcc -O3 A_audit.c -o A_audit && ./A_audit < A_scan.log > A_audit.log
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdlib.h>
enum { N=14348907 };
static int succ[N],deg[N],queue[N],dist[N],mass[N];
static int gcd(int x,int y) { return y?gcd(y,x%y):x; }
int main(void) {
    char line[8192];
    int rows=0,graphs=0,states=0;
    while(fgets(line,sizeof line,stdin)) {
        int full=!strncmp(line,"CHECK ",6);
        if(!full && strncmp(line,"NEIGHBOR ",9)) continue;
        strtok(line," ");
        char *p=strtok(NULL," "),*f=strtok(NULL," ");
        int n=81;
        rows++;
        for(int L=4;L<=(full?15:12);L++,n*=3) {
            graphs++; states+=n;
            int a,b,c,d,e,g,h;
            char seed[20];
            int read=sscanf(strtok(NULL," "),"%d/%d/%d/%d/%d/%d/%d/%19s",&a,&b,&c,&d,&e,&g,&h,seed);
            assert(read==(full?8:5));
            for(int i=0;i<n;i++) deg[i]=dist[i]=0,mass[i]=1;
            for(int i=0;i<n;i++) {
                int s=0;
                for(int k=1;k<n;k*=3) {
                    int x=i/k%3,y=(k*3==n?i:i/(3*k))%3,z=f[3*x+y]-'0';
                    s+=k*(k==1?p[z]-'0':z);
                }
                succ[i]=s; deg[s]++;
            }
            int end=0,period=0,cycles=0,fixed=0,order=1;
            for(int i=0;i<n;i++) if(!deg[i]) queue[end++]=i;
            for(int i=0;i<end;i++) {
                int u=queue[i],v=succ[u];
                mass[v]+=mass[u];
                if(!--deg[v]) queue[end++]=v;
            }
            for(int i=0;i<n;i++) if(deg[i]) {
                int length=0,t=i;
                do { deg[t]=0; t=succ[t]; length++; } while(t!=i);
                if(length>period) period=length;
                if(length==1) fixed+=mass[i];
                long long z=(long long)order*length/gcd(order,length);
                order=z>1000000000?0:(int)z;
                cycles++;
            }
            int worst=0,count=0,witness=0;
            for(int i=end;i-->0;) {
                int u=queue[i],t=dist[u]=1+dist[succ[u]];
                if(t>worst) { worst=t; count=0; witness=u; }
                if(t==worst) count++;
            }
            assert(period==a && order==b && n-end==c && cycles==d && worst==e);
            if(full) {
                assert(fixed==g && count==h && count==1);
                for(int i=0;i<L;i++,witness/=3) assert(witness%3==seed[i]-'0');
            }
        }
    }
    assert(rows==144);
    printf("PASS rows=%d graphs=%d states=%d cpu_seconds=%.6f\n",
           rows,graphs,states,(double)clock()/CLOCKS_PER_SEC);
}
