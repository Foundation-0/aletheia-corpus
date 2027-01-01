// gcc -std=c11 -O3 -Wall -Wextra faraday_dynamics.c -o faraday_dynamics
// ./faraday_dynamics > A_scan.log
// Rule codes list f(0,0),f(0,1),...,f(2,2). Site 0 postcomposes f with p.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { MAX = 14348907 }; // 3^15
static int power[16], seen[MAX], next[MAX], prefix[MAX], depth[MAX], path[MAX];
static unsigned char fixed[MAX];
static int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
typedef struct { int max, order, recurrent, cycles, pre, worst, seed, basin; } Stats;
static int64_t vertices, graphs;
static int gcd(int a,int b) {
    while(b) { int r=a%b; a=b; b=r; }
    return a;
}

// Gauge row 0 of the density to zero, modulo constants and g(x)-g(y).
// Precompute the 728 nonzero candidates on lengths 4 through 8.
static signed char rho[729][6561];
static void densities(int L) {
    for(int j=0;j<power[L];j++) {
        int edges[9]={0};
        for(int i=0;i<L;i++) edges[3*(j/power[i]%3)+j/power[(i+1)%L]%3]++;
        for(int r=0;r<729;r++) {
            int s=0;
            for(int i=0;i<6;i++) s+=edges[i+3]*(r/power[i]%3-1);
            rho[r][j]=s;
        }
    }
}
static void build(int f[9],int p,int L) {
    int M=power[L-1], pair[9];
    for(int j=0;j<9;j++) pair[j]=f[(j%3)*3+j/3];
    prefix[0]=prefix[1]=prefix[2]=0;
    // Open chain with zero padding to precisely L-1 input digits.
    for(int m=9;m<=M;m*=3)
        for(int j=m-1;j>=0;j--) prefix[j]=3*prefix[j/3]+pair[j%9];
    for(int a=0;a<3;a++) for(int j=a*M;j<(a+1)*M;j++)
        next[j]=3*prefix[j/3]+perm[p][pair[j%9]]+M*f[3*a+j%3];
}
static Stats analyze(int f[9],int p,int L) {
    int N=power[L], stamp=0;
    build(f,p,L);
    vertices+=N; graphs++;
    memset(seen,0,N*sizeof(int));
    Stats s={.order=1};
    for(int j=0;j<N;j++) if(!seen[j]) {
        int x=j,n=0,start=stamp;
        while(!seen[x]) { seen[x]=++stamp; path[n++]=x; x=next[x]; }
        if(seen[x]>start) {
            int k=stamp-seen[x]+1;
            s.cycles++; s.recurrent+=k;
            if(s.max<k) s.max=k;
            if(s.order) {
                int64_t q=(int64_t)(s.order/gcd(s.order,k))*k;
                s.order=q>1000000000?0:(int)q; // 0 means over limit, never accepted.
            }
            for(int i=0;i<k;i++) {
                depth[path[--n]]=0;
                fixed[path[n]]=k==1;
            }
        }
        int d=depth[x], b=fixed[x];
        s.basin+=(stamp-start)*b;
        while(n) { depth[path[--n]]=++d; fixed[path[n]]=b; }
        if(d>s.pre) { s.pre=d; s.worst=0; }
        if(d==s.pre) { s.worst++; s.seed=j; }
    }
    if(!s.pre) s.worst=N;
    return s;
}
// Relabel only by colors commuting with p. Reflection preserves homogeneous stats.
static int canonical(int code,int f[9],int p) {
    for(int u=0;u<6;u++) for(int flip=0;flip<=!p;flip++) {
        int *r=perm[u],good=1,c=0;
        for(int a=0;a<3;a++) if(r[perm[p][a]]!=perm[p][r[a]]) good=0;
        if(!good) continue;
        for(int a=0;a<3;a++) for(int b=0;b<3;b++)
            c+=power[flip?r[b]*3+r[a]:r[a]*3+r[b]]*r[f[a*3+b]];
        if(c<code) return 0;
    }
    return 1;
}
static void label(const char *kind,int f[9],int p) {
    printf("%s %d%d%d ",kind,perm[p][0],perm[p][1],perm[p][2]);
    for(int i=0;i<9;i++) printf("%d",f[i]);
}
static int signal(Stats *s,int n) {
    int a=s[5].max-s[4].max,b=s[6].pre-2*s[5].pre+s[4].pre;
    if(a<=0 || b<=0 || s[8].recurrent<=200) return 0;
    for(int i=4;i<=n;i++) {
        if(s[i].order!=s[i].max || s[i].max!=s[4].max+(i-4)*a) return 0;
        if(i>=6 && s[i].pre-2*s[i-1].pre+s[i-2].pre!=b) return 0;
    }
    return 1;
}
// Full binary subalphabet, right shift with an optional flip at the seam.
static int conveyor(int f[9],int p) {
    for(int z=0;z<3;z++) if(perm[p][z]==z) {
        int ok=1;
        for(int a=0;a<3;a++) for(int b=0;b<3;b++)
            if(a!=z && b!=z && f[3*a+b]!=b) ok=0;
        if(ok) return 1;
    }
    return 0;
}
static void summary(Stats s) {
    printf(" %d/%d/%d/%d/%d",s.max,s.order,s.recurrent,s.cycles,s.pre);
}
static void check(int f[9],int p) {
    Stats s[16];
    label("CHECK",f,p);
    for(int L=4;L<=15;L++) {
        s[L]=analyze(f,p,L);
        summary(s[L]);
        printf("/%d/%d/",s[L].basin,s[L].worst);
        for(int i=0;i<L;i++) printf("%d",s[L].seed/power[i]%3);
    }
    if(!signal(s,15)) { puts(" REJECTED_EXTENSION"); return; }
    puts(conveyor(f,p)?" KILLED_TRIVIAL binary_shift":" CANDIDATE");
    for(int i=0;i<14;i++) for(int j=0;j<(i<9?2:1);j++) {
        int h[9],r=p;
        memcpy(h,f,sizeof h);
        if(i<9) h[i]=(h[i]+1+j)%3;
        else r=(p+i-8)%6;
        label("NEIGHBOR",h,r);
        int exact=1;
        for(int L=4;L<=12;L++) {
            Stats a=analyze(h,r,L);
            summary(a);
            if(a.max!=s[L].max || a.order!=s[L].order ||
               a.pre!=s[L].pre || a.recurrent!=s[L].recurrent) exact=0;
        }
        puts(exact?" SAME":" CHANGED");
    }
}
typedef struct {int f[9],p; unsigned char alive[729]; Stats s[13];} Rule;
static Rule rules[20000];
int main(void) {
    for(int i=0;i<=15;i++) power[i]=i?power[i-1]*3:1;
    int nr=0;
    for(int p=0;p<=3;p+=(p?2:1)) {
        int start=nr;
        for(int c=0;c<19683;c++) {
            Rule *a=rules+nr;
            for(int j=0;j<9;j++) a->f[j]=c/power[j]%3;
            if(!canonical(c,a->f,p)) continue;
            a->p=p;
            memset(a->alive,1,sizeof a->alive);
            a->alive[364]=0; // zero density
            nr++;
        }
        printf("GROUP %d %d\n",p,nr-start);
    }
    for(int L=4;L<=12;L++) {
        if(L<=8) densities(L);
        for(int i=0;i<nr;i++) {
            Rule *a=rules+i;
            if(L>8 && a->p) continue;
            a->s[L]=analyze(a->f,a->p,L);
            if(L<=8) for(int r=0;r<729;r++) if(a->alive[r]) {
                for(int x=0;x<power[L];x++) if(rho[r][x]!=rho[r][next[x]]) {
                    a->alive[r]=0;
                    break;
                }
            }
        }
    }
    int flags=0,inv=0;
    printf("BASE graphs=%lld states=%lld\n",(long long)graphs,(long long)vertices);
    for(int i=0;i<nr;i++) {
        Rule *a=rules+i;
        label("SCAN",a->f,a->p);
        for(int L=4;L<=(a->p?8:12);L++) summary(a->s[L]);
        printf(" rho");
        for(int r=0;r<729;r++) if(a->alive[r]) { printf("/%d",r); inv++; }
        puts("");
        if(signal(a->s,8)) { flags++; check(a->f,a->p); }
    }
    printf("TOTAL graphs=%lld states=%lld densities=%d flags=%d cpu_seconds=%.6f\n",
           (long long)graphs,(long long)vertices,inv,flags,(double)clock()/CLOCKS_PER_SEC);
}
