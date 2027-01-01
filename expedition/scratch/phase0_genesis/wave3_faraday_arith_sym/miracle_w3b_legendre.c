// Direct cycle census. F lifts a/(x+1), G=HF^{-1}, H lifts inversion.
#include <stdio.h>
#include <assert.h>
typedef long long I;
enum { N=90000 };
int chi[200],inv[N],next[N],deg[N],queue[N],hist[N];
int inverse(int x,int q){
    int r=q,s=x,u=0,v=1;
    while(s){ int t=r/s; r-=t*s; u-=t*v; t=r;r=s;s=t;t=u;u=v;v=t; }
    return r==1?(u+q)%q:0;
}
int main(void){
    I states=0,graphs=0,cycles=0;
    for(int p=5;p<=199;p++){
        int i=2; while(i*i<=p && p%i)i++;
        if(i*i<=p)continue;
        for(i=1;i<p;i++)chi[i]=-1;
        for(i=1;i<p;i++)chi[i*i%p]=1;
        for(int q=p;q<N;q*=p){
            for(i=0;i<q;i++)inv[i]=inverse(i,q);
            for(int a=1;a<p;a++)for(int t=p;t<=q;t*=p){
                // t=p^v, including trace zero. Make off-diagonals vary too.
                I b=p*(a+1),c=p*(2*a+1),d=p*(3*a+1);
                for(int x=0;x<q;x++){
                    I u=b*x+a+c,w=(1+d)*x+1+b;
                    if(chi[x%p]<0){
                        I y=((1+b)*x-a-c)%q,z=(b-(1+d)*x)%q;
                        u=b*y+(1+d)*z; w=(1+c)*y+(t-b)*z;
                    }
                    int f=chi[x%p]?((u%q+q)%q)*inv[(w%q+q)%q]%q:0;
                    next[x]=f; deg[f]++;
                }
                int n=0;
                for(i=0;i<q;i++)if(!deg[i])queue[n++]=i;
                for(i=0;i<n;i++)if(!--deg[next[queue[i]]])queue[n++]=next[queue[i]];
                for(i=0;i<q;i++)if(deg[i]){
                    int mask=0,len=0;
                    for(int x=i;deg[x];x=next[x]){ deg[x]=0;mask|=1<<(1+chi[x%p]);len++; }
                    if(mask==5){ hist[len]++;cycles++; }
                }
                int special=chi[a]!=chi[2],r=q/t;
                int count=(p-2-chi[p-1]+2*chi[a]-4*special)/8;
                if(count)hist[4*r]-=count*(t/p);
                if(special){
                    hist[2]--;
                    for(int h=p;h<q;h*=p){
                        int s=r>h?r/h:1;
                        hist[4*s]-=(q/h-q/h/p)/(2*s);
                    }
                }
                for(i=1;i<=q;i++)assert(!hist[i]);
                graphs++;states+=q;
            }
        }
    }
    assert(graphs==13620 && states==212895308 && cycles==12464142);
    printf("A  graphs=%lld  states=%lld  mixed cycles=%lld\n",graphs,states,cycles);
}
