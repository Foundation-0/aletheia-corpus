#include <stdio.h>
#include <assert.h>
#define L 90
int a[5], m, e, w[L], pf[L], samples, four, high, loss, diag, mixed, fails;
int gcd(int x,int y){ return y?gcd(y,x%y):x; }
int in(int x){ return x>=0 && x>=w[x%m]; }
int betti(int bound){ // Sum (components - 1) on the divisor graphs.
    int ans=0;
    for(int n=1;n<=bound;n++) if(in(n)){
        int c[5], count=0;
        for(int i=0;i<e;i++) if(in(n-a[i])){
            c[i]=i; count++;
            for(int j=0;j<i;j++) if(in(n-a[i]-a[j]) && c[j]!=i){
                int old=c[j]; count--;
                for(int k=0;k<i;k++) if(in(n-a[k]) && c[k]==old)c[k]=i;
            }
        }
        ans+=count-1;
    }
    return ans;
}
void sweep(int k,int g,int limit){
    if(k<e){ for(int i=k?a[k-1]+1:e;i<=limit;i++) a[k]=i,sweep(k+1,gcd(i,g),limit); return; }
    if(g!=1)return;
    m=a[0]; for(int i=1;i<m;i++)w[i]=L*L;
    for(int j=1;j<e;j++){ // Two laps of each cycle of addition by a[j] modulo m.
        int d=gcd(m,a[j]),r=a[j]%m;
        for(int i=0;i<d;i++)for(int lap=0,u=i;lap<2;lap++)do{
            int v=u+r; if(v>=m)v-=m;
            if(w[v]>w[u]+a[j])w[v]=w[u]+a[j];
            u=v;
        }while(u!=i);
    }
    for(int i=1;i<e;i++)for(int j=0;j<i;j++)if(in(a[i]-a[j]))return;
    int t=0,top=0,mask=0,bad=0;
    for(int i=1;i<m;i++){
        int p=w[i]-m,ok=1;
        for(int j=1;j<e;j++)if(!in(p+a[j]))ok=0;
        if(ok)pf[t++]=p;
        if(w[i]>top)top=w[i];
    }
    for(int i=0;i<t;i++)for(int j=0;j<e+t;j++){
        int x=pf[i]+(j<e?a[j]:pf[j-e]);
        for(int h=0;h<e;h++)if(x==a[h])mask|=1<<h;
        if(j>=e+i && !in(x)){
            bad++; if(j==e+i)diag++; else { mixed++; if(e<=4)assert(t==3); }
        }
    }
    samples++; four+=(t==4); high+=(t>=5); loss+=(t==4 && mask!=0);
    fails+=(bad&&t>=4)||(mask&&t>=5);
    if(e<=4)assert(!fails);
    if(e==4 && t==4 && mask)assert(!(mask&(mask-1)) && betti(top+a[e-1])==7);
}
int main(void){ for(e=3;e<=5;e++){
        samples=four=high=loss=diag=mixed=fails=0; sweep(0,0,e==5?40:L);
        assert(e==3?samples==74364:e==4?samples==1220155 && loss==5918:samples==98998 && fails==5994);
        printf("B  e=%d samples=%d t4=%d losses=%d t>=5=%d diagonal=%d mixed=%d threshold violations=%d\n",e,samples,four,loss,high,diag,mixed,fails);
    }
}
