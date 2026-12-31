// five130 B: all sets of five distinct speeds in [1,B] with ML < 1/5.
// For each: exact ML = p/q (lowest terms) from the candidate times m/(v_i+v_j); prints primitive ones with their value
// and whether they lie on a critical product ({a,2a,3a,4a,b} or {a,3a,4a,7a,b} up to order).
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll gcd(ll a,ll b){ while(b){ ll t=a%b; a=b; b=t; } return a<0?-a:a; }
static int lonely(const int*v){
    for(int i=0;i<5;i++) for(int j=i;j<5;j++){ int s=v[i]+v[j];
        for(int m=1;2*m<=s;m++){ int ok=1;
            for(int l=0;l<5;l++){ int x=(int)(((ll)v[l]*m)%s); int d=x<s-x?x:s-x; if(5*d<s){ ok=0; break; } }
            if(ok) return 1; } }
    return 0; }
static void exactml(const int*v,ll*P,ll*Q){ ll bp=0,bq=1;
    for(int i=0;i<5;i++) for(int j=i;j<5;j++){ ll s=v[i]+v[j];
        for(ll m=1;2*m<=s;m++){ ll d=s; for(int l=0;l<5;l++){ ll x=(v[l]*m)%s; ll dd=x<s-x?x:s-x; if(dd<d) d=dd; }
            if(d*bq>bp*s){ bp=d; bq=s; } } }
    ll g=gcd(bp,bq); *P=bp/g; *Q=bq/g; }
static int onprod(const int*w){ // w sorted primitive set
    static const int pat[2][4]={{1,2,3,4},{1,3,4,7}};
    for(int p=0;p<2;p++) for(int skip=0;skip<5;skip++){ int r[4],k=0; for(int i=0;i<5;i++) if(i!=skip) r[k++]=w[i];
        // r must be a*pat
        if(r[0]%pat[p][0]) continue; int a=r[0]/pat[p][0]; int ok=1; for(int i=0;i<4;i++) if(r[i]!=a*pat[p][i]) ok=0; if(ok) return 1; }
    return 0; }
int main(int argc,char**argv){
    int B=atoi(argv[1]); long tot=0,prim=0,prod=0,bad=0; int v[5];
    for(v[0]=1;v[0]<=B;v[0]++) for(v[1]=v[0]+1;v[1]<=B;v[1]++) for(v[2]=v[1]+1;v[2]<=B;v[2]++)
    for(v[3]=v[2]+1;v[3]<=B;v[3]++) for(v[4]=v[3]+1;v[4]<=B;v[4]++){
        if(lonely(v)) continue; tot++; ll P,Q; exactml(v,&P,&Q); if(Q-5*P!=1) bad++;
        ll g=gcd(gcd(gcd(v[0],v[1]),gcd(v[2],v[3])),v[4]);
        if(g==1){ prim++; int op=onprod(v); if(op) prod++; printf("%d %d %d %d %d  ML=%lld/%lld %s\n",v[0],v[1],v[2],v[3],v[4],P,Q,op?"product":"NEITHER"); } }
    printf("B=%d: ML<1/5: %ld (q-5p!=1: %ld), primitive %ld, on products %ld, neither %ld\n",B,tot,bad,prim,prod,prim-prod);
}
