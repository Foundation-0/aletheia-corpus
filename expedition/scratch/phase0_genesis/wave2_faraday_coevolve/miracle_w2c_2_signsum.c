#include <stdio.h>
#include <stdint.h>
#include <math.h>
// Miracle W2C-2: Odd-Order Discontinuous Sign-Switched Alternating-Sum Recurrence on R^d
// x_{t+1} = sgn(x_t) * sum_{j=0}^{d-1} (-1)^j x_{t-j}
static inline uint64_t sm64(uint64_t *x){
    uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static inline double ru(uint64_t *r){ return ((double)(sm64(r)>>11)/9007199254740992.0)*2.0-1.0; }
static int find_per(int d, const double *v0, int maxt){
    if(d<2||d>9) return -1;
    double v[10], norm=1.0;
    for(int i=0;i<d;i++){ v[i]=v0[i]; if(fabs(v0[i])>norm) norm=fabs(v0[i]); }
    double tol=1e-7*norm;
    for(int t=1;t<=maxt;t++){
        double s=0; for(int j=0;j<d;j++) s+=((j&1)?-1.0:1.0)*v[d-1-j];
        double nxt=(v[d-1]>0)?s:-s;
        if(!isfinite(nxt)||fabs(nxt)>1e10) return -1;
        for(int i=0;i<d-1;i++) v[i]=v[i+1];
        v[d-1]=nxt;
        int eq=1; for(int i=0;i<d;i++) if(fabs(v[i]-v0[i])>tol){ eq=0; break; }
        if(eq) return t;
    }
    return -1;
}
int main(void){
    int bad=0; uint64_t rng=0x13579bdf2468ace0ULL;
    for(int d=2;d<=6;d+=2){
        int divg=0;
        for(int k=0;k<50;k++){
            double v0[10]; for(int i=0;i<d;i++) v0[i]=ru(&rng)*10+1e-9*(i+1.41421);
            if(find_per(d,v0,400)<0) divg++;
        }
        printf("MIRACLE_W2C_2 even d=%d: diverged=%d/50\n",d,divg);
        if(divg!=50) bad++;
    }
    int c4=0,c36=0,c44=0,c52=0,other3=0;
    for(int k=0;k<50000;k++){
        double z=1.0-2.0*(k+0.5)/50000.0, r=sqrt(fmax(0.0,1.0-z*z)), ph=k*2.399963229728653+1e-7*ru(&rng);
        double v0[3]={r*cos(ph), r*sin(ph), z}; int p=find_per(3,v0,100);
        if(p==4) c4++; else if(p==36) c36++; else if(p==44) c44++; else if(p==52) c52++; else other3++;
    }
    printf("MIRACLE_W2C_2 odd  d=3 (50k S^2): P={4:%d, 36:%d, 44:%d, 52:%d} other=%d\n",c4,c36,c44,c52,other3);
    if(other3) bad++;
    int ds[3]={5,7,9}, ns[3]={500,200,60}, mt[3]={2000,4000,12000};
    for(int di=0;di<3;di++){
        int d=ds[di], ok=0, divd=0, maxp=0;
        for(int k=0;k<ns[di];k++){
            double v0[10]; for(int i=0;i<d;i++) v0[i]=ru(&rng)*10+1e-9*(i+1.61803);
            int p=find_per(d,v0,mt[di]);
            if(p>0){ ok++; if(p%(d+1)==0) divd++; if(p>maxp) maxp=p; }
        }
        printf("MIRACLE_W2C_2 odd  d=%d: periodic=%d/%d div_by_%d=%d/%d maxP=%d\n",d,ok,ns[di],d+1,divd,ok,maxp);
        if(ok!=ns[di]||divd!=ok) bad++;
    }
    return bad?1:0;
}
