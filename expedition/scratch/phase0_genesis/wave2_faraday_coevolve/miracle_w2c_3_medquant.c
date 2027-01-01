#include <stdio.h>
#include <stdint.h>
#include <math.h>
// Miracle W2C-3: Non-Invertible Discontinuous Median-Sign Irrational-Annihilation Quantizers
// Lag-1: x_{t+1} = x_t - med(x_t,x_{t-1},x_{t-2}) + sgn(x_t - x_{t-1}) -> ALL R^3 snaps to 3 Z cycles {13+,13-,32}
// Lag-2: x_{t+1} = x_t - med(x_t,x_{t-1},x_{t-2}) + sgn(x_t - x_{t-2}) -> ALL R^3 snaps to chiral Z 7-cycles
static inline uint64_t sm64(uint64_t *x){
    uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static inline double ru(uint64_t *r){ return ((double)(sm64(r)>>11)/9007199254740992.0)*2.0-1.0; }
static inline double med3(double a,double b,double c){
    if(a>b){double t=a;a=b;b=t;} if(b>c){double t=b;b=c;c=t;} if(a>b){double t=a;a=b;b=t;} return b;
}
static inline double sgn(double x){ return (x>1e-13)?1.0:((x<-1e-13)?-1.0:0.0); }
static int run_one(int lag, double a, double b, double c, int *tr_out, int *is_int, double *amp){
    double h[2005]; h[0]=a; h[1]=b; h[2]=c;
    for(int t=0;t<2000;t++){
        double nxt = c - med3(c,b,a) + sgn(lag==1 ? (c-b) : (c-a));
        a=b; b=c; c=nxt; h[t+3]=nxt;
        for(int j=t;j>=0&&j>=t-40;j--){
            if(fabs(h[j]-a)<1e-9&&fabs(h[j+1]-b)<1e-9&&fabs(h[j+2]-c)<1e-9){
                int p=(t+1)-j; *tr_out=j; *is_int=1; *amp=0;
                for(int k=j;k<j+p;k++){
                    if(fabs(h[k]-round(h[k]))>1e-6) *is_int=0;
                    if(fabs(h[k])>*amp) *amp=fabs(h[k]);
                }
                return p;
            }
        }
    }
    return -1;
}
int main(void){
    uint64_t rng=0xfedcba9876543210ULL;
    int bad=0, N=10000;
    for(int lag=1;lag<=2;lag++){
        int c7=0,c13=0,c32=0,other=0,nonint=0,maxT=0; double maxA=0;
        for(int k=0;k<N;k++){
            double sc=pow(10.0,(k%9)-4); // 1e-4 .. 1e4
            double a=ru(&rng)*sc+1e-11*M_PI, b=ru(&rng)*sc+1e-11*M_E, c=ru(&rng)*sc+1e-11*M_SQRT2;
            int tr=0, ii=0; double amp=0;
            int p=run_one(lag,a,b,c,&tr,&ii,&amp);
            if(p==7) c7++; else if(p==13) c13++; else if(p==32) c32++; else other++;
            if(!ii) nonint++;
            if(tr>maxT) maxT=tr;
            if(amp>maxA) maxA=amp;
        }
        // Also extreme aspect ratio adversarial triple (1e5, 1e5-1e-5, 1e5-2e-5)
        int atr=0, aii=0; double aamp=0;
        int ap=run_one(lag,1e5,1e5-1e-5,1e5-2e-5,&atr,&aii,&aamp);
        if(lag==1 && (c13+c32!=N || nonint || fabs(maxA-13.0)>1e-6 || (ap!=13&&ap!=32) || !aii)) bad++;
        if(lag==2 && (c7!=N || nonint || fabs(maxA-7.0)>1e-6 || ap!=7 || !aii)) bad++;
        printf("MIRACLE_W2C_3 lag-%d (N=%d, 1e-4..1e4): P7=%d P13=%d P32=%d other=%d nonint=%d maxT=%d maxAmp=%.0f | adv1e5: tr=%d P=%d int=%d\n",
            lag,N,c7,c13,c32,other,nonint,maxT,maxA,atr,ap,aii);
    }
    return bad?1:0;
}
