#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
// Miracle W2C-1: Co-Evolving Skew-Majority Oriented Graphs (Gauss-Seidel)
// s_i(t+1)=sgn(sum_j w_ij A_ij(t) s_j(t)); A_ij(t+1)=-A_ij(t) iff s_i(t+1)=s_j(t+1)=-1
static inline uint64_t sm64(uint64_t *x){
    uint64_t z=(*x+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
}
static int run_graph(int n, const double w[24][24], int8_t A[24][24], int8_t s[24], int *sp_out, int *wf_ok){
    static const int8_t WF[8]={1,1,-1,1,1,-1,-1,-1};
    int8_t hs[400][24], hA[400][24][24];
    for(int t=0;t<400;t++){
        memcpy(hs[t],s,n); memcpy(hA[t],A,n*24);
        for(int j=0;j<t;j++) if(!memcmp(hs[j],s,n)&&!memcmp(hA[j],A,n*24)){
            int p=t-j, sp=p;
            for(int d=1;d<=p;d++) if(p%d==0){
                int ok=1; for(int k=0;k<p&&ok;k++) if(memcmp(hs[j+k],hs[j+k%d],n)) ok=0;
                if(ok){ sp=d; break; }
            }
            *sp_out=sp; *wf_ok=(sp==8);
            for(int i=0;i<n&&*wf_ok;i++){
                int m=0;
                for(int ph=0;ph<8&&!m;ph++){ int ok=1; for(int k=0;k<8&&ok;k++) if(hs[j+k][i]!=WF[(k+ph)&7]) ok=0; if(ok) m=1; }
                if(!m) *wf_ok=0;
            }
            return p;
        }
        int8_t ns[24];
        for(int i=0;i<n;i++){ double sum=0; for(int j=0;j<n;j++) if(A[i][j]) sum+=w[i][j]*A[i][j]*s[j]; ns[i]=(sum>0)?1:-1; }
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(A[i][j]&&ns[i]==-1&&ns[j]==-1){ A[i][j]=-A[i][j]; A[j][i]=-A[j][i]; }
        memcpy(s,ns,n);
    }
    return -1;
}
int main(void){
    uint64_t rng=0x20270101cafeULL; int p8=0, p16=0, bad=0, total=500;
    for(int tr=0;tr<total;tr++){
        int n=3+(tr%20); double w[24][24]={0}; int8_t A[24][24]={0}, s[24];
        for(int i=0;i<n;i++){
            s[i]=(sm64(&rng)&1)?1:-1;
            for(int j=i+1;j<n;j++) if(j==i+1||(sm64(&rng)%10)<5){
                double u=(double)(sm64(&rng)>>11)/9007199254740992.0;
                w[i][j]=w[j][i]=exp((u*2-1)*5.0)+1e-9*(i*29+j+1);
                A[i][j]=(sm64(&rng)&1)?1:-1; A[j][i]=-A[i][j];
            }
        }
        int sp=0, wf=0, p=run_graph(n,w,A,s,&sp,&wf);
        if(p==8) p8++; else if(p==16) p16++; else bad++;
        if(sp!=8||!wf) bad++;
    }
    printf("MIRACLE_W2C_1: %d weighted graphs (n=3..22): P8=%d P16=%d viol=%d (all ++-++---)\n",total,p8,p16,bad);
    return bad?1:0;
}
