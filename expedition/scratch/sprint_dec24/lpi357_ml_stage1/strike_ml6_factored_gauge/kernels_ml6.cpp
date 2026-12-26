// ML-5b numerical conventions: RNE via float, symmetric RTN and independent GDP states.
#include <immintrin.h>
#include <omp.h>
#include <algorithm>
#include <cmath>
#include <cstdint>

constexpr int chunk = 4096;
extern "C" void moments(const float* w, float* cube, long n, double* partial) {
    #pragma omp parallel for schedule(static)
    for (long i=0; i<n; i+=chunk) {
        double sum=0;
        #pragma omp simd reduction(+:sum)
        for (int j=0; j<chunk; ++j) {
            float x=w[i+j], y=x*x;
            if (cube) cube[i+j]=x*y;
            sum+=double(y)*y;
        }
        partial[i/chunk]=sum;
    }
}

static inline __m512 bf16(__m512 x) {
    __m512i u=_mm512_castps_si512(x), one=_mm512_set1_epi32(1);
    __m512i lsb=_mm512_and_si512(_mm512_srli_epi32(u,16),one);
    u=_mm512_add_epi32(u,_mm512_add_epi32(lsb,_mm512_set1_epi32(32767)));
    return _mm512_castsi512_ps(_mm512_and_si512(u,_mm512_set1_epi32(-65536)));
}
static inline __m512 scale(float peak, int cap) {
    float s=_cvtsh_ss(_cvtss_sh(peak/cap, _MM_FROUND_TO_NEAREST_INT));
    return _mm512_set1_ps(peak==0 ? 1.f : std::max(0x1p-24f,s));
}
static inline __m512 rtn(__m512 x, __m512 s, int cap) {
    __m512 q=_mm512_roundscale_ps(_mm512_div_ps(x,s),_MM_FROUND_TO_NEAREST_INT);
    return _mm512_mul_ps(s,_mm512_max_ps(_mm512_set1_ps(-cap),
                                        _mm512_min_ps(_mm512_set1_ps(cap),q)));
}
extern "C" void scramble(const float* w, float* out, const int* p, int rows, int cols) {
    #pragma omp parallel for schedule(static)
    for (int i=0;i<rows;i++) {
        #pragma omp simd
        for (int j=0;j<cols;j++) out[i*cols+j]=w[i*cols+p[j]];
    }
}

// Each worker consumes its quantization panel before reuse. Quantization is
// along the physical input dimension, including for outgoing projections.
using gemm = void (*)(int,int,int,int,int,int,float,const float*,int,const float*,int,float,float*,int);
extern "C" void project(const float* w, const float* x, float* y, float* scratch,
                        double* partial, int rows, int cols, int tokens, gemm matmul) {
    const int panel=32, n=panel*cols;
    #pragma omp parallel for schedule(static)
    for(int i=0;i<rows;i+=panel) {
        const float* raw=w+i*cols;
        float* buf=scratch+omp_get_thread_num()*3*n;
        // Fixed slots per row, independent of team scheduling.
        for(int row=0;row<panel;row++){
            __m512 acc[4]={};
            double peak2=0;
            float maxabs=0;
            for(int k=row*cols;k<(row+1)*cols;k+=64) {
                __m512 m=_mm512_setzero_ps(), a[4];
                for(int j=0;j<4;++j) {
                    a[j]=_mm512_loadu_ps(raw+k+16*j);
                    m=_mm512_max_ps(m,_mm512_abs_ps(a[j]));
                }
                float p=_mm512_reduce_max_ps(bf16(m));
                peak2+=double(p)*p;
                maxabs=std::max(maxabs,p);
                __m512 s3=scale(p,3),s4=scale(p,7);
                for(int j=0;j<4;++j) {
                    __m512 src=a[j], b=bf16(src);
                    __m512 v[3]={b,rtn(b,s3,3),rtn(b,s4,7)};
                    for(int r=0;r<3;++r) {
                        _mm512_storeu_ps(buf+r*n+k+16*j,v[r]);
                        __m512 d=_mm512_sub_ps(src,v[r]);
                        acc[r]=_mm512_fmadd_ps(d,d,acc[r]);
                    }
                    acc[3]=_mm512_fmadd_ps(src,src,acc[3]);
                }
            }
            double* f=partial+6*(i+row);
            for(int j=0;j<4;++j) f[j]=_mm512_reduce_add_ps(acc[j]);
            f[4]=peak2;
            f[5]=maxabs;
        }
        if(tokens>0) for(int r=0;r<3;r++) {
            matmul(101,111,112,tokens,panel,cols,1.f,x+r*tokens*cols,cols,buf+r*n,cols,
                   0.f,y+r*tokens*rows+i,rows);
        }
    }
}

// Prefill with fresh, independent GDP states. Normalized Q and K are shared
// by twelve value heads. Never share a state between probes or variants.
extern "C" void recurrence(const double* q, const double* k, const double* v,
                           const double* decay, const double* beta, double* out, int batches) {
    #pragma omp parallel for schedule(static)
    for(int h=0;h<batches*96;h++) {
        alignas(64) double state[64][32]={};
        for(int t=0;t<16;t++){
            int b=(h/96)*16+t, hv=h%96, hk=hv/12;
            double d=decay[b*96+hv];
            for(int i=0;i<64;i++) {
                #pragma omp simd
                for(int j=0;j<32;j++) state[i][j]*=d;
            }
            for(int s=0;s<3;s++) {
                const double* key=k+((b*3+s)*8+hk)*64;
                const double* val=v+((b*3+s)*96+hv)*32;
                double strength=beta[(b*3+s)*96+hv];
                alignas(64) double err[32]={};
                for(int i=0;i<64;i++) {
                    #pragma omp simd
                    for(int j=0;j<32;j++) err[j]+=key[i]*state[i][j];
                }
                for(int j=0;j<32;j++) err[j]=strength*(val[j]-err[j]);
                for(int i=0;i<64;i++){
                    #pragma omp simd
                    for(int j=0;j<32;j++) state[i][j]+=key[i]*err[j];
                }
            }
            double* dst=out+(b*96+hv)*32;
            const double* query=q+(b*8+hk)*64;
            for(int j=0;j<32;j++) dst[j]=0;
            for(int i=0;i<64;i++) {
                #pragma omp simd
                for(int j=0;j<32;j++) dst[j]+=query[i]*state[i][j];
            }
        }
    }
}

// The dense replay stores via FP32 just like the offline conversion.
extern "C" void store64(double* a, long n) {
    #pragma omp parallel for schedule(static)
    for (long i=0; i<n; i+=16) {
        __m256 lo=_mm512_cvtpd_ps(_mm512_loadu_pd(a+i));
        __m256 hi=_mm512_cvtpd_ps(_mm512_loadu_pd(a+i+8));
        __m512 y=bf16(_mm512_insertf32x8(_mm512_castps256_ps512(lo),hi,1));
        _mm512_storeu_pd(a+i,_mm512_cvtps_pd(_mm512_castps512_ps256(y)));
        _mm512_storeu_pd(a+i+8,_mm512_cvtps_pd(_mm512_extractf32x8_ps(y,1)));
    }
}

// Skew extraction is a transpose. Work in independent 32-row tiles.
extern "C" void skew(const float* a, float* s, int d) {
    #pragma omp parallel for schedule(static)
    for (int i=0; i<d; i+=32)
        for(int j=0; j<d;j+=32)
            for(int x=i;x<i+32;x++)
                for(int y=j;y<j+32;y++)
                    s[x*d+y] = a[y*d+x]-a[x*d+y]; // a is column-major
}

// Left multiply by H_(d/k) tensor O_k. No signs, no permutation of the tensor axes.
template<class T,int K> void kh(const T* w,T* y,const T* o,int d,int n){
    constexpr int W=64/sizeof(T);
    T scale=1/std::sqrt(T(d/K));
    #pragma omp parallel for schedule(static)
    for(int j=0;j<n;j+=W){
        alignas(64) T a[3072][W];
        for(int i=0;i<d;i++)
            for(int u=0;u<W;u++) a[i][u]=w[i*n+j+u];
        for(int step=K;step<d;step*=2)
            for(int i=0;i<d;i+=step*2)
                for(int r=i;r<i+step;r++){
                    #pragma omp simd
                    for(int u=0;u<W;u++){
                        T b=a[r][u],c=a[r+step][u];
                        a[r][u]=b+c; a[r+step][u]=b-c;
                    }
                }
        for(int i=0;i<d;i+=K) for(int r=0;r<K;r++){
            T z[W]={};
            for(int t=0;t<K;t++){
                #pragma omp simd
                for(int u=0;u<W;u++) z[u]+=o[r*K+t]*a[i+t][u];
            }
            for(int u=0;u<W;u++) y[(i+r)*n+j+u]=scale*z[u];
        }
    }
}
extern "C" void rough(const void* w, void* y, const void* o,int d,int n,int bytes){
    if(bytes==4){
        auto f=d==2304?kh<float,9>:kh<float,3>;
        f((const float*)w,(float*)y,(const float*)o,d,n);
    }else{
        auto f=d==2304?kh<double,9>:kh<double,3>;
        f((const double*)w,(double*)y,(const double*)o,d,n);
    }
}

#include <vector>
#include <cstring>
using dgemm = void (*)(int,int,int,int,int,int,double,const double*,int,const double*,int,double,double*,int);
using solve = void (*)(int*,int*,double*,int*,int*,double*,int*,int*);
constexpr int B=64, N=B*B;
static double phi(const float* a,float* cube,int n){
    double total=0;
    #pragma omp simd reduction(+:total)
    for(int i=0;i<n;i++){
        float t=a[i]*a[i];
        if(cube) cube[i]=t*a[i];
        total+=double(t)*t;
    }
    return total;
}
// Each worker owns its complete block, including line search and LU. BLAS is serial.
extern "C" void qc(const float* w,float* out,double* factors,double* trace,
                   int d,int n,gemm sg,dgemm dg,solve lu,const float* initial){
    #pragma omp parallel
    {
        std::vector<float> tmp(B*n*2);
        alignas(64) float g[N],u[N];
        alignas(64) double plus[N],minus[N],accum[N];
        #pragma omp for schedule(static)
        for(int start=0;start<d;start+=B){
            float *cur=tmp.data(),*aux=cur+B*n;
            double *r=factors+start*B;
            std::memcpy(cur,w+start*n,B*n*sizeof(float));
            for(int i=0;i<N;i++) r[i]=(i%(B+1)==0);
            for(int step=0;step<5;step++){
                double before=phi(cur,aux,B*n);
                sg(101,111,112,B,B,n,1,aux,n,cur,n,0,g,B);
                for(int i=0;i<B;i++){
                    g[i*B+i]=0;
                    for(int j=0;j<i;j++){
                        float s=g[i*B+j]-g[j*B+i];
                        g[i*B+j]=s;g[j*B+i]=-s;
                    }
                }
                double v[B],length=0;
                for(int i=0;i<B;i++) v[i]=initial[start+i];
                for(int k=0;k<7;k++){
                    double a[B],ss=0;
                    for(int i=0;i<B;i++){
                        double t=0;
                        #pragma omp simd reduction(+:t)
                        for(int j=0;j<B;j++) t+=g[i*B+j]*v[j];
                        a[i]=t;ss+=t*t;
                    }
                    length=std::max(1e-32,std::sqrt(ss));
                    for(int i=0;i<B;i++) v[i]=a[i]/length;
                }
                double* log=trace+3*(start/B*5+step);
                log[0]=before;log[2]=-1;
                double eta=.18/length;
                for(int back=0;back<14;back++,eta*=.5){
                    // dgesv is column-major. Solve the transposed pair: the two
                    // polynomials in the same skew commute, so the stored result is U.
                    for(int i=0;i<N;i++){
                        double eye=(i%(B+1)==0);
                        plus[i]=eye+eta*g[i];minus[i]=eye-eta*g[i];
                    }
                    int m=B,ipiv[B],info=0;
                    lu(&m,&m,plus,&m,ipiv,minus,&m,&info);
                    if(info) break;
                    for(int i=0;i<N;i++) u[i]=minus[i];
                    sg(101,111,111,B,n,B,1,u,B,cur,n,0,aux,n);
                    double after=phi(aux,nullptr,B*n);
                    if(after<before){
                        log[1]=after; log[2]=back;
                        dg(101,111,111,B,B,B,1,minus,B,r,B,0,accum,B);
                        std::memcpy(r,accum,sizeof(accum));
                        std::swap(cur,aux);
                        break;
                    }
                }
            }
            std::memcpy(out+start*n,cur,B*n*sizeof(float));
        }
    }
}
extern "C" void apply_blocks(const void* b,const void* w,void* y,int d,int n,int size,gemm sg,dgemm dg){
    #pragma omp parallel for schedule(static)
    for(int i=0;i<d;i+=B){
        if(size==4) sg(101,111,111,B,n,B,1,(const float*)b+i*B,B,(const float*)w+i*n,n,0,(float*)y+i*n,n);
        else dg(101,111,111,B,n,B,1,(const double*)b+i*B,B,(const double*)w+i*n,n,0,(double*)y+i*n,n);
    }
}
// Real NVFP4 expert arrays. Adjacent nibbles are consecutive input channels.
extern "C" void unpack(const unsigned char* w,const unsigned char* s,float* out,int n,double amax){
    const float code[16]={0,.5,1,1.5,2,3,4,6,0,-.5,-1,-1.5,-2,-3,-4,-6};
    float scale[256]={};
    for(int i=0;i<=126;i++)
        scale[i]=std::ldexp(double(i>=8)+(i%8)/8.,std::max(1,i/8)-7)*amax/2688.;
    #pragma omp parallel for schedule(static)
    for(int i=0;i<n;i+=16){
        float z=scale[s[i/16]];
        for(int j=i;j<i+16;j+=2){
            out[j]=z*code[w[j/2]&15];out[j+1]=z*code[w[j/2]>>4];
        }
    }
}

// Single-core FP32 decode microbenchmark, matrices in contiguous row-major order.
// Stream rows of B and accumulate B^T x into four SIMD vectors.
constexpr int D=3072;
static inline void block_vec(const float* b,const float* x,float* y){
    for(int i=0;i<D;i+=64){
        __m512 a={},c={},e={},g={};
        for(int j=0;j<64;j++){
            const float* row=b+(i+j)*64;
            __m512 xi=_mm512_set1_ps(x[i+j]);
            a=_mm512_fmadd_ps(xi,_mm512_loadu_ps(row),a);
            c=_mm512_fmadd_ps(xi,_mm512_loadu_ps(row+16),c);
            e=_mm512_fmadd_ps(xi,_mm512_loadu_ps(row+32),e);
            g=_mm512_fmadd_ps(xi,_mm512_loadu_ps(row+48),g);
        }
        _mm512_storeu_ps(y+i,a); _mm512_storeu_ps(y+i+16,c);
        _mm512_storeu_ps(y+i+32,e); _mm512_storeu_ps(y+i+48,g);
    }
}
extern "C" __attribute__((noinline)) void inverse(const float* x,float* y,const float* o,
                         const float* b1,const float* b2,const int* inv){
    alignas(64) float a[D],t[D];
    if(b2){
        block_vec(b2,x,a);
        for(int i=0;i<D;i++) t[i]=a[inv[i]];
        x=t;
    }
    block_vec(b1,x,a);
    for(int step=3;step<D;step*=2)
        for(int i=0;i<D;i+=2*step){
            #pragma omp simd
            for(int j=i;j<i+step;j++){
                float l=a[j],r=a[j+step];a[j]=l+r;a[j+step]=l-r;
            }
        }
    #pragma omp simd
    for(int i=0;i<D;i+=3)
        for(int j=0;j<3;j++)
            y[i+j]=(o[j*3]*a[i]+o[j*3+1]*a[i+1]+o[j*3+2]*a[i+2])/32;
}
static __attribute__((noinline)) void mv(const float* w,const float* x,float* y,int n){
    for(int i=0;i<D;i++){
        __m512 a={},b={},c={},d={};
        for(int j=0;j<n;j+=64){
            const float* p=w+i*n+j;
            a=_mm512_fmadd_ps(_mm512_loadu_ps(p),_mm512_loadu_ps(x+j),a);
            b=_mm512_fmadd_ps(_mm512_loadu_ps(p+16),_mm512_loadu_ps(x+j+16),b);
            c=_mm512_fmadd_ps(_mm512_loadu_ps(p+32),_mm512_loadu_ps(x+j+32),c);
            d=_mm512_fmadd_ps(_mm512_loadu_ps(p+48),_mm512_loadu_ps(x+j+48),d);
        }
        y[i]=_mm512_reduce_add_ps(a+b+c+d);
    }
}
extern "C" double bench(const float* x,float* y,const float* o,const float* b1,
              const float* b2,const int* inv,const float* w,int n,int reps){
    double t=omp_get_wtime();
    for(int j=0;j<reps;j++){
        if(w) mv(w,x,y,n);
        else inverse(x,y,o,b1,b2,inv);
        asm volatile("":::"memory");
    }
    return (omp_get_wtime()-t)/reps;
}

// One contiguous input row at a time, including the online input ablation.
extern "C" void right_kh(const float* w,float* y,const float* o,int rows){
    #pragma omp parallel for schedule(static)
    for(int i=0;i<rows;i++){
        float *a=y+i*D;
        const float* x=w+i*D;
        for(int j=0;j<D;j+=3)
            for(int k=0;k<3;k++)
                a[j+k]=(o[3*k]*x[j]+o[3*k+1]*x[j+1]+o[3*k+2]*x[j+2])/32;
        for(int step=3;step<D;step*=2)
            for(int j=0;j<D;j+=2*step){
                #pragma omp simd
                for(int k=j;k<j+step;k++){
                    float l=a[k],r=a[k+step];a[k]=l+r;a[k+step]=l-r;
                }
            }
    }
}

// Fuse the four causal taps and SiLU, resetting at each 16-token boundary.
extern "C" void taps(const double* x,double* y,const double* t,int rows,int n){
    #pragma omp parallel for schedule(static)
    for(int i=0;i<rows;i++){
        int lag=std::min(i%16,3);
        for(int j=0;j<n;j++){
            double z=t[j*4+3]*x[i*n+j];
            for(int k=1;k<=lag;k++) z+=x[(i-k)*n+j]*t[j*4+3-k];
            y[i*n+j]=z/(1+std::exp(-z));
        }
    }
}
