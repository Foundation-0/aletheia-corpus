// CPU-only helpers for the full matrices. Every chunk owns its reduction slot.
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
// Independent transforms of columns or rows. Tile to keep the butterflies in cache.
extern "C" void signed_kh(const float* in, float* out, const float* signs, int d, int n, int left) {
    const float scale = 1.f/std::sqrt(float(d/3));
    #pragma omp parallel for schedule(static)
    for (int start=0;start<n;start+=16) {
        alignas(64) float tile[3072][16];
        for (int i=0;i<d;i++) {
            #pragma omp simd
            for (int j=0;j<16;j++) {
                int idx=left ? i*n+start+j : (start+j)*d+i;
                tile[i][j] = signs[i]*in[idx];
            }
        }
        for (int step=3;step<d;step*=2) {
            for (int i=0;i<d;i+=2*step) {
                for (int k=i;k<i+step;k++) {
                    #pragma omp simd
                    for (int j=0;j<16;j++) {
                        float a=tile[k][j], b=tile[k+step][j];
                        tile[k][j]=a+b;
                        tile[k+step][j]=a-b;
                    }
                }
            }
        }
        for (int i=0;i<d;i+=3) {
            #pragma omp simd
            for (int j=0;j<16;j++) {
                float a=tile[i][j],b=tile[i+1][j],c=tile[i+2][j];
                float mean=(a+b+c)*(2.f/3.f);
                int idx=left ? i*n+start+j : (start+j)*d+i;
                int stride=left ? n : 1;
                out[idx]=scale*(mean-a);
                out[idx+stride]=scale*(mean-b);
                out[idx+2*stride]=scale*(mean-c);
            }
        }
    }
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
