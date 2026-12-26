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
// Variants in order: BF16, direct W3/W4, BF16->W3/W4. Error vs unrounded W.
static inline void tile(const float* w, float* dst, long n, double* partial) {
    for (long i=0; i<n; i+=chunk) {
        __m512 acc[5]={};
        for (long k=i; k<i+chunk; k+=64) {
            __m512 m=_mm512_setzero_ps(), a[4];
            for (int j=0;j<4;++j) {
                a[j]=_mm512_loadu_ps(w+k+16*j);
                m=_mm512_max_ps(m,_mm512_abs_ps(a[j]));
            }
            float p=_mm512_reduce_max_ps(m), b=_mm512_reduce_max_ps(bf16(m));
            __m512 s3=scale(p,3),s4=scale(p,7),t3=scale(b,3),t4=scale(b,7);
            for (int j=0;j<4;++j) {
                __m512 x=a[j], y=bf16(x);
                __m512 v[5]={y,rtn(x,s3,3),rtn(x,s4,7),rtn(y,t3,3),rtn(y,t4,7)};
                for(int r=0;r<5;++r) {
                    _mm512_storeu_ps(dst+r*n+k+16*j,v[r]);
                    __m512 d=_mm512_sub_ps(x,v[r]);
                    acc[r]=_mm512_fmadd_ps(d,d,acc[r]);
                }
            }
        }
        for(int r=0;r<5;++r) partial[5*(i/chunk)+r]=_mm512_reduce_add_ps(acc[r]);
    }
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

// Transpose O into the appropriate shared KV blocks and back.
extern "C" void tile_o(float* o, float* packed, int d, int heads, int h, int rep, int inverse) {
    #pragma omp parallel for collapse(2) schedule(static)
    for (int r=0;r<d;r+=32) {
        for (int col=0;col<heads*h;col+=32) {
            int head=col/h, shared=head/rep;
            long offset= ((shared*h+col%h)*(rep+1)+1+head%rep)*d+r;
            for (int i=0;i<32;i++) {
                for (int j=0;j<32;j++) {
                    long a=(r+i)*heads*h+col+j, b=offset+j*(rep+1)*d+i;
                    if (inverse) o[a]=packed[b];
                    else packed[b]=o[a];
                }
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

extern "C" void variants(const float* w, float* dst, long n, double* partial) {
    tile(w,dst,n,partial);
}

// Each worker quantizes a row panel and consumes all five versions while hot.
using gemm = void (*)(int,int,int,int,int,int,float,const float*,int,const float*,int,float,float*,int);
extern "C" void project(const float* w, const float* x, float* y, float* scratch,
                        double* partial, int rows, int cols, int tokens, int shared, gemm matmul) {
    const int panel=64;
    const int n=panel*cols;
    #pragma omp parallel for schedule(static)
    for(int i=0;i<rows;i+=panel) {
        const float* raw=w+i*cols;
        float* buf=scratch+omp_get_thread_num()*5*n;
        tile(raw,buf,n,partial+5*(i*cols/chunk));
        for(int arm=0;arm<6;arm++) {
            const float* input=shared ? x : x+arm*tokens*cols;
            const float* data=arm==0 ? raw : buf+(arm-1)*n;
            matmul(101,111,112,tokens,panel,cols,1.f,input,cols,data,cols,
                   0.f,y+arm*tokens*rows+i,rows);
        }
    }
}
