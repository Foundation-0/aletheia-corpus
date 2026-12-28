// Independent implementation of the scaled residual method credited in README.md.
#include <cuda_fp16.h>
#include <cuda_runtime.h>
#include <cublas_v2.h>
#include <cstdint>

using Word = unsigned;
__global__ void split(const float2* x, Word* h, Word* l, int count) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= count) return;
    float2 pair = x[i];
    half2 top = __float22half2_rn(pair);
    float2 rounded = __half22float2(top);
    half2 tail = __floats2half2_rn(2048*(pair.x-rounded.x),2048*(pair.y-rounded.y));
    h[i] = __half_as_ushort(top.x) | (Word(__half_as_ushort(top.y)) << 16);
    l[i] = __half_as_ushort(tail.x) | (Word(__half_as_ushort(tail.y)) << 16);
}
struct Left { Word p,q,r,s; };
struct Right { Word p,q; };
struct Sum { float a,b,c,d; };
__device__ __forceinline__ void dot(Sum& z, Left x, Right y) {
    asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 "
                 "{%0,%1,%2,%3},{%4,%5,%6,%7},{%8,%9},{%0,%1,%2,%3};"
                 : "+f"(z.a),"+f"(z.b),"+f"(z.c),"+f"(z.d)
                 : "r"(x.p),"r"(x.q),"r"(x.r),"r"(x.s),"r"(y.p),"r"(y.q));
}
__device__ inline Left tile(const Word* x, int offset) {
    return {x[0], x[offset], x[4], x[offset+4]};
}
// M is padded to 16. N is a multiple of 32, K a multiple of 64.
template<bool both, bool chunk>
__global__ void projection(const Word* x, const Word* dx, const Word* w,
                           const Word* dw, float* y, int n, int k) {
    int t = threadIdx.x;
    int row = 16*blockIdx.y + (t%32)/4;
    int col = 32*blockIdx.x + 8*(t/32);
    int a = row*(k/2)+t%4;
    int b = (col+(t%32)/4)*(k/2)+t%4;
    Sum total{}, high{}, low{};
    for (int j=0; j<k/2; j+=32) {
        if (chunk) high = {};
        #pragma unroll
        for (int q=0; q<32; q+=8) {
            int i=a+j+q, r=b+j+q;
            Left u=tile(x+i,4*k);
            Right v{w[r],w[r+4]};
            dot(high,u,v);
            dot(low,tile(dx+i,4*k),v);
            if (both) dot(low,u,{dw[r],dw[r+4]});
        }
        if (chunk) {
            total.a+=high.a; total.b+=high.b;
            total.c+=high.c; total.d+=high.d;
        }
    }
    if (!chunk) total=high;
    int o=row*n+col+2*(t%4);
    y[o] = fmaf(low.a,0x1p-11f,total.a);
    y[o+1] = fmaf(low.b,0x1p-11f,total.b);
    y[o+8*n] = fmaf(low.c,0x1p-11f,total.c);
    y[o+8*n+1] = fmaf(low.d,0x1p-11f,total.d);
}
extern "C" int resources(int mode,int* values) {
    auto fn = mode==4 ? projection<false,true> :
              mode==5 ? projection<true,true> : projection<true,false>;
    cudaFuncAttributes f{};
    if (cudaFuncGetAttributes(&f,fn)!=cudaSuccess) return 1;
    values[0]=f.numRegs; values[1]=f.sharedSizeBytes; values[2]=f.localSizeBytes;
    return cudaOccupancyMaxActiveBlocksPerMultiprocessor(values+3,fn,128,0);
}
extern "C" int run(int mode,int m,int n,int k,int reps,cublasHandle_t h,
                   float* x,float* w,Word* a,Word* da,Word* b,Word* db,float* y) {
    if (m<=0 || (m!=1 && m!=8 && m%16) || n<=0 || n%32 || k<=0 || k%64) return -1;
    float one=1,zero=0;
    half ho=1.f,hz=0.f;
    dim3 grid(n/32,(m+15)/16);
    for (int i=0;i<reps;++i) {
        cublasStatus_t status=CUBLAS_STATUS_SUCCESS;
        if (mode==0)
            status=cublasSgemm(h,CUBLAS_OP_T,CUBLAS_OP_N,n,m,k,&one,w,k,x,k,&zero,y,n);
        else if (mode==1 || mode==2) {
            bool tf=mode==1;
            auto type=tf?CUDA_R_32F:CUDA_R_16F;
            status=cublasGemmEx(h,CUBLAS_OP_T,CUBLAS_OP_N,n,m,k,&one,
               tf?(void*)w:(void*)b,type,k,tf?(void*)x:(void*)a,type,k,&zero,y,CUDA_R_32F,n,
               tf?CUBLAS_COMPUTE_32F_FAST_TF32:CUBLAS_COMPUTE_32F,CUBLAS_GEMM_DEFAULT);
        } else if (mode==3)
            status=cublasHgemm(h,CUBLAS_OP_T,CUBLAS_OP_N,n,m,k,&ho,(half*)b,k,(half*)a,k,&hz,(half*)y,n);
        else {
            int count=grid.y*16*k/2;
            split<<<(count+255)/256,256>>>((float2*)x,a,da,count);
            if (mode==7) {
                count=n*k/2;
                split<<<(count+255)/256,256>>>((float2*)w,b,db,count);
            } else if (mode==4) projection<false,true><<<grid,128>>>(a,da,b,db,y,n,k);
            else if (mode==5) projection<true,true><<<grid,128>>>(a,da,b,db,y,n,k);
            else if (mode==6) projection<true,false><<<grid,128>>>(a,da,b,db,y,n,k);
            else return -2;
        }
        if (status!=CUBLAS_STATUS_SUCCESS) return 100+status;
    }
    return cudaGetLastError();
}
