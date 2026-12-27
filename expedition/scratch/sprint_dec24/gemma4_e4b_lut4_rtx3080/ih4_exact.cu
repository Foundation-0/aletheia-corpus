// Bulk replay of the v2 Triton dot product, after the v2 unpack and rotate
// kernels have produced two dense FP32 operands. No tensor core rounding.
#include <cuda_runtime.h>
#include <cuda_bf16.h>
template<int A,int B,int K>
__global__ void ordered(const float* __restrict__ x,const float* __restrict__ w,
                        __nv_bfloat16* __restrict__ y,int n) {
    constexpr int T=A*B;
    __shared__ float partial[4][T];
    const int t=threadIdx.x;
    const int warp=t>>5;
    const int lane=t&31;
    int i=(blockIdx.y*16+(blockIdx.x&15))*A;
    int j=(blockIdx.x>>4)*B;
    float acc[A][B][2]={};
    // Every original thread owned two adjacent four-product accumulators.
    // A final half-block for K=2560 (and quarter for K=256) supplies zeros.
    for (int offset=t*8;offset<K;offset+=1024) {
        #pragma unroll
        for(int h=0;h<2;h++){
            float4 u[A],v[B];
            #pragma unroll
            for(int a=0;a<A;a++) u[a]=*reinterpret_cast<const float4*>(x+(i+a)*K+offset+4*h);
            #pragma unroll
            for(int b=0;b<B;b++) v[b]=*reinterpret_cast<const float4*>(w+(j+b)*K+offset+4*h);
            #pragma unroll
            for(int a=0;a<A;a++){
                #pragma unroll
                for(int b=0;b<B;b++){
                    float r=acc[a][b][h];
                    r=__fmaf_rn(u[a].x,v[b].x,r);
                    r=__fmaf_rn(u[a].y,v[b].y,r);
                    r=__fmaf_rn(u[a].z,v[b].z,r);
                    acc[a][b][h]=__fmaf_rn(u[a].w,v[b].w,r);
                }
            }
        }
    }
    // Same 16,8,4,2,1 butterfly, but rotate the elected lane across
    // outputs to avoid one thread doing every shared memory write.
    #pragma unroll
    for(int a=0;a<A;a++){
        #pragma unroll
        for(int b=0;b<B;b++){
            float r=__fadd_rn(acc[a][b][0],acc[a][b][1]);
            #pragma unroll
            for(int h=16;h>0;h>>=1) r=__fadd_rn(r,__shfl_xor_sync(0xffffffff,r,h));
            if(lane==((a*B+b)&31)) partial[warp][a*B+b]=r;
        }
    }
    __syncthreads();
    if(t<T){
        float u=__fadd_rn(partial[0][t],partial[2][t]);
        float v=__fadd_rn(partial[1][t],partial[3][t]);
        y[(i+t/B)*n+j+t%B]=__float2bfloat16_rn(__fadd_rn(u,v));
    }
}
template<int A,int B>
int invoke(float* x,float* w,__nv_bfloat16* y,int m,int n,int k,cudaStream_t stream) {
    dim3 grid(n/B*16,m/(16*A));
    if(m%(16*A)||n%B) return -2;
    switch(k) {
        #define INIT(K) case K: ordered<A,B,K><<<grid,128,0,stream>>>(x,w,y,n); break;
        INIT(256)
        INIT(2048)
        INIT(2560)
        INIT(4096)
        INIT(10240)
        default: return -1;
    }
    return cudaGetLastError();
}
extern "C" int gemm(float* x,float* w,__nv_bfloat16* y,int m,int n,int k,cudaStream_t stream,int width) {
    if(width==4) return invoke<4,4>(x,w,y,m,n,k,stream);
    if(width==8) return invoke<4,8>(x,w,y,m,n,k,stream);
    return invoke<8,8>(x,w,y,m,n,k,stream);
}
