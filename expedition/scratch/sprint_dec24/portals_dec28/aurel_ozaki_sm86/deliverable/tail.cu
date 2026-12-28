#include <cuda_fp16.h>
#include <cuda_runtime.h>

// Output channels are distinct. Apply one residual before rounding the output.
__global__ void add_rows(const half* x, const half* errors, const int* ids,
                         float* y, int n, int k) {
    int t=threadIdx.x, r=blockIdx.x, m=blockIdx.y;
    float s=0;
    for (int i=t;i<k;i+=128)
        s=fmaf(__half2float(x[m*k+i]),__half2float(errors[r*k+i]),s);
    for (int d=16;d;d>>=1) s+=__shfl_down_sync(0xffffffff,s,d);
    __shared__ float sums[4];
    if (t%32==0) sums[t/32]=s;
    __syncthreads();
    if (t==0) y[m*n+ids[r]]+=(sums[0]+sums[1])+(sums[2]+sums[3]);
}
extern "C" int correct(const half* x,const half* errors,const int* ids,float* y,
                       int m,int n,int k,int count,cudaStream_t stream) {
    add_rows<<<dim3(count,m),128,0,stream>>>(x,errors,ids,y,n,k);
    return cudaGetLastError();
}
