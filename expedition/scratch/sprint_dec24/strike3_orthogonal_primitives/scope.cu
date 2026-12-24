typedef unsigned short U;
#define ID 18056
__device__ __forceinline__ U compose(int f,int g){
    int out=0;
    #pragma unroll
    for(int i=0;i<5;i++) out|=((f>>(3*((g>>(3*i))&7)))&7)<<(3*i);
    return out;
}
// One warp over 32 streams. Stack and event arrays are time-major.
extern "C" __global__ void serial(const short *x,const U *tab,U *stack,U *out,int L,int pairing){
    int b=threadIdx.x, h=0;
    U g=ID;
    for(int j=b;j<L*32;j+=32){
        int a=x[j];
        if(a>=0){
            stack[32*(h++)+b]=pairing?tab[8+a]:g;
            g=pairing?tab[a]:compose(tab[a],g);
        }else g=stack[32*(--h)+b];
        out[j]=g;
    }
}
// Hillis-Steele inside each warp, then over warp totals.
__device__ __forceinline__ U scanwarp(U m){
    for(int s=1;s<32;s*=2){
        int p=__shfl_up_sync(0xffffffff,(int)m,s);
        if((threadIdx.x&31)>=s) m=compose(m,p);
    }
    return m;
}
extern "C" __global__ void localprefix(const U *x,U *out,U *tot,int L){
    __shared__ U a[8];
    int i=threadIdx.x, w=i/32, b=blockIdx.x, j=b*256+i;
    U v=scanwarp(x[j]);
    if(i%32==31) a[w]=v;
    __syncthreads();
    if(w==0){
        U p=scanwarp(i<8?a[i]:ID);
        if(i<8) a[i]=p;
    }
    __syncthreads();
    if(w) v=compose(v,a[w-1]);
    out[j]=v;
    if(i==255) tot[b]=v;
}
extern "C" __global__ void carry(U *out,const U *tot,int L){
    int b=blockIdx.x,j=256*b+threadIdx.x;
    if(b%(L/256)) out[j]=compose(out[j],tot[b-1]);
}
