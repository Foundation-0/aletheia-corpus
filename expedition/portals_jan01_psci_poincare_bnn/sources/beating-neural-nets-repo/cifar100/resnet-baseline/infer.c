/* CPU inference for all networks in the comparison. Weights are quantized
 * per output channel and stored losslessly with rANS. Convolutions use AMX
 * bfloat16 products with float32 accumulation. No libraries are linked. */

enum { MAX_FEATURES = 32*32*128, MAX_BLOCKS = 64, SLOTS = 4096 };
static const Byte *cursor, *end;
static const _Float16 *affine, *affine_end;
static unsigned state;
typedef struct { B freq, slot; int weight; } Entry;
static Entry table[SLOTS];

static unsigned load32(const Byte *p) {
    unsigned v;
    __builtin_memcpy(&v,p,4);
    return v;
}

static void decoder(const Byte *p) {
    unsigned n=1+*p++, j=0;
    if (end-p < 2*n+4) quit(65);
    for (int i=0;i<n;i++) {
        unsigned f=p[0]+256*p[1];
        p+=2;
        if (j+f>SLOTS) quit(65);
        for (int k=0;k<f;k++) table[j++]=(Entry){f,k,(i>>1)^-(i&1)};
    }
    if (j!=SLOTS) quit(65);
    state=load32(p);
    cursor=p+4;
}

static int decode(void) {
    Entry e=table[state%SLOTS];
    state=(state/SLOTS)*e.freq+e.slot;
    while (state<(1u<<23)) {
        if (cursor==end) quit(65);
        state=256*state+*cursor++;
    }
    return e.weight;
}

static inline B round_bf16(float x) {
    unsigned i;
    __builtin_memcpy(&i,&x,4);
    return (i+32767+((i>>16)&1))>>16;
}
static inline float to_float(B x) {
    unsigned i=(unsigned)x<<16;
    float v;
    __builtin_memcpy(&v,&i,4);
    return v;
}

typedef struct { int in,out,k,stride; B *weights; float *bias; } Layer;
typedef struct { Layer first,second,skip; } ResidualBlock;
static Layer stem,head;
static ResidualBlock blocks[MAX_BLOCKS];
static int nblocks;

static void load_layer(Layer *l,int ci,int co,int k,int stride) {
    int in=pad(ci,32), out=pad(co,32), dim=k*k*in;
    *l=(Layer){in,out,k,stride,arena((L)out*dim*2),arena(out*4)};
    if (affine_end-affine<2*co) quit(65);
    for (int c=0;c<co;c++) {
        l->bias[c]=*affine++;
        float scale=*affine++;
        for (int t=0;t<k*k;t++) {
            for (int i=0;i<ci;i++) {
                // AMX groups inputs in pairs and output channels in tiles of 32.
                int x=t*in+i;
                int at=(c/32*dim+(x & ~1))*32+2*(c%32)+x%2;
                l->weights[at]=round_bf16(scale*decode());
            }
        }
    }
}

static B normalized[3][256];
#ifdef R100_REFERENCE
static void load_model(const Byte *m,L size) {
#else
static void load_model(void) {
    L size=ask(8,3,0,2);
    if (size<48 || size>(1L<<30)) quit(65);
    const Byte *m=map(size,1,2,3);
#endif
    unsigned width=m[4], stages=m[5], offset=load32(m+12);
    if (load32(m)!=0x30303152 || !width || width>128 || !stages || stages>4 ||
        offset<40 || offset%2 || offset>=size) quit(65);
    for (int c=0;c<3;c++) {
        float mean,std;
        __builtin_memcpy(&mean,m+16+c*4,4);
        __builtin_memcpy(&std,m+28+c*4,4);
        for (int v=0;v<256;v++) normalized[c][v]=round_bf16((v/255.f-mean)/std);
    }
    affine=(const _Float16 *)(m+40);
    affine_end=(const _Float16 *)(m+offset);
    end=m+size;
    decoder(m+offset);

    load_layer(&stem,3,width,3,1);
    int channels=width;
    for (int stage=0;stage<stages;stage++) {
        int out=width<<stage, count=m[6+stage];
        if (!count || nblocks+count>MAX_BLOCKS) quit(65);
        for (int j=0;j<count;j++) {
            ResidualBlock *b=&blocks[nblocks++];
            int stride=channels==out?1:2;
            load_layer(&b->first,channels,out,3,stride);
            load_layer(&b->second,out,out,3,1);
            if (stride==2) load_layer(&b->skip,channels,out,1,2);
            channels=out;
        }
    }
    load_layer(&head,channels,100,1,1);
    if (affine!=affine_end || state!=(1u<<23) || cursor!=end) quit(65);
}

// Fork gives each worker private scratch arrays. Weights are shared.
static B features[MAX_FEATURES], hidden[MAX_FEATURES], skip[MAX_FEATURES];
#ifdef R100_REFERENCE
static float output[MAX_FEATURES];
static B input[32*32*32];
static void convolve(const Layer *,const B *,B *,int,const B *,int);
#else
static B patches[9*MAX_FEATURES], zero[1024];
static float output[MAX_FEATURES] __attribute__((aligned(64)));
static B input[32*32*32];
typedef B TileRow __attribute__((vector_size(64), aligned(1), may_alias));

static void convolve(const Layer *l,const B *x,B *dst,int side,const B *residual,int relu) {
    int next=side/l->stride, pixels=next*next, m=pad(pixels,32);
    int k=l->k, dim=k*k*l->in;
    for (int j=0;j<m;j++) {
        int row=(j & ~31)*dim+32*(j%32);
        for (int dy=0;dy<k;dy++) {
            unsigned y=j/next*l->stride+dy-k/2;
            for (int dx=0;dx<k;dx++) {
                unsigned u=j%next*l->stride+dx-k/2;
                const B *p=(y<side && u<side)?x+(y*side+u)*l->in:zero;
                for (int c=0;c<l->in;c+=32,row+=1024)
                    *(TileRow*)(patches+row)=*(const TileRow*)(p+c);
            }
        }
    }
    compare(output,patches,l->weights,m,l->out,dim);
    if (!dst) return;

    for (int j=0;j<pixels*l->out;j+=16) {
        F v=*(F *)(output+j)+*(F *)(l->bias+j%l->out);
        if (residual) {
            typedef B Half __attribute__((vector_size(32), aligned(1), may_alias));
            typedef unsigned U vec;
            U w=__builtin_convertvector(*(const Half *)(residual+j),U);
            v+=(F)(w<<16);
        }
        if (relu) v=max(v,(F){});
        __asm__("vcvtneps2bf16 %1, %%ymm30; vmovdqu16 %%ymm30, %0"
                :"=m"(*(B (*)[16])(dst+j)):"v"(v):"ymm30");
    }
}

#endif

static Byte *photos,*pred;
static void classify(int i) {
    for (int p=0;p<1024;p++)
        for (int c=0;c<3;c++)
            input[32*p+c]=normalized[c][photos[i*3072+c*1024+p]];
    convolve(&stem,input,features,32,0,1);
    int side=32;
    for (int j=0;j<nblocks;j++) {
        const ResidualBlock *b=&blocks[j];
        const B *residual=features;
        if (b->skip.weights) {
            convolve(&b->skip,features,skip,side,0,0);
            residual=skip;
        }
        convolve(&b->first,features,hidden,side,0,1);
        side/=b->first.stride;
        convolve(&b->second,hidden,features,side,residual,1);
    }
    for (int c=0;c<head.in;c++) {
        float sum=0;
        for (int p=0;p<side*side;p++) sum+=to_float(features[p*head.in+c]);
        hidden[c]=round_bf16(sum/(side*side));
    }
    convolve(&head,hidden,0,1,0,0);
    int best=0;
    for (int c=1;c<100;c++)
        if (output[c]+head.bias[c]>output[best]+head.bias[best]) best=c;
    pred[i]=best;
}

#ifndef R100_REFERENCE
int run(void) {
    start();
    load_model();
    int count;
    photos=supply(0,3072,&count);
    pred=arena(count);
    each(count,classify);
    ship(pred,count,1);
    return 0;
}
#endif
