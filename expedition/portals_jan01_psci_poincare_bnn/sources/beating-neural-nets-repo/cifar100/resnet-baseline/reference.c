/* Replay the published ResNets without Intel AMX. This checker leaves
 * the measured AMX payload unchanged. Build with cc -O3 reference.c -o reference.
 * Feed planar CIFAR-100 RGB images on stdin, one class byte per image out. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef long L;
typedef uint8_t Byte;
typedef uint16_t B;
static int pad(int n,int k) { return (n+k-1)&-k; }
static void quit(int status) { exit(status); }

static void *arena(L bytes) {
    void *p=calloc(1,bytes);
    if (!p) quit(111);
    return p;
}

#define R100_REFERENCE
#include "infer.c"

/* TDPBF16PS starts two FP32 sums for each 32-channel tile. A single
 * running sum can round differently, even with the same BF16 operands.
 * The packed weights for one input pair interleave 32 output channels. */
static void product(float *out,const B *x,const B *weights) {
    float even[32]={0}, odd[32]={0};
    for (int i=0;i<32;i+=2) {
        if (!(x[i] | x[i+1])) continue;  // Channel padding and ReLU zeros.
        float a=to_float(x[i]), b=to_float(x[i+1]);
        const B *w=weights+32*i;
        for (int j=0;j<32;j++) {
            even[j]+=a*to_float(w[2*j]);
            odd[j]+=b*to_float(w[2*j+1]);
        }
    }
    for (int j=0;j<32;j++) out[j]+=even[j]+odd[j];
}

static void convolve(const Layer *l,const B *x,B *dst,int side,const B *residual,int relu) {
    int next=side/l->stride, k=l->k, dim=k*k*l->in;
    for (int y=0;y<next;y++) for (int u=0;u<next;u++) {
        int base=(y*next+u)*l->out;
        float *row=output+base;
        for (int c=0;c<l->out;c++) row[c]=0;
        for (int dy=0;dy<k;dy++) for (int dx=0;dx<k;dx++) {
            unsigned yy=y*l->stride+dy-k/2, xx=u*l->stride+dx-k/2;
            if (yy>=(unsigned)side || xx>=(unsigned)side) continue;
            const B *p=x+(yy*side+xx)*l->in;
            const B *w=l->weights+32*(dy*k+dx)*l->in;
            for (int c=0;c<l->out;c+=32)
                for (int t=0;t<l->in;t+=32)
                    product(row+c,p+t,w+c*dim+t*32);
        }
        if (dst) for (int c=0;c<l->out;c++) {
            float v=row[c]+l->bias[c];
            if (residual) v+=to_float(residual[base+c]);
            dst[base+c]=round_bf16(relu && v<0?0:v);
        }
    }
}

int main(int argc,char **argv) {
    if (argc!=2) {
        fprintf(stderr,"Usage: %s WEIGHTS <query.x >pred\n",argv[0]);
        return 2;
    }
    FILE *f=fopen(argv[1],"rb");
    if (!f || fseek(f,0,SEEK_END)) { perror(argv[1]); return 1; }
    L size=ftell(f);
    if (size<48 || size>(1L<<30)) return 65;
    rewind(f);
    Byte *m=arena(size);
    if (fread(m,1,size,f)!=(size_t)size) return 74;
    fclose(f);
    load_model(m,size);
    free(m);

    Byte image[3072], result;
    photos=image;
    pred=&result;
    size_t n=fread(image,1,sizeof image,stdin);
    if (!n) return 65;
    do {
        if (n!=sizeof image) return 65;
        classify(0);
        if (putchar(result)==EOF) return 74;
    } while ((n=fread(image,1,sizeof image,stdin)));
    return ferror(stdin) || fflush(stdout) ? 74 : 0;
}
