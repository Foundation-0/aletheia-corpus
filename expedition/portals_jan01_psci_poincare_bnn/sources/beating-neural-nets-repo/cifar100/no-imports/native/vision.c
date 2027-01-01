/* Convert planar RGB pixels into local texture statistics. */


/* How to look at one small patch. Arrays are private to a worker. */
typedef float Pixel __attribute__((vector_size(16)));
typedef struct {
    Pixel wx,wy;
    int at;
} Point;
#ifndef FIELD
#define FIELD 128
#endif
#ifndef OBSERVE
#define OBSERVE 4
#endif
enum { WINDOW=4, QUESTIONS=16, WORD=QUESTIONS*WINDOW*WINDOW };
static Pixel ground[64*64],exposure[(FIELD+8)*FIELD];
static F first[FIELD*FIELD],second[FIELD*FIELD],third[FIELD*FIELD];
static int fold(int x){x&=63;return x<32?x:63-x;}

static Pixel originals[32*32];
static void lay(const Byte* raw,int material){
    for(int i=0;i<1024;i++)
        originals[i]=(Pixel){raw[i],raw[i+1024],raw[i+2048],0}*(1.f/255)-.5f;
    for(int y=0;y<32;y++)for(int x=0;x<32;x++){
        Pixel c=originals[y*32+x];
        if(material==1)c=3*c-(2.f/3)*(c[0]+c[1]+c[2]);
        if(material==2){
            Pixel friends={};
            for(int j=y-1;j<=y+1;j++)for(int k=x-1;k<=x+1;k++)
                if(!(j&~31)&&!(k&~31))friends+=originals[j*32+k];
            c-=friends*(1.f/9);
        }
        if(material==3){
            /* Log by reducing twice with square roots, using
             * log v = 2 atanh((v-1)/(v+1)). */
            c+=.6f;
            for(int k=0;k<2;k++)asm("vsqrtps %1,%0":"=v"(c):"v"(c));
            c=(c-1)/(c+1);
            Pixel u=c*c;c*=3.6f*(1+u*(1.f/3+u*.2f));
        }
        c[3]=(c[0]+10*c[1]+c[2])*(1.f/12);
        ground[(y+16)*64+x+16]=c;
    }
    for(int y=-16;y<48;y++)for(int x=-16;x<48;x++)
        if((x|y)&~31)ground[(y+16)*64+x+16]=ground[(fold(y)+16)*64+fold(x)+16];
}
static float cubic(float v){
    float x=__builtin_fabsf(v);
    if(x<1.f)return 1.f+x*x*(1.25f*x-2.25f);
    return -.75f*(((x-5.f)*x+8.f)*x-4.f);
}
static int axis(float z,Pixel* weights){
    z+=31.5f;
    int a=(int)z-1;
    for(int k=0;k<4;++k)(*weights)[k]=cubic(a+k-z);
    return a;
}
static void aim(Point* points,int size,float cos,float sin,int mirror){
    for(int i=0;i<size;++i)for(int k=0;k<size;++k){
        float x=32.f*k/(size-1)-16,y=32.f*i/(size-1)-16;
        Point *p=&points[i*size+k];
        int a=axis((1-2*mirror)*(x*cos-y*sin),&p->wx);
        int b=axis(y*cos+x*sin,&p->wy);
        p->at=64*b+a;
    }
}
/* Each horizontal read asks for four pixels at once. A float4
 * contains red, green, blue and a combined brightness measurement. */
typedef float Read __attribute__((vector_size(64),aligned(4)));
static void open_eye(const Point* at,int size){
    for(int i=0;i<size*size;++i){
        const Pixel* row=ground+at[i].at;
        F hold={};
        for(int k=0;k<4;++k)hold+=*(const Read*)(row+64*k)*at[i].wy[k];
        Pixel x=at[i].wx;
        Pixel p={};
        for(int k=0;k<4;++k)p+=((Pixel*)&hold)[k]*x[k];
        exposure[i]=p;
    }
}
/* At one place, ask five questions. Start with how much brighter
 * the right is than the left, and the bottom than the top. Also ask
 * by how much two readings like this disagree with each other. */
static void questions(int s){
    int n=s-2;
    for(int i=0;i<n;++i)for(int k=0;k<n;++k){
        Pixel *p=exposure+(i+1)*s+k+1;
        float mid=2*p[0][3],e=p[1][3],w=p[-1][3],t=p[-s][3],b=p[s][3];
        F z={p[0][0],p[0][1],p[0][2],1,
             e-w,b-t,e+w-mid,b+t-mid,
             .5f*(p[-s-1][3]+p[s+1][3]-p[1-s][3]-p[s-1][3])};
        first[i*n+k]=z;
    }
}
enum { DIAGONAL=0xa488 };
static F pair(F a,F b){
    const I left={0,1,2,4,4,4,4,5,5,5,6,6,6,7,7,8},right={3,3,3,4,5,7,8,5,6,8,6,7,8,7,8,8};
    return __builtin_shuffle(a,left)*__builtin_shuffle(b,right);
}
/* Let a window agree on an answer. One separable pass. */
static int horizontal(F* dst,const F* src,int rows,int cols,int box){
    int n=(cols-box)/2+1;
    float scale=1.f/box;
    for(int i=0;i<rows;++i)for(int k=0;k<n;++k){
        int start=i*cols+2*k;
        F v={};
        for(int j=0;j<box;++j)v+=src[start+j];
        dst[k*rows+i]=scale*v;
    }
    return n;
}
static int pool(F* dst,F* work,const F* src,int n,int box){
    int m=horizontal(work,src,n,n,box);
    return horizontal(dst,work,m,n,box);
}
static F replace(F a,F b,unsigned short mask){
    return __builtin_ia32_blendmps_512_mask(a,b,mask);
}
static int together(int n){
    for(int i=0;i<n*n;++i)second[i]=pair(first[i],first[i]);
    int size=pool(second,third,second,n,OBSERVE);
#ifdef APART
    /* An earlier edition let the place for the second thing be
     * chosen independently. Keep even the diagonal readings equal. */
    pool(first,third,first,n,OBSERVE);
    for(int k=0;k<size*size;++k)
        second[k]=replace(pair(first[k],first[k]),second[k],DIAGONAL);
#endif
    for(int k=0;k<size*size;++k){
        F v=second[k],e=replace((F){},v,DIAGONAL);
        F confidence=rsvec(.0016f+sum_lanes(e));
        second[k]=v*replace(confidence,line(.25f),7);
    }
    return pool(first,third,second,size,3);
}
#ifdef WAVES

/* Measure color contrasts in each patch. */
#ifndef APERTURE
#define APERTURE 6
#endif
enum { WINDOWS=64 };
static F spectral[3][WINDOWS][2];
static B strip[3][(FIELD+8)*8],freq[32*64],dummy[32*64];
extern void ribbon(void* out,const Pixel* image,L side,L plane_bytes);
extern void waves(void* out,void* in,B* questions,int places,L plane_bytes);
asm(
    ".att_syntax prefix\n"
    ".text\n"
    ".intel_syntax noprefix\n"
    ".global ribbon,waves\n"
    "# ribbon(dst,src,width,plane_size_in_bytes)\n"
    "#\n"
    "# Read the next eight lines. Interleave them in the order in which\n"
    "# waves will want the evidence, so a single contiguous read can\n"
    "# supply a whole group of overlapping questions about a boundary.\n"
    "ribbon:\n"
    "    mov r9d,edx\n"
    "    shl edx,4\n"
    "    lea r8,[rdx+rdx*2]\n"
    "    vmovdqu8 ymm2,[rip+.Lreorder]\n"
    "    vpmovzxbw zmm2,ymm2\n"
    "1:\n"
    "    vmovaps xmm0,[rsi]\n"
    "    vinsertf32x4 zmm0,zmm0,[rsi+rdx],1\n"
    "    vinsertf32x4 zmm0,zmm0,[rsi+rdx*2],2\n"
    "    vinsertf32x4 zmm0,zmm0,[rsi+r8],3\n"
    "    lea r10,[rsi+rdx*4]\n"
    "    vmovaps xmm1,[r10]\n"
    "    vinsertf32x4 zmm1,zmm1,[r10+rdx],1\n"
    "    vinsertf32x4 zmm1,zmm1,[r10+rdx*2],2\n"
    "    vinsertf32x4 zmm1,zmm1,[r10+r8],3\n"
    "    vcvtne2ps2bf16 zmm0,zmm1,zmm0\n"
    "    vpermw zmm0,zmm2,zmm0\n"
    "    vmovaps [rdi],xmm0\n"
    "    vextractf32x4 [rdi+rcx],zmm0,1\n"
    "    vextractf32x4 [rdi+rcx*2],zmm0,2\n"
    "    add rsi,16\n"
    "    add rdi,16\n"
    "    dec r9d\n"
    "    jnz 1b\n"
    "    ret\n"
    ".Lreorder:\n"
    "    .byte 0,4,8,12,16,20,24,28,1,5,9,13,17,21,25,29,2,6,10,14,18,22,26,30,3,7,11,15,19,23,27,31\n"
    "# waves(dst,strip,filters,places,plane_size_in_bytes)\n"
    "#\n"
    "# Keep everything known about the questions in four registers.\n"
    "# Let each new query be a view into the strip. No copy per query.\n"
    "waves:\n"
    "    mov r9d,128\n"
    "    push 32\n"
    "    pop r11\n"
    "    tileloadd tmm4,[rdx+r9]\n"
    "    tileloadd tmm5,[rdx+r9+64]\n"
    "    tileloadd tmm6,[rdx+r9+2048]\n"
    "    tileloadd tmm7,[rdx+r9+2112]\n"
    "    push 3\n"
    "    pop r10\n"
    "1:  mov edx,ecx\n"
    "    push rsi\n"
    "    push rdi\n"
    "2:  tileloadd tmm2,[rsi+r11]\n"
    "    tileloadd tmm3,[rsi+r11+64]\n"
    "    tilezero tmm0\n"
    "    tilezero tmm1\n"
    "    tdpbf16ps tmm0,tmm2,tmm4\n"
    "    tdpbf16ps tmm1,tmm2,tmm5\n"
    "    tdpbf16ps tmm0,tmm3,tmm6\n"
    "    tdpbf16ps tmm1,tmm3,tmm7\n"
    "    tilestored [rdi+r9],tmm0\n"
    "    tilestored [rdi+r9+64],tmm1\n"
    "    add rsi,512\n"
    "    add rdi,2048\n"
    "    sub edx,16\n"
    "    jg 2b\n"
    "    pop rdi\n"
    "    pop rsi\n"
    "    add rsi,r8\n"
    "    add rdi,8192\n"
    "    dec r10d\n"
    "    jnz 1b\n"
    "    ret\n"
    ".att_syntax prefix\n"
);
static void inscribe(void){
    static const signed char directions[13][2]={{0,1},{1,0},{-1,1},{1,1},{0,2},{2,0},{-2,1},{-1,2},{1,2},{2,1},{-2,2},{2,2},{0,3}};
    static float stencil[32][64];
    for(int i=0;i<APERTURE;i++)for(int j=0;j<APERTURE;j++){
        float x=2.f*j/(APERTURE-1)-1,y=2.f*i/(APERTURE-1)-1;
        double pen=-1.5*(x*x+y*y)*.18033688011112042;
        asm("f2xm1":"=t"(pen):"0"(pen));pen+=1;
        pen*=pen;pen*=pen;pen*=pen;
        stencil[0][8*j+i]=.25f/(APERTURE*APERTURE);
        for(int h=0;h<13;h++){
            double re,im,phase=2*(x*directions[h][0]+y*directions[h][1]);
            asm("fsincos":"=t"(re),"=u"(im):"0"(phase));
            stencil[h+3][8*j+i]=pen*re;
            stencil[h+19][8*j+i]=pen*im;
        }
    }
    for(int j=1;j<32;j++){
        float mu=0,p=1e-8f;
        for(int k=0;k<64;k++)mu+=stencil[j][k]/(APERTURE*APERTURE);
        for(int k=0;k<64;k++)if(k/8<APERTURE&&k%8<APERTURE){
            stencil[j][k]-=mu;
            p+=stencil[j][k]*stencil[j][k];
        }
        for(int k=0;k<64;k++)stencil[j][k]/=root(p);
    }
    pack(dummy,freq,stencil,32,64,64);
}
static int boundary(int s){
    int n=(s-APERTURE)/2+1;
    for(int i=0;i<n;i++){
        ribbon(strip,exposure+2*i*s,s,sizeof(*strip));
        waves(spectral,strip,freq,n,sizeof(*strip));
        for(int j=0;j<n;++j){
            F strength={};
            for(int c=0;c<3;c++){
                F a=spectral[c][j][0],b=spectral[c][j][1];
                strength=max(strength,a*a+b*b);
            }
            F evidence;
            asm("vsqrtps %1,%0":"=v"(evidence):"v"(strength+1e-6f));
            for(int c=0;c<3;c++)evidence[c]=spectral[c][j][0][0];
            second[i*n+j]=evidence;
        }
    }
    return pool(first,third,second,n,3);
}
#endif
/* Return the side, m, of the m*m table we wrote. At each place
 * we have a short description made of 4x4 such readings. */
typedef F Patch[WORD/16];
static int see(Patch row[],const Point* points,int size){
    open_eye(points,size);
#ifdef WAVES
    int n=boundary(size);
#else
    questions(size);
    int n=together(size-2);
#endif
    int m=n-(WINDOW-1);
    for(int i=0;i<m;++i)for(int j=0;j<m;++j){
        for(int y=0;y<WINDOW;++y)
            __builtin_memcpy(&row[i*m+j][y*WINDOW],&first[(i+y)*n+j],WINDOW*sizeof(F));
    }
    for(int i=m*m;i<pad(m*m,32);++i)__builtin_memset(row[i],0,sizeof(Patch));
    return m;
}

/* Given a few measurements, ask a more economical set of questions
 * next time. PCA in the small, unlabeled space of patch readings. */
typedef union {
    float at[WORD][WORD];
    F panel[WORD][WORD/16];
} Square;
static Square covariance,change;
static void mix(Patch x,Patch y,float c,float s){
    for(int k=0;k<WORD/16;k++){
        F a=x[k],b=y[k];
        x[k]=c*a-s*b;y[k]=s*a+c*b;
    }
}
#define g covariance.at
static void turn(void){
    __builtin_memset(&change,0,sizeof change);
    float light=0;
    for(int j=0;j<WORD;j++)change.at[j][j]=1,light+=g[j][j];
    for(int r=0;r<16;r++){
        int work=0;
        for(int j=0;j<WORD;j++)for(int i=0;i<j;i++){
            float a=g[i][i],b=g[i][j],d=g[j][j],w=d-a,z=2*b;
            if(__builtin_fabsf(z)<1e-8f*(light+1))continue;
            ++work;
            float t=z/(w+__builtin_copysignf(root(w*w+z*z),w));
            float c=1/root(1+t*t),s=t*c;
            mix(change.panel[i],change.panel[j],c,s);
            mix(covariance.panel[i],covariance.panel[j],c,s);
            for(int k=0;k<WORD;k++){
                g[k][i]=g[i][k];g[k][j]=g[j][k];
            }
            g[i][i]=a-t*b;g[j][j]=d+t*b;
            g[i][j]=g[j][i]=0;
        }
        if(!work)break;
    }
}
static void select_basis(Patch* projection,int kept,int samples){
    turn();
    float typical=0;
    for(int i=0;i<WORD;i++)typical+=g[i][i]/WORD;
    for(int i=0;i<kept;i++){
        int j=0;
        for(int k=1;k<WORD;k++)if(g[k][k]>g[j][j])j=k;
        float a=root(samples/(1e-6f+g[j][j]+.04f*typical));
        for(int k=0;k<WORD/16;k++)projection[i][k]=change.panel[j][k]*a;
        g[j][j]=-1.e10f;
    }
}
#undef g
#ifndef KEPT
#define KEPT 128
#endif
#ifndef LOCATE
#define LOCATE 16
#endif
#ifndef SIZES
#define SIZES 32,64,96
#endif
#ifndef TILTS
#define TILTS 1
#endif
#ifndef DEPTH
#define DEPTH 7
#endif
enum { MAX_POS=(FIELD/4)*(FIELD/4), D=2*KEPT+4*LOCATE, DL=D*D/16, FEATURE=D*D/4 };
_Static_assert(!(D%32)&&!(KEPT%32)&&KEPT<=WORD&&LOCATE<=KEPT,"Use complete CPU tiles.");
static const Byte sizes[]={64,SIZES};
enum { VIEWS=2*TILTS, SCALES=sizeof sizes };
static struct View { Point* look; F place[4][MAX_POS/16]; } events[VIEWS][SCALES];
static Patch map_patch[MAX_POS],projection[KEPT];
static B basis[WORD*KEPT],left[D*MAX_POS+WORD*MAX_POS],right[sizeof left/2];
static F table[D*MAX_POS/16],scene[DL],revision[DL],story[DL];
static int material;
static void prepare(void){
#ifdef WAVES
    inscribe();
#endif
    for(int j=0;j<VIEWS;++j)for(int i=0;i<SCALES;++i){
        int s=sizes[i];
        if(s>FIELD||s<32)quit(64);
        struct View* v=&events[j][i];
        v->look=arena(s*s*sizeof(Point));
        float sn=(j/2==1?.30901699f:j/2==2?-.30901699f:0);
        aim(v->look,s,root(1-sn*sn),sn,j&1);
        /* Ask the regular reading routine for the side it actually produced. */
        int m=see(map_patch,v->look,s);
        for(int k=0;k<m*m;++k)for(int z=0;z<2;z++){
            float u=2.f*(z?k/m:k%m)/(m-1)-1;
            ((float*)v->place[z])[k]=u;
            ((float*)v->place[z+2])[k]=.5f-u*u;
        }
    }
}
static void vocabulary(const Byte* train,int examples){
    int positions=0;
    for(int i=0;i<examples;i++){
        lay(train+3072*i,material);
        int m=see(map_patch,events[0][0].look,sizes[0]),p=pad(m*m,32);
        for(int k=0;k<p;k++)for(int j=0;j<WORD;j++)
            ((float*)table)[j*p+k]=((float*)map_patch[k])[j];
        pack(left,right,table,WORD,p,p);
        compare(&covariance,left,right,WORD,WORD,i?-p:p);
        positions+=m*m;
    }
    select_basis(projection,KEPT,positions);
    pack(basis,right,projection,KEPT,WORD,WORD);
}
/* Combine local observations, retaining approximate position. */
static void witness(struct View* v,int m,int p){
    pack(left,right,map_patch,p,WORD,WORD);
    compare(table,basis,right,KEPT,p,WORD);
    F scale=line(1/root(m));
    int stride=p/16;
    for(int i=0;i<stride;i++){
        F second={},fourth={};
        for(int j=0;j<KEPT;j++){
            F a=table[j*stride+i];a*=a;
            second+=a;fourth+=a*a;
            table[(KEPT+j)*stride+i]=a;
        }
        F linear=scale*rsvec(max(second,line(.0004f))),
          energy=scale*rsvec(max(fourth,line(1e-12f)));
        for(int j=0;j<KEPT;j++){
            table[j*stride+i]*=linear;
            table[(KEPT+j)*stride+i]*=energy;
        }
        for(int j=0;j<LOCATE;j++)for(int k=0;k<4;k++)
            table[(2*KEPT+4*j+k)*stride+i]=v->place[k][i]*table[j*stride+i];
    }
}
static F normalize(F* x,int len){
    F q={};
    for(int k=0;k<len;++k)q+=x[k]*x[k];
    q=rsvec(sum_lanes(q)+1e-10f);
    for(int k=0;k<len;++k)x[k]*=q;
    return q;
}
static void publish(F* out){
    normalize(scene,DL);
    __builtin_memset(story,0,sizeof story);
    for(int j=0;j<DEPTH;j++){
        pack(left,right,scene,D,D,D);
        compare(revision,left,right,D,D,D);
        for(int k=0;k<DL;k++){
            story[k]=1.25f*(story[k]+scene[k]);
            scene[k]=3*scene[k]-revision[k];
        }
    }
    for(int k=0;k<DL;k++)story[k]+=scene[k];
    /* For the first version, use the quarter from the old PCA program. */
    for(int j=0;j<D/2;j++)for(int k=0;k<D/2;k++)
        ((float*)out)[j*(D/2)+k]=((float*)story)[2*j*D+2*k+1];
    normalize(out,FEATURE/16);
}
static void explain(F* out,const Byte* pixels){
    lay(pixels,material);
    int add=1;
#ifdef SEPARATE
    static F printout[FEATURE/16];
    __builtin_memset(out,0,sizeof printout);
#endif
    for(int j=0;j<VIEWS;j++){
     for(int k=1;k<SCALES;k++){
        struct View* v=&events[j][k];
        int m=see(map_patch,v->look,sizes[k]),p=pad(m*m,32);
        witness(v,m,p);
        pack(left,right,table,D,p,p);
        compare(scene,left,right,D,D,add*p);
        add=-1;
     }
#ifdef SEPARATE
     publish(printout);
     for(int k=0;k<FEATURE/16;k++)out[k]+=printout[k];
     add=1;
#endif
    }
#ifndef SEPARATE
    publish(out);
#endif
}
