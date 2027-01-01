/* Train and run the texture classifier implemented in pairs.s.
   Fit reads images on stdin and labels on fd 3, then writes the model
   to stdout. Prediction reads new images on stdin and the model on fd 3. */
#ifndef H
#define H 128
#endif
#ifndef PASSES
#define PASSES 3
#endif
#ifndef D
#define D (H*H/4)
#endif
enum {ROOM=50000,CLASSES=100,B=16,L=D/B};
typedef unsigned char byte;
typedef float fourlines __attribute__((vector_size(64)));
extern byte pixels[3072];
extern float clues[D];
extern void start_encoder(void);
extern void see(void);

static long system_call(long op,long fd,void *buf,long size){
    __asm__ volatile("syscall":"+a"(op):"D"(fd),"S"(buf),"d"(size):"rcx","r11","memory");
    return op;
}
__attribute__((noreturn))
static void stop(int status){
    system_call(60,status,0,0);
    __builtin_unreachable();
}
static int io(int fd,void *data,int length){
    for(int left=length,got;left;left-=got,data=(byte*)data+got){
        got=system_call(fd==1,fd,data,left);
        if(!got && left==length && fd==0)return 0;
        if(got<=0)stop(1);
    }
    return 1;
}
static float bits(float x){
    float out;
    __asm__("fyl2x":"=t"(out):"0"(x),"u"(1.f):"st(1)");
    return out;
}
static float exp2_native(float x){
    float out;
    __asm__("fld %%st;frndint;fxch;fsub %%st(1),%%st;f2xm1;fld1;faddp;fscale;fstp %%st(1)"
            :"=t"(out):"0"(x):"st(1)","st(2)");
    return out;
}
static int rounded(float x){
    int n;
    __asm__("cvtss2si %1,%0":"=r"(n):"x"(x));
    return n;
}
static int credit(int question){
    int x=rounded(clues[question]*(8.f*H/2));
    return x< -127?-127:x>127?127:x;
}
static struct {
    short bias[CLASSES];
    byte words[(L*CLASSES*5+7)/8];
} book;
static byte which[L][CLASSES];
static void format(int writing){
    int bit=0;
    for(int j=0;j<L;++j)
        for(int c=0;c<CLASSES;++c)
            for(int h=0;h<5;++h,++bit){
                byte *word=which[j]+c, *stream=book.words+(bit>>3);
                int b=bit&7;
                if(writing)*stream|=(*word>>h&1)<<b;
                else *word|=(*stream>>b&1)<<h;
            }
}
/* Answering never touches any of the large fit buffers. */
static byte answer(void){
    int pick=-1,high=-2147483647;
    for(int c=0;c<CLASSES;++c){
        int s=book.bias[c];
        for(int j=0;j<L;++j){
            int w=which[j][c];
            int v=credit(B*j+w%B);
            s+=w<B?v:-v;
        }
        if(s>high)high=s,pick=c;
    }
    return pick;
}

/* The fit buffers get their own zero-filled, unbacked memory. */
static float vote[CLASSES][ROOM],total[ROOM],bias[CLASSES];
static signed char facts[L][ROOM][B];
static byte label[ROOM];
static int n,seen[CLASSES];
static float effect[255];
static union {
    fourlines odds[2];
    float candidate[2*B];
} panel[ROOM];
#ifndef STEP
#define STEP (17.31234f/(8*H)) /* bits per unit. alpha=1.5 */
#endif
static void balance_class(int c,float *p){
    float t=0;
    for(int i=0;i<n;++i)t+=p[i];
    float scale=seen[c]/t;
    bias[c]+=bits(scale);
    for(int i=0;i<n;++i)p[i]*=scale;
}
static void balance_images(void){
    for(int i=0;i<n;++i)total[i]=0;
    for(int c=0;c<CLASSES;++c)
        for(int i=0;i<n;++i)total[i]+=vote[c][i];
    for(int i=0;i<n;++i)total[i]=1.f/total[i];
    for(int c=0;c<CLASSES;++c){
        for(int i=0;i<n;++i)vote[c][i]*=total[i];
        balance_class(c,vote[c]);
    }
}
static void rewrite(int page,int replacing){
    int truth[CLASSES][B]={};
    for(int i=0;i<n;++i){
        int *row=truth[label[i]];
        for(int j=0;j<B;++j){
            int response=facts[page][i][j];
            row[j]+=response;
            panel[i].candidate[j]=effect[127+response];
            panel[i].candidate[j+B]=effect[127-response];
        }
    }
    for(int c=0;c<CLASSES;++c){
        float *w=vote[c];
        if(replacing)for(int i=0;i<n;++i)w[i]*=panel[i].candidate[which[page][c]^B];
        fourlines yes={},no={};
        for(int i=0;i<n;++i){
            yes+=w[i]*panel[i].odds[0];
            no+=w[i]*panel[i].odds[1];
        }
        float best=1.e30f;
        int code=0;
        for(int j=0;j<2*B;++j){
            float possible=(j<B?yes:no)[j%B];
            float support=STEP*truth[c][j%B]/seen[c];
            float cost=possible*exp2_native(j<B?-support:support);
            if(cost<best)best=cost,code=j;
        }
        which[page][c]=code;
        for(int i=0;i<n;++i)w[i]*=panel[i].candidate[code];
        balance_class(c,w);
    }
}
static void fit(void){
    for(int k=-127;k<=127;++k)effect[127+k]=exp2_native(k*STEP);
    for(int c=0;c<CLASSES;++c){
        if(!seen[c])stop(1);
        for(int i=0;i<n;++i)vote[c][i]=1.f;
    }
    for(int pass=0;pass<PASSES;++pass){
        for(int p=0;p<L;++p)rewrite((p*193+pass)%L,pass);
        for(int r=0;r<12;++r)balance_images();
    }
    for(int c=0;c<CLASSES;++c){
        int score=rounded((bias[c]-bias[0])/STEP);
        if(score!=(short)score)stop(1);
        book.bias[c]=score;
    }
    format(1);
    io(1,&book,sizeof(book));
}
void run(int argc){
    start_encoder();
    int learning=argc>1;
    if(!learning){
        io(3,&book,sizeof(book));
        format(0);
    }
    while(io(0,pixels,sizeof(pixels))){
        see();
        if(learning){
            if(n==ROOM)stop(1);
            io(3,label+n,1);
            if(label[n]>=CLASSES)stop(1);
            ++seen[label[n]];
            for(int p=0;p<L;++p)
                for(int j=0;j<B;++j)facts[p][n][j]=credit(B*p+j);
            ++n;
        }else{
            byte c=answer();
            io(1,&c,1);
        }
    }
    if(learning)fit();
    stop(0);
}
