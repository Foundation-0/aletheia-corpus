/* Pack this executable, the lossless training pixels, and the encoded
 * labels into a single file. At cold start it relearns how the reference
 * images should vote, then classifies the new pixels from stdin.
 *
 * ./blank fit <train.x 3<train.y >run
 * chmod +x run
 * ./run <query.x >pred
 * ./run unpack >restored.x 3>restored.y
 */

/* If the training labels take fewer bytes to send, there may
 * be room to send the classifier that informed those guesses,
 * including all the code and state it needs to work offline.
 *
 * Teach the learner as it reads the file so that the rules it
 * has written don't have to be included too.
 *
 * Both ends have the same training pixels at this point. To
 * read the i-th label they can consult labels 0 through i-1.
 * A prediction table is made BEFORE decoding the next label. */
static int taught;
#ifndef SHARPEN
#define SHARPEN 4
#endif
#ifndef BEFORE
#define BEFORE 1
#endif
#ifndef FALLBACK
#define FALLBACK .00025f
#endif
static float *shortage;
typedef struct {
    Opinion follows;  /* Ask the past examples to identify this picture. */
    Opinion precedes; /* If we could have shown it to them sooner, how
                         many bits of their answers could it have saved? */
} Revision;

static void initialize_teacher(void){
    each(occupied,popularity);
    shortage=arena(total*4);
    for(int i=0;i<total;i++)shortage[i]=0;
}

static Revision reconsider(int current,int k_end){
    Revision v={};
    F one=line(quiet[current]);
    for(int j=0;j<(k_end+15)/16;j++){
        F evidence=bid(current,j);
        F earlier=evidence*((F*)quiet)[j];
        F cured=more((evidence*one)*((F*)shortage)[j]);
        for(int k=0;k<16 && 16*j+k<k_end;k++){
            int c=name[16*j+k];
            v.follows.of[c]+=earlier[k];
            v.precedes.of[c]+=cured[k];
        }
    }
    return v;
}

static Opinion guesses(Revision v){
    Opinion p={};
    F high=line(-1.e8f),all={};
    for(int c=0;c<LABELS;c++){
        p.rows[c]=SHARPEN*(bits(v.follows.rows[c]+.001f)
                              +BEFORE*v.precedes.rows[c]);
        high=max(high,p.rows[c]);
    }
    high=maximum(high);
    for(int c=CLASSES;c<16*LABELS;c++)p.of[c]=-1.e8f;
    for(int c=0;c<LABELS;c++)
        all+=p.rows[c]=power(p.rows[c]-high);
    all=sum_lanes(all);
    for(int c=0;c<LABELS;c++)p.rows[c]/=all;
    return p;
}

/* At each decoder state one of the 100 outcomes has the highest
 * probability. The same computation answers new queries at ANY
 * point along the course. */
static int best(const Opinion* p){
    int k=0;
    for(int c=1;c<CLASSES;c++)if(p->of[c]>p->of[k])k=c;
    return k;
}

static void tell(int category,Revision row){
    int i=taught++;
    name[i]=category;
    shortage[i]=(float)i/(n*(FALLBACK+row.follows.of[category]));
}
static void try_one(int i){
    Opinion p=guesses(reconsider(rows+i,taught));
    answer[i]=best(&p);
}
/* The pixel codec is shared with the CUDA voter. The color
 * predictor in this first section comes from student.cu. */
typedef struct {int channel,scale,prediction;} Symbol;
static int magnitude(int x){return x<0?-x:x;}
static int med(int a,int b,int c){
 if(a>b){int d=a;a=b;b=d;}return c<a?a:c>b?b:c;
}
static int earlier(const Byte* image,int i,int ch){
 return image[i+ch*1024]-(ch==1?0:image[i+1024]);
}
static Symbol readColor(const Byte* image,int k){
 int p=k%1024,x=p%32,y=p/32,v=k/1024,ch=v<2?1-v:v;
 int prior=ch==1?128:0,u=y?earlier(image,p-32,ch):prior,l=x?earlier(image,p-1,ch):u;
 int corner=x&&y?earlier(image,p-33,ch):u;
 int right=x<31&&y?earlier(image,p-31,ch):u;
 int guess=med(l,u,l+u-corner);
 if(x&&y){
   int n=ch==1?med(u,l,(u+right)/2):med(corner,l,u);
   guess=(7*guess+n+4)>>3;
 }
 int a=magnitude(l-corner)+magnitude(u-corner),b=magnitude(u-right);
 int edge=(l<u);
 int green=ch==1?0:image[1024+p];
 int shock=ch==1?0:magnitude(green-(x?image[p+1023]:y?image[p+992]:green));
 int scale=a+b+shock/4+1;
 scale=31-__builtin_clz(scale);
 scale=(scale<16?scale:15)+16*edge+32*v;
 return (Symbol){ch,scale,guess+green};
}

typedef unsigned PixelCount;
enum { CONTEXTS=96, R=14,MASS=1<<R, ROOM=6148,
       LOWER=1<<23, DICT=257*CONTEXTS };
static B *cdf,*lengths;
static Byte *archive,*alphabet;
static int *off;
static void histogram(const Byte* photo,PixelCount* freq){
    for(int k=0;k<3072;k++){
        Symbol s=readColor(photo,k);
        Byte r=photo[1024*s.channel+k%1024]-s.prediction;
        ++freq[s.scale*256+r];
    }
}
enum { BLOCK=256 };
typedef PixelCount Row[CONTEXTS*256];
static Row* record_counts;
static void collect(int i){
    int start=i*BLOCK;
    for(int j=start;j<n&&j<start+BLOCK;j++)
        histogram(photos+3072*j,record_counts[i]);
}
static void pack_pixels(int i){
    unsigned state=LOWER;
    const Byte* x=photos+3072*i;
    Byte* dst=archive+ROOM*i,*next=dst;
    for(int k=3072;k--;){
        Symbol s=readColor(x,k);
        Byte r=x[1024*s.channel+k%1024]-s.prediction;
        int q=257*s.scale+r;
        unsigned a=cdf[q],f=cdf[q+1]-a;
        while(state>=((LOWER>>R)<<8)*f)*next++=state,state>>=8;
        state=((state/f)<<R)+state%f+a;
    }
    for(int u=0;u<4;u++)*next++=state,state>>=8;
    lengths[i]=next-dst;
}
static int write_album(void){
    int labels;
    photos=supply(0,3072,&n);
    target=supply(3,1,&labels);
    if(n!=labels||n>50000)return 65;
    for(int i=0;i<n;i++)if(target[i]>=100)return 65;

    cdf=arena(2*DICT);lengths=arena(2*n);
    int count=(n-1)/BLOCK+1;
    record_counts=arena(count*sizeof *record_counts);
    each(count,collect);
    for(int j=1;j<count;j++)for(int k=0;k<CONTEXTS*256;k++)
        record_counts[0][k]+=record_counts[j][k];
    for(int i=0;i<CONTEXTS;++i){
        const PixelCount* freq=record_counts[0]+256*i;
        L sum=0,prev=0;
        for(int j=0;j<256;++j)sum+=freq[j];
        for(int j=0;j<256;++j){
            cdf[257*i+j]=sum?j+(MASS-256)*prev/sum:j*(MASS/256);
            prev+=freq[j];
        }
        cdf[257*i+256]=MASS;
    }
    archive=arena((L)n*ROOM);
    each(n,pack_pixels);
    ship(&n,4,1);
    ship(cdf,2*DICT,1);
    ship(lengths,2*n,1);
    for(int i=0;i<n;++i)ship(archive+ROOM*i,lengths[i],1);
    return 0;
}

static void unpack_pixels(int i){
    unsigned state=0;
    int p=off[i+1];
    Byte* x=photos+3072*i;
    for(int j=0;j<4;j++)state=state<<8|archive[--p];
    if(state<LOWER||state>=LOWER*256u)quit(65);
    for(int k=0;k<3072;k++){
        Symbol s=readColor(x,k);
        int h=state&(MASS-1),r=alphabet[MASS*s.scale+h],q=s.scale*257+r;
        x[1024*s.channel+k%1024]=s.prediction+r;
        state=(cdf[q+1]-cdf[q])*(state>>R)+h-cdf[q];
        while(state<LOWER){
            if(p<=off[i])quit(65);
            state=state<<8|archive[--p];
        }
    }
    if(p!=off[i]||state!=LOWER)quit(65);
}
/* Locate the end of the pixel payload before allocating anything large. */
static L border(Byte* data,L len){
    if(len<4)quit(65);
    n=*(int*)data;
    if(n<1||n>50000||len<4+2*DICT+2*n)quit(65);
    cdf=(B*)(data+4);
    lengths=cdf+DICT;
    archive=data+4+2*DICT+2*n;
    off=arena((n+1)*4);
    for(int j=0;j<n;++j){
        if(lengths[j]<4||lengths[j]>ROOM)quit(65);
        off[j+1]=off[j]+lengths[j];
    }
    L pixels=(archive-data)+off[n];
    if(pixels>len||len-pixels>2*n+4)quit(65);
    return pixels;
}
static void open_album(void){
    alphabet=arena(MASS*CONTEXTS);
    for(int i=0;i<CONTEXTS;i++){
        B* p=cdf+257*i;
        if(*p||p[256]!=MASS)quit(65);
        for(int j=0;j<256;j++){
            if(p[j]>=p[j+1]||p[j+1]>MASS)quit(65);
            for(int k=p[j];k<p[j+1];k++)alphabet[MASS*i+k]=j;
        }
    }
    photos=arena(n*3072);
    each(n,unpack_pixels);
}
static int mode(const L* stack,const char* name){
    if(*stack!=2)return 0;
    const char* s=(void*)stack[2];
    while(*s&&*s==*name)++s,++name;
    return *s==*name;
}

static void prepare_course(void){
    organize();illustrate(INKS);cosine();discount(ROUNDS);
    each(occupied,spread);each(occupied,apply);
    if(m)initialize_votes();
    else{
        quiet=arena(total*4);
        name=arena(total*4);
    }
    initialize_teacher();
}

/* One correction. How many of the labels still need sending? */
static int remaining[CLASSES];
enum { PREC=16, WHERE=(1<<PREC)-1 };
static unsigned stop[CLASSES+1];
static Revision waiting;
static void tomorrow(void){
    L count=0,seen[CLASSES+1];
    waiting=reconsider(taught,taught);
    Opinion p=guesses(waiting);
    for(int c=0;c<CLASSES;c++){
        L request=remaining[c];
        request*=1+(int)(16777216*p.of[c]);
        seen[c]=count;
        count+=request;
    }
    seen[CLASSES]=count;
    for(int c=0;c<=CLASSES;c++)
        stop[c]=c+(WHERE+1-CLASSES)*seen[c]/count;
}

static void begin_lesson(void){
    if(n%CLASSES)quit(65);
    for(int j=0;j<CLASSES;j++)remaining[j]=n/CLASSES;
}
static void accept(int label){
    if(remaining[label]--<=0)quit(65);
    tell(label,waiting);
}

/* rANS needs the probability tables in reverse. The lesson
 * visits the images in their original order first, and stores
 * exactly the range for each label. */
typedef struct {int start,width;} Range;
static void send_labels(int audit){
    Range* want=arena(n*sizeof(Range));
    begin_lesson();
    while(taught<n){
        tomorrow();
        int c=target[taught];
        want[taught]=(Range){stop[c],stop[c+1]-stop[c]};
        accept(c);
    }
    if(audit)ship(want,n*sizeof(*want),5);
    int room=2*n+4,p=room;
    Byte* stack=arena(room);
    unsigned state=LOWER;
    for(int i=n;i--;){
        unsigned freq=want[i].width;
        while(state>=((LOWER>>PREC)<<8)*freq){
            stack[--p]=state;
            state>>=8;
        }
        state=((state/freq)<<PREC)+(state%freq)+want[i].start;
    }
    ship(&state,4,1);
    ship(stack+p,room-p,1);
}

static unsigned wire;
static Byte* letter;
static int cursor;

static void receive(int delivered){
    if(delivered<4)return;
    if(!cursor){
        __builtin_memcpy(&wire,letter,4);
        if(wire<LOWER||wire>=256u*LOWER)quit(65);
        begin_lesson();
        cursor=4;
    }
    while(taught<n){
        tomorrow();                /* no access to the next label */
        unsigned part=wire&WHERE;
        int c=0;
        while(stop[c+1]<=part)++c;
        unsigned next=(stop[c+1]-stop[c])*(wire>>PREC)+part-stop[c];
        int p=cursor;
        while(next<LOWER){
            if(p>=delivered)return; /* this answer isn't fully delivered */
            next=next*256+letter[p++];
        }
        cursor=p;
        wire=next;
        target[taught]=c;
        accept(c);                 /* this answer can now inform the learner */
    }
    if(wire!=LOWER||cursor!=delivered)quit(65);
}
int run(const L* args){
    int audit=mode(args,"audit"),unpack=mode(args,"unpack");
    int width=mode(args,"width");
    L fd=ask(2,args[1],0,0);
    L size=ask(8,fd,0,2);
    if(size<232)return 66;
    Byte* self=map(size,1,2,fd);
    ask(3,fd,0,0);
    start();
    L code=*(const L*)(self+64+32);
    if(code<=0||code>size)return 65;
    if(mode(args,"fit")||audit){
        ship(self,code,1);
        if(write_album())return 65;
        prepare_course();
        send_labels(audit);
        return 0;
    }
    L pixels=border(self+code,size-code);
    letter=self+code+pixels;
    int lessons=size-code-pixels;
    if(width){int lengths[]={code,pixels,lessons};ship(lengths,12,1);return 0;}
    open_album();
    target=arena(n);
    int early=mode(args,"early");
    int proving=mode(args,"prove");
    int chart=proving||mode(args,"chart");
    if(*args>1&&!unpack&&!early&&!chart)return 64;
    if(!unpack)queries=supply(0,3072,&m);
    prepare_course();
    if(unpack){
        receive(lessons);
        ship(photos,n*3072,1);
        ship(target,taught,3);
        return 0;
    }
    int marks=1,prev=-1;
    int* bytes=chart?(int*)supply(4,sizeof(int),&marks):&lessons;
    for(int i=0;i<marks;i++){
        int paid=bytes[i];
        if(paid<=prev||paid>lessons)return 65;
        prev=paid;
        receive(paid);
#ifdef FINAL_REVIEW
        if(!early && taught==n)vote();
        else
#endif
            each(m,try_one);
        if(chart)ship(&taught,4,1);
        ship(answer,m,1);
    }
    if(proving){
        ship(photos,n*3072,3);
        ship(target,taught,5);
    }
    return 0;
}
