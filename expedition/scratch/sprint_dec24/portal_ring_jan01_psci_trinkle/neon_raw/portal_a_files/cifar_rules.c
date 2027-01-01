/* The model stores no training photos. Each five-bit field chooses
 * one of 16 candidate votes and its direction.
 *
 * ./learn fit <train.x 3<train.y 4>/dev/null 5>/dev/null >model
 * ./run <query.x 3<model >pred
 */
/* Run the same sequence of tasks in each worker. Every roundtrip()
 * is a barrier. Memory returned by arena() is shared. As with
 * each(), ordinary variables belong to one worker.
 *
 * Use their original process as a supervisor. The first worker
 * failure ends the run, including any children waiting at a barrier.
 */
static int my_id;
static struct {int arrived,phase;} *gate;
static void futex(int kind,int value){
    L rc;
    register L nil asm("r10")=0;
    asm volatile("syscall":"=a"(rc):"a"(202),"D"(&gate->phase),"S"(kind),"d"(value),"r"(nil):"rcx","r11","memory");
    if(rc<0 && rc!=-4 && rc!=-11)quit(111);
}
static void step_end(void){
    int phase=__atomic_load_n(&gate->phase,__ATOMIC_ACQUIRE);
    if(__atomic_add_fetch(&gate->arrived,1,__ATOMIC_ACQ_REL)==WORKERS){
        gate->arrived=0;
        __atomic_store_n(&gate->phase,phase^1,__ATOMIC_RELEASE);
        futex(1,WORKERS);
    }else while(__atomic_load_n(&gate->phase,__ATOMIC_ACQUIRE)==phase)futex(0,phase);
}
static void roundtrip(int jobs,void work(int)){
    for(int i=my_id;i<jobs;i+=WORKERS)work(i);
    if(WORKERS>1)step_end();
}
static void team(void train(void)){
    if(WORKERS==1){my_id=0;train();return;}
    gate=arena(sizeof *gate);
    L parent=ask(39,0,0,0);
    for(my_id=0;my_id<WORKERS;++my_id){
        L child=ask(57,0,0,0);
        if(child<0)quit(111);
        if(!child){
            if(ask(157,1,9,0)||ask(110,0,0,0)!=parent||tiles())quit(70);
            train();
            quit(0);
        }
    }
    for(int i=0;i<WORKERS;i++){
        int status;L rc;register L nil asm("r10")=0;
        asm volatile("syscall":"=a"(rc),"=m"(status):"a"(61),"D"(-1),"S"(&status),"d"(0),"r"(nil):"rcx","r11","memory");
        if(rc<0||status)quit(70);
    }
}
#ifndef INKS
#define INKS 4
#endif
#ifndef PRICE
#define PRICE 1.3f
#endif
#ifndef PASSES
#define PASSES 3
#endif
#ifndef LINES
#define LINES 64
#endif

typedef signed char S;
typedef B Half __attribute__((vector_size(32)));
typedef S Short __attribute__((vector_size(16)));
static inline Half write16(F x){
    Half y;
    asm("vcvtneps2bf16 %1,%0":"=v"(y):"v"(x));
    return y;
}
typedef unsigned U vec;
static inline F read16(Half x){return (F)(__builtin_convertvector(x,U)<<16);}
static inline I rounded(F x){
    return __builtin_ia32_cvtps2dq512_mask(x,(I){},-1,4);
}
static inline Short small(F x){
    I y=rounded(limit(x,line(-127),line(127)));
    return __builtin_convertvector(y,Short);
}
static inline F expand(Short x){return __builtin_convertvector(x,F);}

enum {
    MEASUREMENTS=FEATURE*INKS, PART=16, WIDTH=LINES*PART,
    PAGES=MEASUREMENTS/WIDTH, PACK=LINES*CLASSES*5/8, UNIT=1024,
    POSSIBLE=0x1000000,
};
_Static_assert(PAGES*WIDTH==MEASUREMENTS && 127*PAGES*LINES<POSSIBLE/2,
    "Use all observations and accumulate exactly.");
typedef Half Raw[INKS][FEATURE/16];
typedef struct {
    B readings[INKS][KEPT*WORD];       /* visual questions */
    float price[PAGES];                /* confidence */
    int opening[CLASSES];              /* unconditional votes */
    Byte pages[PAGES][PACK];
} Model;
typedef S Options[WIDTH];
static Model* book;
static Byte (*chosen)[LINES][CLASSES];
static int index_of[PAGES][LINES][16];

static void find_words(void){
    unsigned k=997;
    for(int p=0;p<PAGES;p++)for(int w=0;w<LINES;w++)for(int j=0;j<16;j++){
        index_of[p][w][j]=k;k=(k+8191)%MEASUREMENTS;
    }
}
static void translate(int writing){
    for(int p=0;p<PAGES;p++)for(int i=0;i<LINES*CLASSES;i++){
        Byte* out=(Byte*)chosen[p]+i;
        for(int k=0;k<5;k++){
            int place=i*5+k,shift=place%8;
            if(writing)book->pages[p][place/8]|=((*out>>k)&1)<<shift;
            else *out|=((book->pages[p][place/8]>>shift)&1)<<k;
        }
    }
}
/* At the same price of five bits, one can change all the votes
 * in the group. This is an orthogonal change of coordinates. */
static F proposed(const B* x,int p,int w){
    Half h;
    for(int i=0;i<16;i++)h[i]=x[index_of[p][w][i]];
    F v=read16(h);
#ifndef ONE
#define PAIR(s)  do { \
    F z=__builtin_shufflevector(v,v,0^s,1^s,2^s,3^s,4^s,5^s,6^s,7^s,8^s,9^s,10^s,11^s,12^s,13^s,14^s,15^s); \
    I sign=(I)(((U){0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}&s)*(0x80000000u/s)); \
    v=z+(F)((I)v^sign); \
} while(0)
    PAIR(1); PAIR(2); PAIR(4); PAIR(8);
#undef PAIR
    v*=.25f;
#endif
    return v;
}
static void options(Options out,const Raw x,int p){
    for(int w=0;w<LINES;w++)
        ((Short*)out)[w]=small(book->price[p]*proposed((const B*)x,p,w));
}
static F written[FEATURE/16];
__attribute__((noipa)) static void raw_facts(Raw out,const Byte* image){
    explain(written,image);
    for(int k=0;k<FEATURE/16;k++)out[material][k]=write16(written[k]);
}
static const Byte* pixels;
static int (*detail)[CLASSES];

/* Prediction. Uses only the Model, never any training image. */
static void predict(int i){
    static Raw facts;Options out __attribute__((aligned(16)));
    for(material=0;material<INKS;material++){
        __builtin_memcpy(basis,book->readings[material],sizeof basis);
        raw_facts(facts,pixels+3072*i);
    }
    int totals[CLASSES];
    __builtin_memcpy(totals,book->opening,sizeof totals);
    for(int p=0;p<PAGES;p++){
        options(out,facts,p);
        for(int w=0;w<LINES;w++){
            S cast[32];
            for(int j=0;j<PART;j++)
                cast[PART+j]=-(cast[j]=out[w*PART+j]);
            for(int c=0;c<CLASSES;c++)totals[c]+=cast[chosen[p][w][c]];
        }
    }
    int winner=0;
    for(int k=1;k<CLASSES;k++)if(totals[k]>totals[winner])winner=k;
    answer[i]=winner;
    if(detail)__builtin_memcpy(detail[i],totals,sizeof totals);

}
/* Update one group of rules at a time. Propose changes independently,
 * then test them together. Accept only if they do not increase the
 * size of the rANS encoding of the training labels. */
static Raw* cache;
static Options *draft;
static float count[128] __attribute__((aligned(64)));
enum { EXAM=128, TASK=512, SUBJECTS=128, SUBJECT_ROWS=8 };
static int pagesize,tasks;
static Options *sample_page(int p,int i){
    return draft+(L)p*pagesize+i;
}
static void capture_raw(int i){raw_facts(cache[i],pixels+3072*i);}
static void choose_price(int p){
    F u={};int stride=n/1024+1,k=(n-1)/stride+1;
    for(int j=0;j<LINES;j++){
        F a={},b={};
        for(int i=0;i<n;i+=stride){
            F v=proposed((B*)cache[i],p,j);
            a+=v;b+=v*v;
        }
        u+=max(b-a*a/(float)k,line(0));
    }
    u=sum_lanes(u)/(float)(k*WIDTH);
    book->price[p]=UNIT*PRICE/root((u[0]+1.e-12f)*LINES*PAGES);
}
static void experience(int tile){
    /* Work on a handful of photos at a time, not one per page
     * in the code. Keep the whole explanation of a photo nearby. */
    for(int p=0;p<PAGES;p++)for(int i=4*tile;i<n&&i<4*(tile+1);i++)
        options(*sample_page(p,i),cache[i],p);
}
static void photograph(void){
    report("observe");
    cache=arena((L)n*sizeof(Raw));
    draft=arena((L)pagesize*PAGES*sizeof(Options));
    for(material=0;material<INKS;material++){
        vocabulary(pixels,n<256?n:256);
        __builtin_memcpy(book->readings[material],basis,sizeof basis);
        each(n,capture_raw);
    }
    report("word choices");
    each(PAGES,choose_price);
    each((n+3)/4,experience);
    reclaim(cache,(L)n*sizeof(Raw));
}
typedef union {F v[8];float of[128];} Scores;
typedef union {I v[8];int of[128];} Ballots;
typedef struct {
    F yes[SUBJECTS][LINES],no[SUBJECTS][LINES],truth[SUBJECTS][LINES];
    Scores mass,off,on,gained;
    int size,proposed_size;
} Campaign;
typedef struct {
    B *syntax,*proposal;
    Byte trial[LINES][SUBJECTS];
    I keep[SUBJECT_ROWS];
    Ballots offset,calibration;
} Desk;
static Desk* desk;
static Campaign* votes;
static int page;
static Scores *base,*introduce,*withdraw;
static Ballots *total_score,*edits;
/* The arrays below are scratch space, private to each worker. */
enum { WALK=EXAM*WIDTH };
static B view_as_rows[WALK] __attribute__((aligned(64))),view_as_cols[WALK] __attribute__((aligned(64))),agree[SUBJECTS*EXAM],discard[WALK] __attribute__((aligned(64)));
static F dispute[SUBJECTS][EXAM/16];

/* Write one chunk of the page's voting rules in a form suitable
 * for trying them all on all the training photos simultaneously. */
static void prepare_edit(int chunk,int proposing){
    static F effects[32][LINES];
    __builtin_memset(effects,0,sizeof effects);
    int c=chunk*32;
    for(int i=c;i<c+32&&i<CLASSES;++i)for(int j=0;j<LINES;++j){
        int q=proposing?desk->trial[j][i]:chosen[page][j][i];
        effects[i-c][j][q%16]=(q&16)?-1:1;
    }
    B* program=(proposing?desk->proposal:desk->syntax)+c*WIDTH;
    pack(discard,program,effects,32,WIDTH,WIDTH);
}
static void outline(int chunk){prepare_edit(chunk,0);}
static void new_page(int chunk){prepare_edit(chunk,1);}
static void apply_page(Scores* out,int batch,B* program){
    Short* x=(Short*)sample_page(page,batch);
    for(int i=0;i<EXAM;i++)for(int w=0;w<LINES;w++){
        int to=(i&-32)*WIDTH+(w/2)*1024+(i%32)*32+(w%2)*16;
        *(Half*)(view_as_rows+to)=write16(expand(*x++));
    }
    compare(out+batch,view_as_rows,program,EXAM,SUBJECTS,WIDTH);
}
/* exp2(x)-1, |x|<=127/1024 */
static F need(F x){
    x*=.69314718056f;
    return x*(1+x*(.5f+x*(1.f/6+x*(1.f/24+x*(1.f/120+x*(1.f/720))))));
}
static void seek(int job){
    Campaign* e=votes+job;
    e->off=e->mass=(Scores){};
    __builtin_memset(e->truth,0,sizeof e->truth);
    for(int j=0;j<TASK;j+=EXAM){
        int first=job*TASK+j;
        if(first>=n)break;
        apply_page(withdraw,first,desk->syntax);
        for(int i=0;i<EXAM;i++){
            int r=i+first;
            for(int q=0;q<SUBJECT_ROWS;q++){
                F p=base[r].v[q],mass=p*power(-withdraw[r].v[q]/UNIT);
                e->mass.v[q]+=mass;e->off.v[q]+=p;
                for(int c=0;c<16;c++)dispute[q*16+c][i/16][i%16]=mass[c];
            }
        }
        pack(agree,discard,dispute,SUBJECTS,EXAM,EXAM);
        Short (*plans)[LINES]=(void*)sample_page(page,first);
        for(int i=0;i<EXAM&&first+i<n;i++){
            F* teach=e->truth[target[first+i]];
            for(int w=0;w<LINES;w++)teach[w]+=expand(plans[i][w])/UNIT;
        }
        for(int sign=0;sign<=1;sign++){
            /* Consequences for this block, laid out in
             * consecutive pairs as pack() would write them. */
            for(int i=0;i<EXAM;i+=2)for(int w=0;w<LINES;w++){
                float q=sign?-1.f/UNIT:1.f/UNIT;
                Half a=write16(need(q*expand(plans[i][w])));
                Half b=write16(need(q*expand(plans[i+1][w])));
                U lo=__builtin_convertvector(a,U),hi=__builtin_convertvector(b,U);
                int to=(w/2)*(EXAM*32)+32*i+32*(w%2);
                *(U*)(view_as_cols+to)=lo+(hi<<16);
            }
            compare(sign?e->no:e->yes,agree,view_as_cols,SUBJECTS,WIDTH,j?-EXAM:EXAM);
        }
    }
}
/* Try both directions of all sixteen edits, holding the rest of
 * the book, minus this page, fixed. As well as the actual vote
 * the label would get, count the cost of votes for wrong answers. */
static Byte write_word(int c,int w,float remaining){
    F a={},b={},y={};
    for(int i=0;i<tasks;i++){
        a+=votes[i].yes[c][w];b+=votes[i].no[c][w];y+=votes[i].truth[c][w];
    }
    F cost[2]={count[c]*bits(1+a/remaining)-y,count[c]*bits(1+b/remaining)+y};
    int best=0;
    for(int i=1;i<32;i++)
        if(cost[i/16][i%16]<cost[best/16][best%16])best=i;
    return best;
}
static void propose_patch(int c){
    float x=1.e-13f;
    for(int i=0;i<tasks;++i)x+=votes[i].mass.of[c];
    for(int w=0;w<LINES;w++)desk->trial[w][c]=write_word(c,w,x);
}
/* See how the edits interact. Find the overall change to the score
 * for each photo, and the resulting cost of the new votes. */
static void try_it(int job){
    Campaign* e=votes+job;
    e->on=e->gained=(Scores){};
    for(int first=job*TASK;first<(job+1)*TASK&&first<n;first+=EXAM){
        apply_page(introduce,first,desk->proposal);
        for(int i=first;i<first+EXAM&&i<n;i++){
            for(int j=0;j<SUBJECT_ROWS;j++){
                F d=introduce[i].v[j]-withdraw[i].v[j];
                e->on.v[j]+=base[i].v[j]*power(d/UNIT);
                edits[i].v[j]=__builtin_convertvector(d,I);
            }
            int c=target[i];
            e->gained.of[c]+=edits[i].of[c];
        }
    }
}
/* Also price two different repairs to the class bias. Choose a
 * change from the whole new page or keep the old votes unchanged. */
static void decide_fix(int j){
    F count_here=((F*)count)[j],old={},q={},got={};
    for(int k=0;k<tasks;k++){
        old+=votes[k].off.v[j];q+=votes[k].on.v[j];
        got+=votes[k].gained.v[j]/UNIT;
    }
    I initial=desk->calibration.v[j];
    F have=__builtin_convertvector(initial,F);
    I a=rounded(limit(UNIT*bits((count_here+1.e-12f)/(old+1.e-12f)), -have-POSSIBLE/2,-have+POSSIBLE/2));
    I b=rounded(limit(UNIT*bits((count_here+1.e-12f)/(q+1.e-12f)), -have-POSSIBLE/2,-have+POSSIBLE/2));
    F s=__builtin_convertvector(a,F)/UNIT,t=__builtin_convertvector(b,F)/UNIT;
    F cost=1.44269504f*(q*power(t)-old*power(s))+(s-t)*count_here-got;
    I keep=desk->keep[j]=cost<0;
    desk->offset.v[j]=(~keep&a)|(keep&b);
}
static Ballots when_ready(int i){
    Ballots update;
    for(int j=0;j<SUBJECT_ROWS;j++)
        update.v[j]=total_score[i].v[j]+(edits[i].v[j]&desk->keep[j])+desk->offset.v[j];
    return update;
}
/* The same distribution will serve for pricing individual
 * edits and (quantized) for the final lossless code. */
static Scores distribution(Ballots a){
    Scores x;F top=line(-1.e10f),norm={};
    for(int j=0;j<SUBJECT_ROWS;j++)x.v[j]=__builtin_convertvector(a.v[j],F)/UNIT;
    for(int j=CLASSES;j<SUBJECTS;++j)x.of[j]=-1.e7f;
    for(int j=0;j<SUBJECT_ROWS;j++)top=max(top,x.v[j]);
    top=maximum(top);
    for(int j=0;j<SUBJECT_ROWS;j++)norm+=x.v[j]=power(x.v[j]-top);
    F mul=1/sum_lanes(norm);
    for(int j=0;j<SUBJECT_ROWS;j++)x.v[j]*=mul;
    for(int j=CLASSES;j<SUBJECTS;j++)x.of[j]=0;
    return x;
}
/* Count the actual bytes needed to encode the labels with rANS.
 * Each block starts with a fresh state so workers can run in parallel. */
static unsigned push(unsigned state,Ballots b,int c,int *bytes){
    int high=b.of[0];
    for(int i=1;i<CLASSES;++i)if(b.of[i]>high)high=b.of[i];
    Ballots v;
    for(int j=0;j<SUBJECT_ROWS;j++){
        I r=b.v[j]-high;
        I mask=r < -64*UNIT;
        r=(mask & (-64*UNIT))|(~mask&r);
        U rep=(U)r*(8388608u/UNIT)+0x47800000;
        /* Protect the unused padded labels too. */
        rep&=rep<=0x47800000u;
        v.v[j]=rounded((F)rep);
    }
    L low=0,sum=0;
    for(int j=0;j<CLASSES;++j){
        if(j==c)low=sum;
        sum+=v.of[j];
    }
    unsigned start=low*65436/sum+c,end=(low+v.of[c])*65436/sum+c+1,width=end-start;
    while(state>=width*32768){++*bytes;state>>=8;}
    return (state/width<<16)+(state%width)+start;
}
static int cost(int i,int trial){
    int bytes=4,end=(i+1)*TASK;
    unsigned state=1<<23;
    for(int r=(end<n?end:n);r-->i*TASK;)
        state=push(state,trial?when_ready(r):total_score[r],target[r],&bytes);
    return bytes;
}
static void start_scoring(int i){
    for(int j=i*TASK;j<(i+1)*TASK&&j<n;++j)base[j]=distribution(total_score[j]);
    votes[i].size=cost(i,0);
}
static void final_cost(int i){votes[i].proposed_size=cost(i,1);}
static void install_score(int i){
    for(int j=i*TASK;j<(i+1)*TASK&&j<n;j++){
        total_score[j]=when_ready(j);
        base[j]=distribution(total_score[j]);
    }
    votes[i].size=votes[i].proposed_size;
}
static void install_word(int c){
    if(desk->keep[c/16][c%16])
        for(int w=0;w<LINES;++w)chosen[page][w][c]=desk->trial[w][c];
    book->opening[c]=desk->calibration.of[c]+=desk->offset.of[c];
}
/* Write the final model to stdout. */
static void production(void){
    roundtrip(tasks,start_scoring);
    for(int pass=0;pass<PASSES;pass++){
        if(!my_id)report("pass");
        for(page=0;page<PAGES;page++){
            roundtrip(4,outline);
            roundtrip(tasks,seek);
            roundtrip(CLASSES,propose_patch);
            roundtrip(4,new_page);
            roundtrip(tasks,try_it);
            roundtrip(SUBJECT_ROWS,decide_fix);
            roundtrip(tasks,final_cost);
            int bytes=0;
            for(int i=0;i<tasks;i++)bytes+=votes[i].proposed_size-votes[i].size;
            if(WORKERS>1)step_end();
#ifdef RECORD
            if(!my_id){
                int current=0;
                for(int i=0;i<tasks;i++)current+=votes[i].size;
                ship(&current,4,4);
                ship(&bytes,4,4);
            }
            if(WORKERS>1)step_end();
#endif
            if(bytes<=0){
                roundtrip(tasks,install_score);
                roundtrip(CLASSES,install_word);
            }
        }
    }
}
static int compose(void){
    target=supply(3,1,&m);
    if(m!=n||n>50000)return 65;
    for(int i=0;i<n;++i){
        if(target[i]>=CLASSES)return 65;
        count[target[i]]++;
    }
    pagesize=pad(n,TASK);
    tasks=pagesize/TASK;
    book=arena(sizeof(Model));
    photograph();

    report("edit");
    votes=arena(tasks*sizeof(Campaign));
    base=arena(pagesize*sizeof(Scores));
    introduce=arena(pagesize*sizeof(Scores));
    withdraw=arena(pagesize*sizeof(Scores));
    total_score=arena(pagesize*sizeof(Ballots));
    edits=arena(pagesize*sizeof(Ballots));
    desk=arena(sizeof *desk);
    desk->syntax=arena(SUBJECTS*WIDTH*sizeof(B));
    desk->proposal=arena(SUBJECTS*WIDTH*sizeof(B));
    team(production);
    translate(1);
#ifdef RECORD
    ship(total_score,n*sizeof(Ballots),5);
#endif
    ship(book,sizeof *book,1);
    return 0;
}
/* By choosing whether to link the trainer, the same object file
 * provides both executables. In particular, we use the very same
 * floating-point calculations to look at images in each. */
int write_book(void){return compose();}
extern int train(void) __attribute__((weak));
static int option(const L* args,const char* name){
    if(*args!=2)return 0;
    const char* s=(void*)args[2];
    while(*s&&*s==*name)++s,++name;
    return *s==*name;
}
int run(const L* stack){
    start();
    pixels=supply(0,3072,&n);
    chosen=arena(PAGES*sizeof *chosen);
    find_words();prepare();
    int scores=option(stack,"scores");
    if(*stack==1||scores){
        if(ask(8,3,0,2)!=sizeof(Model))return 65;
        book=map(sizeof(Model),1,2,3);
        for(int c=0;c<CLASSES;c++)
            if(book->opening[c]>POSSIBLE||book->opening[c]<-POSSIBLE)return 65;
        answer=arena(n);
        if(scores)detail=arena(n*sizeof *detail);

        translate(0);
        each(n,predict);
        ship(answer,n,1);
        if(scores)ship(detail,n*sizeof *detail,4);

        return 0;
    }
    if(train&&option(stack,"fit"))return train();
    return 64;
}
