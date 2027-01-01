/* Compute image similarities, then replay the effect of each vote. */
/* Store one row per image and one column per training image.
 * Pad both dimensions to a multiple of TILE for AMX. */
enum { TILE=256, SAMPLE=TILE/16 };
static int n,m,total,rows,words;
static float *agreement;
static Byte *target;
/* "occupied" is the unpadded length. Test rows are allowed here.
 * When fitting, only the range [0,n) may be used. */
static int occupied;
typedef struct {
    int prompts,weeks,symmetric;
    float add;
    B *left,*right;
    float* out;
} Poll;
static Poll poll;
static F slab[TILE*SAMPLE];

/* Feature blocks are shared by all workers and all comparisons.
 * A worker owns just one output block at a time. */
static void large_dot(int job){
    int r=job/(rows/TILE)*TILE,c=job%(rows/TILE)*TILE;
    if(poll.symmetric&&r<c)return;
    int p=poll.prompts*TILE;
    const L stride=(L)p*TILE;
    for(int k=0;k<poll.weeks;k++){
        const L at=stride*k;
        compare(slab,poll.left+at+r*TILE,poll.right+at+c*TILE,
            TILE,TILE,k?-TILE:TILE);
    }
    for(int i=0;i<TILE;++i){
        F* row=(F*)(poll.out+(L)(r+i)*rows+c);
        for(int j=0;j<SAMPLE;j++)row[j]+=poll.add*slab[i*SAMPLE+j];
    }
    if(poll.symmetric&&r<rows&&r!=c){
        for(int i=0;i<TILE;i++){
            float* row=poll.out+(L)(c+i)*rows+r;
            for(int j=0;j<TILE;j++)row[j]+=poll.add*((float*)slab)[j*TILE+i];
        }
    }
}
static void many(B* a,B* b,float* out,int count,int span,int weeks,float add){
    poll=(Poll){span/TILE,weeks,out==agreement,add,a,b,out};
    each((count/TILE)*(rows/TILE),large_dot);
}
static void reclaim(void* p,L size){
    if(ask(11,(L)p,size,0))quit(111);
}
static B *answers,*transpose;
static float* square_len;

#ifdef VISIT_IMAGES
/* Process one feature type at a time to limit working memory. */
_Static_assert(FEATURE%TILE==0 || FEATURE%16==0,"Whole vectors.");
enum { MEASURES=(FEATURE+TILE-1)/TILE, LIST=MEASURES*SAMPLE };
static F (*replies)[LIST],typical[LIST];
static Byte *photos,*queries;
static void capture(int photo){
    if(photo>=n && photo<rows)return;
    explain(replies[photo],photo<n?photos+3072*photo:queries+3072*(photo-rows));
}
static void average(void){
    __builtin_memset(typical,0,sizeof typical);
    for(int i=0;i<n;i++)for(int j=0;j<LIST;j++)typical[j]+=replies[i][j];
    for(int j=0;j<LIST;j++)typical[j]*=1.f/n;
}
static void center(int group){
    int first=32*group;
    for(int r=first;r<first+32;r++){
        if(r>=occupied||(r>=n&&r<rows))continue;
        F weight={};
        for(int j=0;j<LIST;j++){
            F v=replies[r][j]-typical[j];
            replies[r][j]=v;weight+=v*v;
        }
        square_len[r]+=sum_lanes(weight)[0];
    }
    for(int k=0;k<MEASURES;k++){
        const L to=((L)k*total+first)*TILE;
        pack(answers+to,transpose+to,replies[first]+k*SAMPLE,
            32,TILE,LIST*16);
    }
}
static void illustrate(int inks){
    report("open");
    prepare();
    L bytes=(L)total*sizeof(*replies);
    replies=arena(bytes);
    answers=arena(bytes/2);
    transpose=arena(bytes/2);
    for(material=0;material<inks;material++){
        report("look");
        vocabulary(photos,256);
        each(occupied,capture);
        report("center");
        average();
        each(total/32,center);
        report("compare");
        many(answers,transpose,agreement,total,total,MEASURES,1);
    }
    reclaim(replies,bytes);
    reclaim(answers,bytes/2);
    reclaim(transpose,bytes/2);
}
#endif

/* Normalize using training images only, excluding self-similarity. */
static void apply(int id){
    F s=line(square_len[id]),*v=(F*)(agreement+(L)id*rows);
    for(int i=0;i<words;i++)v[i]*=s*((F*)square_len)[i];
}
static void cosine(void){
    for(int r=0;r<occupied;r++)square_len[r]=1/root(1e-10f+square_len[r]);
    each(occupied,apply);
}
static void spread(int q){
    F v={};
    const float* src=agreement+(L)q*rows;
    for(int i=0;i<n/16;i++)v+=((F*)src)[i]*((F*)src)[i];
    float u=sum_lanes(v)[0];
    for(int i=n&~15;i<n;i++)u+=src[i]*src[i];
    if(q<n)u-=src[q]*src[q];
    square_len[q]=1/root(root(__builtin_fmaxf(u/n,1e-12f)));
}

/* A numerical safeguard learned from running the whole program.
 * In exact arithmetic, ||S^(2^k)||_F^(1/2^k) >= ||S||_2.
 * A single startup vector needn't see a direction at all. */
#ifndef SITES
#define SITES 1024
#endif
#ifndef POWERS
#define POWERS 3
#endif
_Static_assert(SITES >= TILE && !(SITES%TILE), "One or more complete tables.");
enum { HALLS=SITES/TILE };
static int begin;
static F hallmark[SITES][SITES/16];
static B record[SITES*SITES],reading[SITES*SITES];
static F scale_matrix(F* v,int n_elements){
    F a={};
    for(int i=0;i<n_elements;i++)a+=v[i]*v[i];
    a=rsvec(sum_lanes(a)+1e-30f);
    for(int i=0;i<n_elements;i++)v[i]*=a;
    return a;
}
static float precaution(int rounds){
    F v=scale_matrix(&hallmark[0][0],SITES*SITES/16);
    float rest=1;
    if(rounds){
        pack(record,reading,hallmark,SITES,SITES,SITES);
        compare(hallmark,record,reading,SITES,SITES,SITES);
        rest=root(precaution(rounds-1));
    }
    return v[0]*rest;
}
static void slice(int group){
    int row=32*group;
    for(int k=0;k<HALLS;k++){
        const L to=((L)k*total+row)*TILE;
        pack(answers+to,transpose+to,agreement+(L)row*rows+begin+k*TILE,
             32,TILE,rows);
    }
}
static void discount(int times){
    const L bytes=(L)total*SITES*2;
    answers=arena(bytes);transpose=arena(bytes);
    for(int k=0;k<times;k++){
        report("discount");
        begin=(k*SITES%(n-SITES+1))&~15;
        for(int r=0;r<SITES;r++)
            __builtin_memcpy(hallmark[r],agreement+(L)(begin+r)*rows+begin,sizeof(*hallmark));
        float cost=.925f*precaution(POWERS);
        each(total/32,slice);
        many(answers,transpose,agreement,total,total,HALLS,-cost);
    }
    reclaim(answers,bytes);reclaim(transpose,bytes);
}
static void organize(void){
    if(n<SITES||n>50000||m>10000)quit(65);
    rows=pad(n,TILE);
    occupied=rows+m;total=pad(occupied,TILE);
    words=rows/16;
    agreement=arena((L)total*rows*4);
    square_len=arena(total*4);
}

/* Arithmetic for voting. Each lane is a different candidate. */
static inline F limit(F x,F a,F b){return -max(-max(x,a),-b);}
/* exp2 on a bounded interval. [0,0,...]+n is a broadcast. */
__attribute__((noinline))
static F power(F a){
    a=limit(a,line(-100),line(70));
    I i=__builtin_ia32_cvtps2dq512_mask(a,(I){},-1,4);
    F x=.69314718f*(a-__builtin_convertvector(i,F));
    return (F)((i+127)<<23)*
      (1+x*(1+x*(.5f+x*(1.f/6+x*(1.f/24+x*(1.f/120+x*(1.f/720)))))));
}
__attribute__((noinline))
static F bits(F a){
    a=max(a,line(1e-20f));
    I exp0=(((I)a+0x00400000)>>23);
    F v=a*(F)((254-exp0)<<23);
    F x=(v-1)/(v+1),u=x*x;
    return __builtin_convertvector(exp0-127,F)+
        2.88539008f*x*(1+u*(1.f/3+u*(1.f/5+u*(1.f/7+u*(1.f/9)))));
}
static F appeal(F g){return power(2.5f*g/(1+.15f*max(g,-g)));}
/* Evaluate log2(1 + ratio) without subtracting nearly equal numbers. */
static F more(F ratio){
    unsigned short small=__builtin_ia32_cmpps512_mask(ratio,line(.01f),1,65535,4);
    return __builtin_ia32_blendmps_512_mask(bits(1+ratio),
        1.44269504f*ratio*(1-ratio*(.5f-ratio*(1.f/3-ratio*.25f))),small);
}
/* Increase in code length after removing part of the support. */
static F fewer(F part){
    part=limit(part,line(0),line(.999999f));
    return more(part/(1-part));
}

enum { CLASSES=100, LABELS=(CLASSES+15)/16 };
typedef union {F rows[LABELS];float of[LABELS*16];} Opinion;

static int* name;
static float *quiet,*mine;
static Opinion *forward,*prob;
static F* plus;
static Byte* answer;

static F bid(int person,int j){
    F g=((F*)agreement)[(L)person*words+j];
    if(plus)g+=plus[(L)(person-rows)*words+j];
    else if(person/16==j)g[person%16]=-1.e10f;
    F v=appeal(g);
    if(person/16==j)v[person%16]=0;
    return v;
}
static void popularity(int person){
    F volume={};
    int j=0;
    for(;j<n/16;j++)volume+=bid(person,j);
    if(n%16){
        F last=bid(person,j);
        for(int k=0;k<n%16;k++)volume[k]+=last[k];
    }
    quiet[person]=power(-.9f*bits(sum_lanes(volume)))[0];
}
static void propose(int person){
    Opinion p={};
    for(int j=0;j<words;j++){
        F support=bid(person,j)*((F*)quiet)[j];
        for(int k=0;k<16;k++)p.of[name[16*j+k]]+=support[k];
    }
    forward[person]=p;
    if(person<n)mine[person]=p.of[name[person]];
}
/* If a practice answer is hidden, erase that answer's contribution
 * to all its neighbors before asking what they would think of it. */
static F share(int person,int j,F appeal){
    I same=((I*)name)[j]==name[person];
    F without=((F*)mine)[j]-(F)(same & (I)(appeal*quiet[person]));
    return more(appeal*((F*)quiet)[j]/max(line(1.e-7f),without));
}
static void listen(int person){
    Opinion influence={};
    for(int j=0;j<words;j++){
        F s=share(person,j,bid(person,j));
        for(int k=0;k<16;k++)influence.of[name[16*j+k]]+=s[k];
    }
    F highest=line(-1e6f);
    for(int c=CLASSES;c<LABELS*16;c++){
        forward[person].of[c]=0;influence.of[c]=-1.e6f;
    }
    for(int c=0;c<LABELS;c++){
        F a=bits(forward[person].rows[c])+influence.rows[c];
        influence.rows[c]=a;highest=max(highest,a);
    }
    highest=maximum(highest);
    F total={};
    for(int c=0;c<LABELS;c++)
        total+=influence.rows[c]=power(2*(influence.rows[c]-highest));
    for(int c=0;c<LABELS;c++)influence.rows[c]/=sum_lanes(total);
    prob[person]=influence;
}
static void label(int q){
    int id=rows+q;
    propose(id);
    listen(id);
    Opinion *p=&prob[id];
    int c=0;
    for(int j=1;j<CLASSES;j++)if(p->of[j]>p->of[c])c=j;
    answer[q]=c;
}
#ifndef CHALLENGE
#define CHALLENGE 1
#endif
#if CHALLENGE
/* For each training image, measure how removing its vote would have
 * changed the other images' classification losses. Normalize the positive
 * and negative contributions separately. */
static F good[32*51200/16],bad[32*51200/16];
static B spare[32*TILE];
static float* correction;
static void precedent(int bundle){
    for(int i=0;i<32;i++){
        int witness=32*bundle+i,c=name[witness];
        F yes={},no={};
        for(int j=0;j<words;j++){
            F w=bid(witness,j),total[2];
            for(int k=0;k<16;k++){
                total[0][k]=forward[16*j+k].of[c];
                total[1][k]=prob[16*j+k].of[c];
            }
            I* roster=(I*)name;
            F v=w*quiet[witness];
            F f=fewer(v/max(total[0],line(.00000001f)));
            I same=roster[j]==c;
            F other=mine[witness]-(F)(same & (I)(w*((F*)quiet)[j]));
            F d=2*(f+more(v/max(line(1.e-7f),other)));
            F charge=fewer(total[1]*(1-power(-d)));
            F reward=max(d-charge,line(0));
            I exists=roster[j]!=CLASSES;
            int h=i*words+j;
            yes+=good[h]=(F)((I)reward & same & exists);
            no+=bad[h]=(F)((I)charge & ~same & exists);
        }
        yes=line(1)/(1.e-8f+sum_lanes(yes)); no=line(1)/(1.e-8f+sum_lanes(no));
        for(int j=i*words;j<(i+1)*words;j++)good[j]=yes*good[j]-no*bad[j];
    }
    for(int j=0;j<rows/TILE;j++)
        pack(spare,transpose+((L)j*total+32*bundle)*TILE,
             good+j*SAMPLE,32,TILE,rows);
}
static void incidents(int bundle){
    for(int j=0;j<rows/TILE;j++)
        pack(answers+((L)j*total+bundle*32)*TILE,spare,
             agreement+(L)(rows+32*bundle)*rows+j*TILE,32,TILE,rows);
}
static void challenge(void){
    report("challenge");
    const L bytes=(L)total*rows*2;
    answers=arena(bytes);transpose=arena(bytes);
    int pages=total-rows;
    each(rows/32,precedent);
    each(pages/32,incidents);
    correction=arena((L)pages*rows*4);
    many(answers,transpose,correction,pages,total,rows/TILE,1);
    reclaim(answers,bytes);
    reclaim(transpose,bytes);
    plus=(F*)correction;
}
#endif
static void initialize_votes(void){
    quiet=arena(total*4);mine=arena(total*4);name=arena(total*4);
    prob=arena(total*sizeof(Opinion));
    forward=arena(total*sizeof(Opinion));
    answer=arena(m);
    for(int i=0;i<total;i++)name[i]=CLASSES;
}
static void vote(void){
    report("read");
    for(int i=0;i<n;i++)name[i]=target[i];
    each(occupied,popularity);
    each(n,propose);
#if CHALLENGE
    each(n,listen);
    challenge();
#endif
    report("decide");
    each(m,label);
}
