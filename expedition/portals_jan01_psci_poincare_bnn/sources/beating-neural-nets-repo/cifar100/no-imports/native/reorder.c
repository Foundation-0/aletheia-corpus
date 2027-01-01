/* A refactoring that survives having to throw code away.
 *
 * How do we decide which line to put first? Try executing the
 * incomplete program with each option. Rank the answers it proposes.
 * Count the bits needed to correct it (Elias gamma, most likely answer
 * costs one bit; then 3,3,5,5,5,5,7,...). Minimize the total.
 *
 * Use test outcomes from the training stream only. Move *existing*
 * instructions. At full length every single vote is still there.
 * The accumulator never overflows (magnitude <= 12 * number of words)
 * so the whole-program equivalence does not depend on the data.
 */
typedef unsigned long U;
typedef struct {U a,b;} Pair;
typedef short Marks __attribute__((vector_size(64)));
typedef union {Marks panel[4];short at[128];} Table;
#ifndef LENGTH
#define LENGTH 684
#endif
#ifndef GIVE
#define GIVE 2048
#endif
enum { CL=100, MAX=2048, WORD=19 };
static signed char shard[MAX][GIVE],change[MAX][GIVE];
static long reverse[MAX][GIVE];
static Pair mask[MAX],ahead[GIVE][25];
static Table score[GIVE],recipients[MAX];
static Byte label[GIVE],used[MAX];
static int exams,rules;
static U* price;
static Pair all;
/* Let margin be score[rival]-score[correct], with ties broken
 * already. Return the set of rivals still ahead after we give
 * the correct label a head start of d. */
static U safe(Marks margin,Marks d){
    unsigned out;
    __asm__("vpcmpw $6,%2,%1,%%k1;kmovd %%k1,%0":"=r"(out):"v"(margin),"v"(d):"k1");
    return out;
}
static void competitors(int i){
    Table delta=score[i];
    short need=delta.at[label[i]];
    for(int c=0;c<CL;c++)delta.at[c]+=c<label[i];
    for(int k=-12;k<=12;k++){
        Marks barrier=(Marks){}+(short)(need+k);
        U a=safe(delta.panel[0],barrier)|(safe(delta.panel[1],barrier)<<32);
        U b=safe(delta.panel[2],barrier)|(safe(delta.panel[3],barrier)<<32);
        ahead[i][k+12]=(Pair){a&all.a,b&all.b};
    }
}
static void inspect(int r){
    if(used[r])return;
    U bits=0,a=mask[r].a,b=mask[r].b;
    for(int i=0;i<exams;i++){
        Pair h=ahead[i][12],k=ahead[i][shard[r][i]];
        U s=reverse[r][i];
        U u=h.a^((a^s)&(h.a^k.a));
        U v=h.b^((b^s)&(h.b^k.b));
        /* Dropping the 1 and the factor 2 here changes no minimum. */
        bits+=31-__builtin_clz(1+__builtin_popcountl(u)+__builtin_popcountl(v));
    }
    price[r]=bits;
}
static int emits(Pair p,int c){return ((c<64?p.a:p.b)>>(c&63))&1;}
static void admit(void){
    for(int i=0;i<CL;i++){
#ifdef HALF
        if((i%2)!=HALF)continue;
#endif
        if(i<64)all.a|=1UL<<i;else all.b|=1UL<<(i-64);
    }
}
int run(void){
    int n;
    start();
    admit();
    Byte* target=supply(3,1,&n);
    L bytes=ask(8,4,0,2);
    if(bytes>LENGTH+WORD*MAX||bytes<=LENGTH||(bytes-LENGTH)%WORD)return 65;
    rules=(bytes-LENGTH)/WORD;
    Byte* paper=map(bytes,1,2,4);
    const Byte* here=paper+LENGTH;
    if(ask(8,0,0,2)!=(L)n*rules)return 65;
    signed char* notes=map((L)n*rules,1,2,0);
    price=arena(MAX*sizeof *price);
    for(int r=0;r<rules;r++){
        __builtin_memcpy(mask+r,here+WORD*r,13);
        for(int c=0;c<CL;c++)recipients[r].at[c]=emits(mask[r],c);
    }
    for(int i=0;i<n&&exams<GIVE;i++){
        int c=target[i];if(c>=CL)return 65;
        if(!emits(all,c))continue;
        label[exams]=c;
        for(int r=0;r<rules;r++){
            int vote=notes[i*rules+r],here=emits(mask[r],c);
            if(vote>12||vote< -12)return 65;
            reverse[r][exams]=-here;
            change[r][exams]=vote;
            shard[r][exams]=12+(here?vote:-vote);
        }
        competitors(exams++);
    }
    if(!exams)return 65;
    ship(paper,LENGTH,1);
    for(int next=0;next<rules;next++){
        each(rules,inspect);
        int win=-1;
        for(int r=0;r<rules;r++)
            if(!used[r]&&(win<0||price[r]<price[win]))win=r;
        used[win]=1;
        ship(here+WORD*win,WORD,1);
        for(int i=0;i<exams;i++){
            int v=change[win][i];
            if(!v)continue;
            for(int j=0;j<4;j++)score[i].panel[j]+=(short)v*recipients[win].panel[j];
            competitors(i);
        }
    }
    return 0;
}
