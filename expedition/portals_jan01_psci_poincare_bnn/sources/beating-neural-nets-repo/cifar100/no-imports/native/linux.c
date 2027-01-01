/* Linux system calls, memory allocation, and worker processes. */
/* Self-contained Linux x86-64 runtime. No compiler, libc or numerical
 * library calls after execve. Compiling the lab tools is optional. */
typedef long L;
typedef unsigned char Byte;
typedef unsigned short B;
#define vec __attribute__((vector_size(64)))
typedef float F vec;
typedef int I vec;
enum { block=32 };
static inline F sum_lanes(F x){
    /* All lanes receive the sum. */
#define SWAP(s) x+=__builtin_shufflevector(x,x,0^s,1^s,2^s,3^s,4^s,5^s,6^s,7^s,8^s,9^s,10^s,11^s,12^s,13^s,14^s,15^s)
    SWAP(8);SWAP(4);SWAP(2);SWAP(1);
#undef SWAP
    return x;
}
static inline F max(F x,F y){return __builtin_ia32_maxps512_mask(x,y,x,65535,4);}
static F maximum(F x){
    F y;
#define GROUP(s) y=__builtin_shufflevector(x,x,0^s,1^s,2^s,3^s,4^s,5^s,6^s,7^s,8^s,9^s,10^s,11^s,12^s,13^s,14^s,15^s);x=max(x,y);
    GROUP(8) GROUP(4) GROUP(2) GROUP(1)
#undef GROUP
    return x;
}
static inline F rsvec(F x){
    F r;__asm__("vrsqrt14ps %1,%0":"=v"(r):"v"(x));return r;
}
static inline F line(float x){return (F){}+x;}
static inline float root(float x){float y;__asm__("vsqrtss %1,%1,%0":"=v"(y):"v"(x));return y;}
static int pad(int x,int k){return (x+k-1)&-k;}
extern int tiles(void);
extern void pack(B* left,B* right,const void* x,int m,int k,int stride);
extern void compare(void* dst,const B* left,const B* right,int m,int n,int k);
asm(".global _start;_start: mov %rsp,%rdi; call run; mov %eax,%edi; mov $60,%eax; syscall");
static inline L ask(L n,L a,L b,L c){
    __asm__ volatile("syscall":"+a"(n):"D"(a),"S"(b),"d"(c):"rcx","r11","memory","cc");
    return n;
}
static inline void quit(int status){ask(60,status,0,0);__builtin_unreachable();}
static void* map(L size,L how,L flags,L fd){
    L addr;
    register L r10 asm("r10")=flags;
    register L r8 asm("r8")=fd;
    register L r9 asm("r9")=0;
    __asm__ volatile("syscall":"=a"(addr):"a"(9),"D"(0),"S"(size),"d"(how),
                    "r"(r10),"r"(r8),"r"(r9):"rcx","r11","memory","cc");
    if(addr<0)quit(111);
    return (void*)addr;
}
static void* arena(L size){return map(size,3,0x21,-1);}
static Byte* supply(int fd,int width,int* n){
    L length=ask(8,fd,0,2);
    if(length<=0||length%width||length/width>60000)quit(65);
    *n=length/width;
    return map(length,1,2,fd);
}
static void ship(const void* bytes,L size,int fd){
    while(size){
        L w=ask(1,fd,(L)bytes,size);
        if(w<=0)quit(74);
        bytes+=w;size-=w;
    }
}
#ifdef TRACE
#define report(s) ship(s "\n",sizeof s,2)
#else
#define report(s) ((void)0)
#endif
#ifndef WORKERS
#define WORKERS 1
#endif
static int *queue;
/* Workers only modify arrays allocated using arena(). Scratch in
 * ordinary C variables is private. Joining after each step also
 * lets us check exit status before using its results. */
static void each(int count,void step(int)){
#if WORKERS==1
    for(int i=0;i<count;++i)step(i);
#else
    *queue=0;
    int left=WORKERS-1;
    for(;left;--left){
        L child=ask(57,0,0,0);
        if(child<0)quit(111);
        if(!child)break;
    }
    if(tiles())quit(69);
    int i;
    while((i=__atomic_fetch_add(queue,1,__ATOMIC_RELAXED))<count)step(i);
    if(left)quit(0);
    for(int k=WORKERS-1;k--;){
        int status;L rc;
        register L other asm("r10")=0;
        __asm__ volatile("syscall":"=a"(rc),"=m"(status):
                        "a"(61),"D"(-1),"S"(&status),"d"(0),"r"(other):
                        "rcx","r11","memory","cc");
        if(rc<0||status)quit(70);
    }
#endif
}
static void start(void){
#if WORKERS>1
    queue=arena(sizeof *queue);
#endif
    if(tiles())quit(69);
}
