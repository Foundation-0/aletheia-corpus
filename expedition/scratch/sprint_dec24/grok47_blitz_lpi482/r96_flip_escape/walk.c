#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>
#include <math.h>
typedef uint64_t U;
typedef struct { unsigned a[3]; } Term;
typedef struct {int i,j,t;} Move;
typedef struct {int r;Term f[100];} State;
int D[3],M[3],N,L,R;
unsigned seed;
static unsigned rnd(void){seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;return seed;}
#define BITS(i,x) for(unsigned _##i=(x),i; _##i && ((i=__builtin_ctz(_##i)),1); _##i&=_##i-1)
static unsigned char S[15625];
static U rows[15625][120] __attribute__((aligned(64)));
static U *P[7500];
static int calc(State *s,int *gap){
 int w=(s->r*L+64)/64;
 memset(P,0,sizeof P);memset(rows,0,N*sizeof rows[0]);
 for(int h=0;h<s->r;h++){
  int col=1+h*L;
  for(int t=0;t<3;t++){
   int b=(t+1)%3,c=(t+2)%3;
   BITS(j,s->f[h].a[b])BITS(k,s->f[h].a[c]){
    U (*p)[120]=rows+j*M[b]+k*M[c];
    for(int i=0;i<D[t];i++) p[i*M[t]][(col+i)/64]|=1ULL<<((col+i)%64);
   }
   col+=D[t];
  }
 }
 int rank=0; *gap=0;
 for(int a=0;a<N;a++){
  U *v=rows[a];v[0]|=(S[a]>>1)&1;
  for(int k=w-1;k>=0;k--){
   while(v[k]){
    int j=64*k+63-__builtin_clzll(v[k]);
    if(!j){*gap=1;goto next;}
    U *p=P[j];if(!p){P[j]=v;rank++;goto next;}
    for(int z=0;z<=k;z++)v[z]^=p[z];
   }
  }
  next:;
 }
 return rank;
}
static int hi,vol,hist[100];
static void upd(Term x,int v){
 BITS(i,x.a[0])BITS(j,x.a[1])BITS(k,x.a[2]){
  int a=i*M[0]+j*M[1]+k,u=S[a];hist[u]--;hist[u+v]++;hi+=(u+v>=8)-(u>=8);S[a]+=v;vol+=v;
 }
}
static int mx(void){int k=99;while(k&&!hist[k])--k;return k;}
static void init(State*s){
 memset(S,0,sizeof S);memset(hist,0,sizeof hist);hi=vol=0;hist[0]=N;
 for(int i=0;i<s->r;i++)upd(s->f[i],1);
}
static void flip(State*s,Move m){
 unsigned *x=s->f[m.i].a,*y=s->f[m.j].a;
 int b=(m.t+1)%3,c=(m.t+2)%3;
 assert(x[m.t]==y[m.t]);upd(s->f[m.i],-1);upd(s->f[m.j],-1);
 x[b]^=y[b];y[c]^=x[c];
 upd(s->f[m.i],1);upd(s->f[m.j],1);
}
static int moves(State*s,Move *a,Move *red){
 int n=0;red->i=-1;
 for(int i=0;i<s->r;i++)for(int j=0;j<i;j++){
  unsigned *x=s->f[i].a,*y=s->f[j].a;
  int l=x[0]==y[0],m=x[1]==y[1],o=x[2]==y[2];
  if(l+m+o==0)continue;
  if(l+m+o>1){*red=(Move){i,j,!l?0:!m?1:2};continue;}
  int t=m+2*o;
  a[n++]=(Move){i,j,t};a[n++]=(Move){j,i,t};
 }
 return n;
}
static void dump(State*s,char *name,int step){
 char path[128];sprintf(path,"%s_%u_%d.in",name,seed,step);FILE *f=fopen(path,"w");
 fprintf(f,"%d %d %d %d\n",s->r,D[0],D[1],D[2]);
 for(int i=0;i<s->r;i++)fprintf(f,"%u %u %u\n",s->f[i].a[0],s->f[i].a[1],s->f[i].a[2]);
 fclose(f);
}
int main(int argc,char**argv){
 State s={0};assert(scanf("%d%d%d%d",&R,D,D+1,D+2)==4);s.r=R;
 L=D[0]+D[1]+D[2];M[2]=1;M[1]=D[2];M[0]=D[1]*D[2];N=M[0]*D[0];
 for(int i=0;i<R;i++)assert(scanf("%u%u%u",s.f[i].a,s.f[i].a+1,s.f[i].a+2)==3);
 init(&s);Move a[30000],red;int gap;
 setbuf(stdout,NULL);
 if(R==63){
  Move path[]={{57,52,2},{59,57,2},{59,58,2},{60,56,2}};
  for(int i=0;i<=4;i++){
   int r=calc(&s,&gap);printf("%d %d %d %d %d\n",i,r,gap,mx(),hi);
   if(i<4)flip(&s,path[i]);
  }dump(&s,"control",4);return 0;
 }
 seed=atoi(argv[1]);int mode=atoi(argv[2]),steps=atoi(argv[3]),K=atoi(argv[4]);
 FILE *changes=fopen(argv[6],"wb");State prev={0};
 FILE *trace=fopen(argv[5],"wb");
 State base=s;int visits[100]={0};int bridges=0,back=0,tries=0,low=99,lohi=N,minrk=9999,maxrk=0,checks=0,extra=0,drop=0;
 int age=0,tab[100]={0};int minvol=999999;
 for(int step=0;step<=steps;step++){
  int n=moves(&s,a,&red);
  int lowered=0;while(red.i>=0){
   int i=red.i,j=red.j,t=red.t;
   s.f[j].a[t]^=s.f[i].a[t];s.f[i]=s.f[--s.r];
   if(!s.f[j].a[t])s.f[j]=s.f[--s.r];
   init(&s);age=0;
   if(s.r<R){lowered=1;R=s.r;drop++;dump(&s,"drop",step);printf("DROP %d %d\n",step,s.r);}
   else if(!memcmp(&s,&base,sizeof(int)+sizeof(Term)*R))back++;else bridges++;
   n=moves(&s,a,&red);
  }
  fputc(s.r,changes);
  for(int i=0;i<s.r;i++)if(i>=prev.r||memcmp(&s.f[i],&prev.f[i],sizeof(Term))){
    fputc(i,changes);fwrite(&s.f[i],sizeof(Term),1,changes);
  }
  fputc(255,changes);prev=s;
  if(s.r<=96){
   int m=mx();
   if(m<low||hi<lohi){printf("best step %d max %d hi %d vol %d\n",step,m,hi,vol);dump(&s,"best",step);}
   if(m<low)low=m;
   if(hi<lohi)lohi=hi;
   if(vol<minvol)minvol=vol;
  }
  visits[s.r]++;
  if(step%K==0||lowered||(!hi&&s.r<=96&&step%20==0)){

   int r=calc(&s,&gap);
   int hdr[]={step,s.r,r,gap,mx(),hi,vol,bridges};
   fwrite(hdr,sizeof hdr,1,trace);fwrite(s.f,sizeof(Term),s.r,trace);
   if(s.r>R)extra++;
   else {checks++;if(r<minrk)minrk=r;if(r>maxrk)maxrk=r;}
   if(!gap){printf("LIFT step %d R %d rk %d\n",step,s.r,r);dump(&s,"lift",step);if(s.r<=96)return 0;}
  }

  if(step==steps)break;
  if(mode>=2&&s.r==R&&step%53==12){
   int i,j,t,b,c;
   do{i=rnd()%R;j=rnd()%R;t=rnd()%3;b=(t+1)%3;c=(t+2)%3;}
   while(i==j||s.f[i].a[t]==s.f[j].a[t]||s.f[i].a[b]==s.f[j].a[b]||s.f[i].a[c]==s.f[j].a[c]);
   if(mode>=4){
    for(int k=0;k<250;k++){
     int u=rnd()%R,v=rnd()%R,w=rnd()%3;if(u==v)continue;
     if(s.f[u].a[(w+1)%3]==s.f[v].a[(w+1)%3]||s.f[u].a[(w+2)%3]==s.f[v].a[(w+2)%3])continue;
     unsigned val=s.f[u].a[w]^s.f[v].a[w];
     for(int h=0;h<R;h++)if(s.f[h].a[w]==val){i=u;j=v;t=w;goto chosen;}
    }
   }
   chosen:base=s;tries++;age=0;
   s.f[R]=s.f[i];s.f[R].a[t]=s.f[j].a[t];s.f[i].a[t]^=s.f[j].a[t];s.r++;
   init(&s);flip(&s,(Move){R,j,t});continue;
  }
  if(s.r>R&&++age>150){s=base;init(&s);continue;}
  if(!n)break;
  Move z=a[rnd()%n];
  if(mode%2==1){
   int best=100000000;
   for(int q=0;q<6;q++){
    Move y=a[rnd()%n]; flip(&s,y);
    int cost=hi*300+vol+20*mx()+(tab[y.i]>step&&tab[y.j]>step?600:0)+(rnd()%((step%300<60)?250:40));
    if(cost<best){best=cost;z=y;}
    flip(&s,y);
   }
  }
  tab[z.i]=tab[z.j]=step+8;flip(&s,z);
 }
 printf("visits94 %d visits95 %d ",visits[94],visits[95]);printf("visits96 %d visits97 %d\n",visits[96],visits[97]);
 printf("steps %d loMax %d loHi %d loVol %d rk %d..%d checked %d extra %d bridges %d back %d attempts %d drops %d\n",steps,low,lohi,minvol,minrk,maxrk,checks,extra,bridges,back,tries,drop);
}
