#include <stdio.h>
#include <time.h>
#include <assert.h>
static int line[]={1,8,15},stride[]={1,4096,4369},pairs[512];
enum { E=0x0660, M=65536 };
static int atom[81],choice[4],hit[M],span[M],dim[17];
static int box(int k){
    int v=1;
    for(int i=0;i<4;i++,k/=3)v=(k%3==1?0:v)|(k%3?v<<(1<<i):0);
    return v;
}
static void visit(int r,int lo,int s,int c){
    if(r<4){
        for(int i=lo;i<81;i++){
            choice[r]=i;
            visit(r+1,i+1,s^atom[i],c^(s&atom[i]));
        }
        return;
    }
    if(s!=E)return;
    int basis[16]={0},n=1,d=0;span[0]=c;
    for(int i=0;i<4;i++)for(int f=1;f<=81;f*=3){
        int a=choice[i],x=f==81?atom[a]:atom[a+(a/f%3?-1:1)*f];
        while(x){
            int j=__builtin_ctz(x);
            if(basis[j]){x^=basis[j];continue;}
            basis[j]=x;d++;
            for(int l=0;l<n;l++)span[l+n]=span[l]^x;
            n*=2;break;
        }
    }
    dim[d]++;int fixed=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        int moves=0;for(int k=0;k<n;k++)moves|=__builtin_parity(span[k]&(line[i]*stride[j]));
        if(!moves)fixed|=1<<(3*i+j);
    }
    assert(__builtin_popcount(fixed)==16-d);
    if(d==14)pairs[fixed]++;
    for(int i=0;i<n;i++)hit[span[i]]=1;
}
int main(void){
    clock_t start=clock();
    for(int i=0;i<81;i++)atom[i]=box(i);
    visit(0,0,0,0);
    int bad[4]={0};for(int a=0;a<512;a++)assert(!pairs[a]||pairs[a]==2);
    for(int x=0;x<M;x++){
        int a=0,b=0,repeat=0;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)
          if(!__builtin_parity(x&(line[i]*stride[j]))){
            repeat|=((a>>i)|(b>>j))&1;a|=1<<i;b|=1<<j;
          }
        if(repeat!=hit[x])return 1;
        if(!repeat)bad[__builtin_popcount(a)]++;
    }
    printf("B: %d+%d decompositions, failures %d %d %d %d, %ld CPU ticks/%ld\n",
      dim[12],dim[14],bad[0],bad[1],bad[2],bad[3],(long)(clock()-start),(long)CLOCKS_PER_SEC);
    return dim[12]!=9||dim[14]!=36||bad[0]!=128||bad[1]!=1152||bad[2]!=2304||bad[3]!=768;
}
