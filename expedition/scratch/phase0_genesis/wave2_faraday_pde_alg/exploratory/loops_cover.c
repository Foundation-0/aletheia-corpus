#include <stdio.h>
#include <assert.h>
#include <time.h>
#define each(i) for(int i=0;i<6;++i)
#define m(i,j) T[i][j]
int T[6][6],R[6],C[6],P[7][7],width[7],cover[7],tot[6];
int product(int a,int b){
    int mask=0;
    for(int i=a;i;i&=i-1)for(int j=b;j;j&=j-1)mask|=1<<m(__builtin_ctz(i),__builtin_ctz(j));
    return mask;
}
void words(int j,int len){
    for(int x=1;x<6;x++){
        P[j][j+1]=1<<x;
        for(int i=j-1;i>=0;i--){
            int s=0;
            for(int h=i+1;h<=j;h++)s|=product(P[i][h],P[h][j+1]);
            P[i][j+1]=s;
        }
        int w=__builtin_popcount(P[0][j+1]);
        if(width[j+1]<w)width[j+1]=w;
        cover[j+1]+=w==6;
        if(j+1<len)words(j+1,len);
    }
}
void check(void){
    int I=0,J=0,A=0;
    each(x)each(y)each(z)A+=m(m(x,y),z)!=m(x,m(y,z));
    each(x)for(int y=0;y<x;y++)each(z)for(int w=0;w<z;w++)
        if(m(x,z)==m(y,w)&&m(x,w)==m(y,z)){I++;J+=!m(x,z)||!m(x,w);}
    for(int l=1;l<=6;l++)width[l]=cover[l]=0;
    words(0,I==19&&J==5?6:5);
    int k=I==0||I==9||I==27?0:I!=19?1:J==5?(A==44?2:3):(A==44?4:5);
    if(!k){int found=0;for(int p=2;p<=3;p++)for(int a=1;a<(p==2?32:243);a++){
        int f[6]={0},b=a,ok=1;for(int i=1;i<6;i++){f[i]=b%p;b/=p;}
        each(i)each(j)ok&=f[m(i,j)]==(f[i]+f[j])%p;
        found|=ok;}assert(found);}
    const int w5[]={3,6,5,5,6,6},w4[]={0,0,4,3,4,4},c5[]={0,-1,0,0,40,104};
    assert(k?width[5]==w5[k]:width[5]<=3);
    if(k>=2)assert(J==(k<=3?5:7)&&width[4]==w4[k]&&cover[5]==c5[k]);
    if(k==2||k==3)assert(cover[6]==(k==2?508:768));
    tot[k]++;
}
void search(int i,int j){
    if(i==6){check();return;}
    int v=63&~(R[i]|C[j]);
    for(;v;v&=v-1){
        int b=v&-v; R[i]^=b; C[j]^=b; m(i,j)=__builtin_ctz(b);
        search(i+(j==5),j==5?1:j+1);
        R[i]^=b; C[j]^=b;
    }
}
int main(void){
    each(i){m(0,i)=m(i,0)=i;R[i]=C[i]=1<<i;}
    search(1,1);
    int count[]={660,8208,120,60,120,240};
    each(i){assert(tot[i]==count[i]);printf("%d ",tot[i]);}
    printf("CPU %.3f s\n",(double)clock()/CLOCKS_PER_SEC);
}
