// Encoded switches use input and output pair index 3*x+y.
#include <assert.h>
#include <stdio.h>
static int R[9],braids,singular,classes,states,extreme;
static int canonical(void){
    for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y)
    for(int flip=0;flip<=1;flip++){
        int p[]={x,y,3-x-y},c[9],d[9];
        for(int i=0;i<9;i++) c[i]=flip?3*p[i%3]+p[i/3]:3*p[i/3]+p[i%3];
        for(int i=0;i<9;i++) d[c[i]]=c[R[i]];
        for(int i=0;i<9;i++)if(R[i]!=d[i]){ if(R[i]>d[i])return 0; break; }
    }
    return 1;
}
static int height(int n){ // full even-odd steps, build functional graph
    static int layer[59049],next[59049],deg[59049],queue[59049],depth[59049];
    int tail=0,h=0; states+=n;
    for(int i=0;i<n;i++){
        layer[i]=deg[i]=depth[i]=0;
        for(int j=1;j<n;j*=9)layer[i]+=j*R[i/j%9];
    }
    for(int i=0;i<n;i++){
        int a=layer[i],b=layer[a/3+a%3*(n/3)];
        next[i]=b*3%n+b/(n/3); deg[next[i]]++;
    }
    for(int i=0;i<n;i++)if(!deg[i])queue[tail++]=i;
    for(int i=0;i<tail;i++){
        int x=queue[i],y=next[x];
        if(depth[y]<=depth[x])depth[y]=depth[x]+1;
        if(h<depth[y])h=depth[y];
        if(!--deg[y])queue[tail++]=y;
    }
    return h;
}
static void scan(int pos,int mask){
    if(pos<9){ for(int i=0;i<9;i++){ R[pos]=i;scan(pos+1,mask|(1<<i)); } return; }
    for(int w=0;w<27;w++){
        int x=w/9,y=w/3%3,z=w%3;
        int s=R[3*x+y],t=R[3*(s%3)+z],v=R[3*(s/3)+t/3];
        int a=R[3*y+z],b=R[3*x+a/3],c=R[3*(b%3)+a%3];
        if(3*v+t%3!=9*(b/3)+c)return;
    }
    braids++; if(mask==511)return;
    singular++; if(!canonical())return;
    classes++; int h=0;
    for(int n=9;n<=59049;n*=9)h=height(n);
    if(h>10){
        extreme++; printf("C  ");
        for(int i=0;i<9;i++)printf("%d",R[i]);
        printf(" rank=%d max steps L=10: %d\n",__builtin_popcount(mask),h);
        assert(h==13);
    }
}
int main(void){
    scan(0,0);
    printf("C  braids=%d nonbijective=%d classes=%d states=%d\n",braids,singular,classes,states);
    assert(braids==5707 && singular==5634 && classes==532 && extreme==2);
}
