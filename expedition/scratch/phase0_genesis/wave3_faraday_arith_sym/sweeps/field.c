// All ordered pairs of distinct reduced small matrices. Poles and zero go to 0.
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct { int a,b,c,d; } Matrix;
static Matrix matrices[144];
static int image[144][200], rejected[144][144], has_four[144][144];
int main(void){
    int n=0, graphs=0, states=0, hits=0;
    for(int a=0;a<=2;a++)for(int b=-2;b<=2;b++)
    for(int c=-2;c<=2;c++)for(int d=-2;d<=2;d++){
        int det=abs(a*d-b*c);
        if((a?a:b?b:c?c:d)>0 && det && det<=2){
            assert(n<144);
            matrices[n++]=(Matrix){a,b,c,d};
        }
    }
    for(int p=5;p<=199;p++){
        int i=2;
        while(i*i<=p && p%i)i++;
        if(i*i<=p)continue;
        int sq[200]={0}, inv[200]={0,1};
        for(i=1;i<p;i++)sq[i*i%p]=1;
        for(i=2;i<p;i++)inv[i]=p-inv[p%i]*(p/i)%p;
        for(i=0;i<n;i++){
            Matrix f=matrices[i];
            for(int x=1;x<p;x++)
                image[i][x]=(f.a*x+f.b+p)*inv[(f.c*x+f.d+3*p)%p]%p;
        }
        for(i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
            int tag[200]={0},depth[200];
            graphs++;states+=p;
            for(int s=0;s<p;s++)if(!tag[s]){
                int x=s,t=0;
                while(!tag[x]){
                    tag[x]=s+1;depth[x]=t++;
                    x=image[sq[x]?i:j][x];
                }
                if(tag[x]==s+1){
                    int k=t-depth[x];
                    has_four[i][j]|=k==4;
                    rejected[i][j]|=k!=1 && k!=4;
                }
            }
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)hits+=has_four[i][j]&&!rejected[i][j];
    printf("A  matrices=%d graphs=%d states=%d period {1,4} hits=%d\n",n,graphs,states,hits);
    assert(graphs==906048 && hits==36 && has_four[28][61] && !rejected[28][61]);
    int x=8;
    for(int i=1;i<=6;i++){ // x -> 2/(1+x) mod 49, staying over 1 mod 7
        int y=0;while(y<49 && y*(1+x)%49!=2)y++;
        assert(y<49 && y%7==1 && (y==8)==(i==6));x=y;
    }
}
