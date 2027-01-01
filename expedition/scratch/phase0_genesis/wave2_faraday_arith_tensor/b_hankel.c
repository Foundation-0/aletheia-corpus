// H_i = [a_i a_{i+1}; a_{i+1} a_{i+2}]. Test sum e_i H_i and sum e_i e_i H_i.
// In dimension two slice rank one iff some one-mode unfolding has rank one.
// Subrank two iff concise and CP rank two (all three or four maps invertible).
#include <stdio.h>
#include <time.h>
static int p,counts[5][5][3][3][5];
static int nz(int v){return p?v%p!=0:v!=0;}
static int h(int a,int b,int c){return nz(a*c-b*b)?2:(nz(a)||nz(b)||nz(c));}
static int split(int a,int b,int c){
    // Two distinct projective zeros of a X^2 + b XY + c Y^2.
    if(p){
        int roots=!nz(a);
        for(int x=0;x<p;x++)roots+=!nz(a*x*x+b*x+c);
        return roots==2;
    }
    int d=b*b-4*a*c;
    for(int x=1;x*x<=d;x++)if(x*x==d)return 1;
    return 0;
}
static void record(int k,int r,int s,int f){
    int q=r?(r==2&&s==2?2:1):0;
    counts[k][r][s][q][r-f]++;
}
static void visit(int a,int b,int c,int d){
    int A=a*c-b*b, B=a*d-b*c, C=b*d-c*c;
    int u=h(a,b,c),v=h(b,c,d);
    int f=(nz(A)||nz(B)||nz(C))?2:!!(u+v);
    // For a concise pencil, two singular directions give rank two.
    // Three symmetric pure matrices span the ambient symmetric plane.
    record(3,f==2?3-split(A,B,C):f,f,f);
    // Crossed flattening of the four-way tensor is block diagonal.
    record(4,u+v,u&&v?f:!!(u+v),u+v);
}
int main(void){
    clock_t start=clock();
    for(int field=0;field<3;field++){
        p=field?field+1:0;
        int lo=p?0:-12,hi=p?p-1:12;
        for(int a=lo;a<=hi;a++)for(int b=lo;b<=hi;b++)
        for(int c=lo;c<=hi;c++)for(int d=lo;d<=hi;d++)visit(a,b,c,d);
        for(int k=3;k<=4;k++)for(int r=0;r<=4;r++)for(int s=0;s<=2;s++)
        for(int q=0;q<=2;q++)for(int g=0;g<=4;g++){
            int *n=&counts[k][r][s][q][g];
            if(*n)printf("char=%d order=%d rank=%d slice=%d subrank=%d gap=%d count=%d\n",p,k,r,s,q,g,*n);
            *n=0;
        }
    }
    fprintf(stderr,"CPU ticks %ld / %ld\n",(long)(clock()-start),(long)CLOCKS_PER_SEC);
}
