// Compile with gcc -O3 -march=native. Exhaustive cycle census and exit test.
#include <stdio.h>
#include <time.h>
static int h[10],t;
static int exit_time(void) {
    int a=0,b=0,l=0;
    while(b<t){int c=a+h[b];a=b;b=c;l++;}
    return l;
}
static int check(int n,int extremal){
    unsigned char seen[40*40]={0};
    int non3=0,peak=0,numpeak=0,bound=12*(t-1);
    for(int i=0;i<n*n;i++)if(!seen[i]){
        int x=i/n,y=i%n,l=0;
        do{
            seen[x*n+y]=1;l++;
            int z=(y<t?x+h[y]:2*n-x-y)%n;
            x=y;y=z;
        }while(x*n+y!=i);
        if(!i && l!=1+3*exit_time())return 1;
        if(l%3){non3++;if(i&&l!=1)return 2;}
        if(l>peak)peak=l;
        numpeak+=l==bound;
    }
    if(non3!=(n%3?1:3))return 3;
    if(peak>bound||numpeak!=extremal)return 4;
    return 0;
}
int main(void){
    clock_t start=clock();
    long maps=0,states=0;
    for(t=3;t<=8;t++)for(int code=0;code<(1<<(2*t));code++){
        int H=0;
        for(int i=0;i<t;i++){
            h[i]=1+((code>>(2*i))&3);
            if(h[i]>H)H=h[i];
        }
        int lo=3*(t-1)+H+1;
        for(int n=lo;n<lo+4;n++){
            int fault=check(n,code==2);
            if(fault){
                printf("failed %d: t=%d n=%d code=%d\n",fault,t,n,code);
                return 1;
            }
            maps++;states+=n*n;
        }
    }
    printf("C: %ld maps, %ld states, %.6f CPU s\n",maps,states,(double)(clock()-start)/CLOCKS_PER_SEC);
}
