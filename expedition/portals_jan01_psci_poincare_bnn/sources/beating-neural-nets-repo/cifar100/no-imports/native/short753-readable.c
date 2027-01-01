#define F(i,n) for(int i=0;i<n;i++)
#define C F(j,100)
enum{N=60000,W=3072};
asm(".globl e;e:call g;r:mov %ecx,%eax;syscall;ret");
int r(int,...);
unsigned char x[N][W],y[N],b[N],o[N];
int d(int q,int i){return i<25?(i%5-2)*(2*q-1)+i/5*32-64:i-25?-1024:1024;}
int p[N][100];
void g(){
 int n=r(3,y,N,0);
 r(0,x,n*W,0);
 int m=n+r(4,x+n,(N-n)*W,0)/W;

 F(t,16384){
 int a[20][100]={};
 F(i,m){
 int s=0,c=512,h=t*36571;
 F(q,2)F(e,16)F(k,16){
 int z=1160+h%3*128+k+e*32;
#define X(d) x[i][z+d]
 int u=X(0)-X(d(q,h%27));
 z+=d(q,h/729%25);
 int v=X(0)-X(d(q,h/27%27));
 if(u<0)u=0;if(v<0)v=0;
 s+=u<v?u:v;c+=u+v;
 }
 int*w=a[b[i]=40*s/c];
 int l=y[i];
 if(i<n)C if(p[i][j]+t/64>=p[i][l])w[j]--,w[l]++;
 }
 F(i,m)C p[i][j]+=a[b[i]][j]>0;
 }

 F(i,m)C if(p[i][j]>p[i][o[i]])o[i]=j;
 r(1,o+n,m-n,1);r(0,0,0,60);
}
