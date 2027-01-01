#define F(i,n) for(int i=0;i<(n);i++)
#define C F(j,100)
enum{D=64,P=169,N=60000,W=3072};
typedef float V __attribute__((vector_size(4*D)));
asm(".globl e;e:call g;r:mov %ecx,%eax;syscall;ret");
int r(int,...);
unsigned char x[N][W],y[N],o[N];
V h[N][D];
float p[N][100];
float length(V*t,int n){
 V s={};F(i,n)s+=t[i]*t[i];
 float a=1e-8;
 F(i,D)a+=s[i];
 return 1/__builtin_sqrtf(a);
}
void normalize(int n,V*t){
 float m=length(t,n);F(i,n)t[i]*=m;
}
V predict(V x,V*m){
 V s={};
 F(j,D)s+=x[j]*m[j];
 return s;
}
V b[D];
void alike(V*a,int n){
 F(j,D)b[j]=(V){};
 F(i,n)F(j,D)b[j]+=a[i]*a[i][j];
 normalize(D,b);
}
void unique(V*a,int n,int m,int s){
 F(l,s){
  alike(a,n);
  F(i,m)a[i]-=.7f*predict(a[i],b);
 }
}
V sample[P*96+D];
void see(int i,V*u,int flip){
 F(p,P){
    V s={};
    int c=1024+1+32+2*(p%13+32*(p/13));
    F(j,4)F(k,4){
       int at=c+k+32*j;
       F(l,8){
          int d=x[i][at^flip]-x[i][(at+(int[]){-1,1,-32,32,-31,33,-1024,1024}[l])^flip];
          if(l>=6)d/=2;
          s[l+8*(d<0)+16*(k/2+j/2*2)]+=__builtin_abs(d);
       }
    }
    normalize(1,&s);
    u[p]=s;
 }
}
void g(){
 int n=r(3,y,N,0);
 r(0,x,n*W,0);
 int m=n+r(4,x+n,(N-n)*W,0)/W;
 F(i,96)see(i,sample+i*P,0);
 V*w=sample+P*96;
 F(i,D)w[i][i]=1;
 unique(sample,96*P,96*P+D,18);
 F(i,m)F(f,2){
   V u[P];
   see(i,u,31*f);
   F(k,P){
      u[k]=predict(u[k],w);
      normalize(1,u+k);
   }
   unique(u,P,P,4);
   alike(u,P);
   F(k,D)h[i][k]+=b[k];
 }

 F(i,m)C p[i][j]=.01;
 F(t,8192){
    double a[100]={},b[100]={},c[100];
    static float q[N];
    unsigned k=t*2709478717u;
    C c[j]=1;
    F(i,m){
       float v=16*h[i][k%D][k/D%D];
       q[i]=1+.2f*v/(1+__builtin_fabsf(v));
       if(i<n)C a[j]+=p[i][j],b[j]+=p[i][j]*q[i];
    }
    F(i,n){int j=y[i];c[j]*=q[i]*a[j]/b[j];}
    F(i,m){
       float s=0;
       C s+=p[i][j]*=c[j]>1?q[i]/b[j]:1/a[j];
       C p[i][j]/=s;
    }
 }

 F(i,m)C if(p[i][j]>p[i][o[i]])o[i]=j;
 r(1,o+n,m-n,1);r(0,0,0,60);
}
