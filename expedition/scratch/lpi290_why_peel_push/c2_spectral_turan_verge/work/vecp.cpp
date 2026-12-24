#define PEN 200.0
// maximize sum_{i~j}<xi,xj>_+^2/sum<xi,xj>^2 over x in (R^d)^n per graph file. argv: file d starts omega [onlychi>omega]
#include <bits/stdc++.h>
using namespace std;
static double FG(int n,int d,const int*a,const vector<double>&x,vector<double>&g){double N=0,D=0;static thread_local double A[1024],B[1024];memset(A,0,sizeof(double)*n*d);memset(B,0,sizeof(double)*n*d);
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){double p=0;for(int c=0;c<d;c++)p+=x[i*d+c]*x[j*d+c];double m=i==j?1:2;D+=m*p*p;bool e=(a[i]>>j&1)&&p>0;if(e)N+=2*p*p;bool ng=p<0;if(ng)N-=2*PEN*p*p;
  for(int c=0;c<d;c++){B[i*d+c]+=4*p*x[j*d+c];if(i!=j)B[j*d+c]+=4*p*x[i*d+c];if(e||ng){double q=e?1:-PEN;A[i*d+c]+=q*4*p*x[j*d+c];A[j*d+c]+=q*4*p*x[i*d+c];}}}
 double R=N/D;for(int i=0;i<n*d;i++)g[i]=-(A[i]-R*B[i])/D;return -R;}
static double dot(const vector<double>&a,const vector<double>&b){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s;}
static double lbfgs(int n,int d,const int*a,vector<double>&x,int itmax){int m=n*d;vector<double>g(m),y(m),ng(m),q(m);double f=FG(n,d,a,x,g);deque<vector<double>>S,Y;
 for(int it=0;it<itmax;it++){q=g;int k=S.size();vector<double>al(k);for(int i=k-1;i>=0;i--){al[i]=dot(S[i],q)/dot(S[i],Y[i]);for(int j=0;j<m;j++)q[j]-=al[i]*Y[i][j];}
  double ga=k?dot(S[k-1],Y[k-1])/dot(Y[k-1],Y[k-1]):1;for(auto&z:q)z*=ga;for(int i=0;i<k;i++){double b=dot(Y[i],q)/dot(S[i],Y[i]);for(int j=0;j<m;j++)q[j]+=(al[i]-b)*S[i][j];}
  double sl=-dot(q,g);if(sl>-1e-18){if(k){S.clear();Y.clear();continue;}break;}double t=1,nf;int ls=0;for(;ls<30;ls++,t*=.5){for(int j=0;j<m;j++)y[j]=x[j]-t*q[j];nf=FG(n,d,a,y,ng);if(nf<=f+1e-4*t*sl)break;}
  if(ls==30){if(k){S.clear();Y.clear();continue;}break;}vector<double>s(m),yy(m);for(int j=0;j<m;j++)s[j]=y[j]-x[j],yy[j]=ng[j]-g[j];double df=f-nf;x=y;g=ng;f=nf;if(dot(s,yy)>1e-16){S.push_back(s);Y.push_back(yy);if(S.size()>12)S.pop_front(),Y.pop_front();}
  if(df<1e-15&&it>50)break;}
 return -f;}
static bool colr(int n,const int*a,int k,int i,int*c,int u){if(i==n)return true;for(int q=0;q<min(k,u+1);q++){bool o=true;for(int j=0;j<i;j++)if((a[i]>>j&1)&&c[j]==q)o=false;if(o){c[i]=q;if(colr(n,a,k,i+1,c,max(u,q+1)))return true;}}return false;}
int main(int ac,char**v){int d=atoi(v[2]),T=atoi(v[3]),w=atoi(v[4]),oc=ac>5?atoi(v[5]):0;ifstream f(v[1]);string l;struct R{int n;int a[32];double b=0;vector<double>x;int hit=0;};vector<R>r;int tot=0;
 while(getline(f,l)){istringstream s(l);R q;int m;s>>q.n>>m;for(int i=0;i<q.n;i++)s>>q.a[i];if(!m)continue;tot++;int c[32];if(oc&&colr(q.n,q.a,w,0,c,0))continue;r.push_back(q);}
 atomic<long>ix(0);mutex mu;vector<thread>th;long J=(long)r.size()*T;for(int t=0;t<16;t++)th.emplace_back([&]{for(;;){long i=ix++;if(i>=J)break;R&q=r[i%r.size()];mt19937_64 g(i*7919+13);normal_distribution<double>N;vector<double>x(q.n*d);double bias=(i/r.size())%3;for(int k=0;k<q.n*d;k++)x[k]=N(g)+(k%d==0?bias:0);double z=lbfgs(q.n,d,q.a,x,3000);lock_guard<mutex>G(mu);if(z>q.b+1e-9){q.b=z;q.x=x;q.hit=1;}else if(z>q.b-1e-8)q.hit++;}});for(auto&t:th)t.join();
 sort(r.begin(),r.end(),[](const R&a,const R&b){return a.b>b.b;});double th0=1-1./w;int ex=0;for(auto&q:r)ex+=q.b>th0+1e-7;printf("%s d=%d omega=%d graphs %d tested %zu starts %d exceed %d thr %.9f\n",v[1],d,w,tot,r.size(),T,ex,th0);
 for(size_t i=0;i<r.size()&&i<4;i++){auto&q=r[i];printf(" best %.10f hits %d n=%d adj",q.b,q.hit,q.n);for(int k=0;k<q.n;k++)printf(" %d",q.a[k]);puts("");if(ac>6){printf(" X");for(double z:q.x)printf(" %.12f",z);puts("");}}}
