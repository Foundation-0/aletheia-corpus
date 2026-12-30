// Diagnostic only. Different grids, independent long double Fourier synthesis,
// direct odd Legendre recurrence with no polynomials around cells or binning.
#include <immintrin.h>
#include <cmath>
#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <algorithm>
#include <omp.h>
using namespace std;
using Real=long double;
using V=array<Real,3>;
struct Curve {int M; Real f[3][640];};
struct Node {V p, d;};
constexpr int J=1701;
constexpr int width=48;
Real dot(const V&a,const V&b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
vector<Node> sample(const Curve &c,int m,Real offset){
    vector<Node> nodes(m);
    for(int j=0;j<m;j++){
        V x{},v{};
        Real arg=acosl(-1.L)*(j+offset)/m;
        for(int k=1;k<=639;k+=2){
            Real t=cosl(k*arg),s=sinl(k*arg);
            for(int r=0;r<3;r++){
                Real a=c.f[r][k-1],b=c.f[r][k];
                x[r]+=a*t+b*s;
                v[r]+=k*(b*t-a*s);
            }
        }
        Real r=sqrtl(dot(x,x)), p=dot(x,v)/(r*r);
        for(int a=0;a<3;a++){
            nodes[j].p[a]=x[a]/r;
            nodes[j].d[a]=(v[a]-p*x[a])/r;
        }
    }
    return nodes;
}
double alpha[J],beta_odd[J],gamma0[J];
inline void block(const double *x,const double *d,double *out){
    __m512d old[6],cur[6],u[6];
    #pragma GCC unroll 6
    for(int i=0;i<6;i++){
        auto t=_mm512_loadu_pd(x+8*i);
        u[i]=_mm512_fmsub_pd(t,t,_mm512_set1_pd(1.));
        old[i]=_mm512_setzero_pd();
        cur[i]=_mm512_mul_pd(t,_mm512_loadu_pd(d+8*i));
    }
    for(int j=0;j<J;j++){
        __m512d a=_mm512_set1_pd(alpha[j]),b=_mm512_set1_pd(beta_odd[j]),g=_mm512_set1_pd(gamma0[j]);
        __m512d total=_mm512_setzero_pd();
        #pragma GCC unroll 6
        for(int i=0;i<6;i++){
            total=_mm512_add_pd(total,cur[i]);
            __m512d t=_mm512_fmadd_pd(a,u[i],g);
            __m512d nx=_mm512_fmsub_pd(t,cur[i],_mm512_mul_pd(b,old[i]));
            old[i]=cur[i]; cur[i]=nx;
        }
        _mm512_storeu_pd(out+8*j,_mm512_add_pd(total,_mm512_loadu_pd(out+8*j)));
    }
}
int main(){
    ifstream in("numerical_input.txt");
    Curve curves[46][2];
    Real w[46];
    for(int i=0;i<46;i++){
        in>>w[i]; w[i]/=(1LL<<40);
        for(auto &c:curves[i]){
            in>>c.M;
            for(auto &row:c.f) for(auto &a:row) in>>a;
        }
    }
    if(!in) return 3;
    for(int j=0;j<J;j++){
        Real n=2*j+1;
        alpha[j]=(2*n+3)*(2*n+1)/((n+1)*(n+2));
        Real b=(2*n+3)*n*(n-1)/((n+1)*(n+2)*(2*n-1));
        beta_odd[j]=b; gamma0[j]=1+b;
    }
    array<array<Real,J>,46> all{};
    Real c1_again[46]{};
    long long cnt[46]{};
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<46;i++){
        int m=curves[i][0].M+79, n=(curves[i][1].M/width+3)*width;
        cnt[i]=1LL*m*n;
        auto s=sample(curves[i][0],m,3.L/8);
        auto t=sample(curves[i][1],n,5.L/11);
        Real direct=0;
        alignas(64) double partial[J*8]{};
        for(int k=0;k<m;k++){
            for(int r=0;r<n;r+=width){
                alignas(64) double x[width],d[width];
                for(int h=0;h<width;h++){
                    Real z=dot(s[k].p,t[r+h].p),f=dot(s[k].d,t[r+h].d);
                    direct+=z*f;
                    x[h]=z; d[h]=f;
                }
                block(x,d,partial);
            }
            if(k%64==63 || k==m-1){
                for(int j=0;j<J*8;j++){
                    all[i][j/8]+=partial[j];
                    partial[j]=0;
                }
            }
        }
        Real norm=w[i]/cnt[i];
        for(int j=0;j<J;j++){
            Real ell=2*j+1;
            all[i][j]*=norm*(2*ell+1)/(ell*(ell+1));
        }
        c1_again[i]=1.5L*norm*direct;
        #pragma omp critical
        cout<<setprecision(20)<<"pair "<<i<<" "<<m<<" "<<n<<" weighted c1 "<<all[i][0]<<" scalar "<<c1_again[i]<<endl;
    }
    ofstream file("numerical_coefficients.tsv");
    file<<setprecision(24);
    Real check=0,tail=0,peak=0;
    long long products=0;
    for(int i=0;i<46;i++){check+=c1_again[i];products+=cnt[i];}
    for(int j=0;j<J;j++){
        Real sum=0;
        for(auto &a:all) sum+=a[j];
        if(!isfinite(sum)) return 4;
        file<<2*j+1<<'\t'<<sum<<'\n';
        if(j) {tail+=abs(sum);peak=max(peak,abs(sum));}
        else cout<<setprecision(22)<<"c1 "<<sum<<" independent c1 "<<check<<endl;
    }
    cout<<"tail "<<tail<<" max "<<peak<<" products "<<products<<endl;
    return 0;
}
