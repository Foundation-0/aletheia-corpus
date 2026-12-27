// Dimensionless nonrelativistic vacuum guiding centres. No energy projection.
// Positions are (R, phi, Z), velocity u = parallel speed / birth speed.
#include <cmath>
#include <algorithm>
#include <array>
using Vec=std::array<double,4>;
constexpr double pi=3.141592653589793;
struct W {
    double w[6],d[6];
    explicit W(double a){
        for(int l=0;l<2;l++){
            double x=l?1-a:a, s=(l?-1.:1.)/120;
            int i=l?0:5, j=l?1:4,k=l?2:3;
            w[i]=x*x*x*x*x/120;
            d[i]=s*5*x*x*x*x;
            w[j]=(1+x*(5+x*(10+x*(10+x*(5-5*x)))))/120;
            d[j]=s*(5+x*(20+x*(30+x*(20-25*x))));
            w[k]=(26+x*(50+x*(20+x*(-20+x*(-20+10*x)))))/120;
            d[k]=s*(50+x*(40+x*(-60+x*(-80+50*x))));
        }
    }
};
struct Grid {
    const Vec* field;
    const double* wall;
    int n,nr,nz;
    double inv,rho;
    inline Vec eval(const Vec &y, double lam, double *diagnostic=nullptr) const {
        double R=y[0],p=y[1],Z=y[2],u=y[3];
        double c=std::cos(2*p), s=std::sin(2*p);
        double t=p*(n/pi);
        t-=n*std::floor(t/n);
        double a=(R-1-.19*c)*inv+nr/2,b=(Z+.16*s)*inv+nz/2;
        int i=(int)t,j=(int)a,k=(int)b;
        if(j<2 || j+3>=nr || k<2 || k+3>=nz || !std::isfinite(a+b+t)){
            if(diagnostic) diagnostic[0]=-1;
            return {1e4,0,0,0};
        }
        W P(t-i),X(a-j),Y(b-k);
        Vec F{};
        double dr=0,dz=0,dp=0,level=0;
        for(int v=0;v<6;++v){
            int pos=(((i+n+v-2)%n)*nr+j-2)*nz+k-2;
            Vec slice{};
            double sr=0,sz=0;
            for(int w=0;w<6;++w,pos+=nz){
                Vec row{};
                double grad=0;
                for(int l=0;l<6;++l){
                    const Vec &g=field[pos+l];
                    for(int z=0;z<4;++z) row[z]+=g[z]*Y.w[l];
                    grad+=g[3]*Y.d[l];
                }
                for(int z=0;z<4;++z) slice[z]+=row[z]*X.w[w];
                sr+=row[3]*X.d[w];
                sz+=grad*X.w[w];
                if(diagnostic){
                    double d=0;
                    for(int l=0;l<6;++l) d+=wall[pos+l]*Y.w[l];
                    level+=P.w[v]*X.w[w]*d;
                }
            }
            for(int z=0;z<4;++z) F[z]+=slice[z]*P.w[v];
            dp+=P.d[v]*slice[3];
            dr+=sr*P.w[v]; dz+=sz*P.w[v];
        }
        dr*=inv; dz*=inv;
        dp=(dp*n/pi+.38*s*dr+.32*c*dz)/R;
        double B=F[3];
        double fac=1/std::sqrt(F[0]*F[0]+F[1]*F[1]+F[2]*F[2]);
        double x=F[0]*fac,yb=F[1]*fac,z=F[2]*fac;
        if(diagnostic){
            diagnostic[0]=B; diagnostic[1]=level;
            diagnostic[2]=dr; diagnostic[3]=dp; diagnostic[4]=dz;
            diagnostic[5]=x; diagnostic[6]=yb; diagnostic[7]=z;
        }
        double v=rho*(u*u/B+.5*lam)/B;
        return {u*x+v*(yb*dz-z*dp),(u*yb+v*(z*dr-x*dz))/R,
                u*z+v*(x*dp-yb*dr),-.5*lam*(x*dr+yb*dp+z*dz)};
    }
};
extern "C" void integrate(const Vec* f,const double* wall,int n,int nr,int nz,double inv,double rho,
                          const double* rk,int count,const Vec* starts,double duration,double step,double* results){
    Grid g{f,wall,n,nr,nz,inv,rho};
    int N=std::max(1,int(std::ceil(duration/step)));
    double dt=duration/N;
    #pragma omp parallel for schedule(dynamic)
    for(int particle=0;particle<count;particle++){
        Vec q=starts[particle],k[12];
        double diag[8]={};
        double *out=results+particle*12;
        g.eval(q,0,diag);
        if(duration==0){
            std::copy(diag,diag+8,out);
            continue;
        }
        double lam=(1-q[3]*q[3])/diag[0],err=0,mu=0,nearest=1e9;
        int it=0,bounces=0;
        for(;it<=N;it++){
            k[0]=g.eval(q,lam,diag);
            if(diag[0]<=0 || !std::isfinite(q[3])) {err=1e10;break;}
            double e=q[3]*q[3]+lam*diag[0]-1;
            err=std::max(err,std::abs(e));
            mu=std::max(mu,std::abs((1-q[3]*q[3])/diag[0]-lam)/lam);
            nearest=std::min(nearest,diag[1]);
            if(diag[1]<=0 || it==N) break;
            for(int j=1;j<=12;j++){
                Vec v=q;
                for(int l=0;l<j;l++){
                    double a=dt*rk[j*12+l];
                    if(a!=0) for(int h=0;h<4;h++) v[h]+=a*k[l][h];
                }
                if(j==12){
                    bounces+=v[3]*q[3]<0;
                    q=v;
                } else k[j]=g.eval(v,lam);
            }
        }
        out[0]=it*dt; out[1]=err; out[2]=mu; out[3]=nearest; out[4]=bounces; out[5]=lam;
        std::copy(q.begin(),q.end(),out+6);
        out[10]=diag[1]<=0;
    }
}
