// generic small dense SDP: find x>=0 (LP), X_k psd with sum = b ; objective c on LP vars. Discovery only.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef long double D;typedef vector<D>V;typedef vector<D>M;struct Ent{int i,j;D v;};
static M mul(const M&A,const M&B,int n){M C(n*n,0);for(int i=0;i<n;i++)for(int k=0;k<n;k++){D a=A[i*n+k];if(a!=0)for(int j=0;j<n;j++)C[i*n+j]+=a*B[k*n+j];}return C;}
static bool chol(M&A,int n){for(int j=0;j<n;j++){D d=A[j*n+j];for(int k=0;k<j;k++)d-=A[j*n+k]*A[j*n+k];if(!(d>0))return false;d=sqrtl(d);A[j*n+j]=d;
  #pragma omp parallel for if(n-j>40)
  for(int i=j+1;i<n;i++){D s=A[i*n+j];for(int k=0;k<j;k++)s-=A[i*n+k]*A[j*n+k];A[i*n+j]=s/d;}for(int i=0;i<j;i++)A[i*n+j]=0;}return true;}
static M inv(const M&A,int n){M L=A;chol(L,n);M I(n*n,0);for(int c=0;c<n;c++){V x(n,0);for(int i=c;i<n;i++){D s=i==c;for(int k=c;k<i;k++)s-=L[i*n+k]*x[k];x[i]=s/L[i*n+i];}for(int i=n-1;i>=0;i--){D s=x[i];for(int k=i+1;k<n;k++)s-=L[k*n+i]*x[k];x[i]=s/L[i*n+i];}for(int i=0;i<n;i++)I[i*n+c]=x[i];}return I;}
int main(int argc,char**argv){int m,nl,nb;cin>>m>>nl>>nb;vector<int>sz(nb);for(auto&x:sz)cin>>x;V b(m),c(nl);for(auto&x:b)cin>>x;for(auto&x:c)cin>>x;int ne;cin>>ne;vector<vector<pair<int,D>>>L(m);vector<vector<vector<Ent>>>B(nb,vector<vector<Ent>>(m));for(int e=0;e<ne;e++){int r,k,i,j;D v;cin>>r>>k>>i>>j>>v;if(k<0)L[r].push_back({i,v});else B[k][r].push_back({i,j,v});}
  D mustop=argc>1?atof(argv[1]):1e-6;int maxit=argc>2?atoi(argv[2]):60;D nt=nl;for(int s:sz)nt+=s;V x(nl,1),z(nl,1),y(m,0);vector<M>X(nb),Z(nb);for(int k=0;k<nb;k++){X[k].assign(sz[k]*sz[k],0);for(int i=0;i<sz[k];i++)X[k][i*sz[k]+i]=1;Z[k]=X[k];}
  auto At=[&](const V&y,int k){int n=sz[k];M R(n*n,0);for(int r=0;r<m;r++)for(auto&e:B[k][r]){R[e.i*n+e.j]+=y[r]*e.v/2;R[e.j*n+e.i]+=y[r]*e.v/2;}return R;};D pinf=1,dinf=1,mu=1;
  for(int it=0;it<maxit;it++){V rp=b;for(int r=0;r<m;r++){for(auto&p:L[r])rp[r]-=p.second*x[p.first];for(int k=0;k<nb;k++)for(auto&e:B[k][r])rp[r]-=e.v*X[k][e.i*sz[k]+e.j];}V rl(nl);for(int k=0;k<nl;k++)rl[k]=c[k]-z[k];for(int r=0;r<m;r++)for(auto&p:L[r])rl[p.first]-=y[r]*p.second;vector<M>Rd(nb);for(int k=0;k<nb;k++){Rd[k]=At(y,k);for(size_t i=0;i<Rd[k].size();i++)Rd[k][i]=-Rd[k][i]-Z[k][i];}
    mu=0;for(int k=0;k<nl;k++)mu+=x[k]*z[k];for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mu+=X[k][i]*Z[k][i];mu/=nt;pinf=dinf=0;for(D v:rp)pinf=max(pinf,fabsl(v));for(D v:rl)dinf=max(dinf,fabsl(v));for(auto&R:Rd)for(D v:R)dinf=max(dinf,fabsl(v));D ob=0;for(int k=0;k<nl;k++)ob+=c[k]*x[k];
    if(getenv("VB"))fprintf(stderr,"%d mu %.2Le p %.1Le d %.1Le obj %.8Lf\n",it,mu,pinf,dinf,ob);if(mu<mustop&&pinf<1e-13&&dinf<1e-9)break;
    vector<M>Zi(nb);for(int k=0;k<nb;k++)Zi[k]=inv(Z[k],sz[k]);M S(m*m,0);
    #pragma omp parallel for schedule(dynamic)
    for(int r=0;r<m;r++){V w(nl,0);for(auto&p:L[r])w[p.first]+=p.second*x[p.first]/z[p.first];vector<M>U(nb);for(int k=0;k<nb;k++)if(!B[k][r].empty()){int n=sz[k];M T(n*n,0);for(auto&e:B[k][r]){for(int q=0;q<n;q++){T[e.i*n+q]+=e.v/2*Zi[k][e.j*n+q];T[e.j*n+q]+=e.v/2*Zi[k][e.i*n+q];}}U[k]=mul(X[k],T,n);}
      for(int t=0;t<=r;t++){D s=0;for(auto&p:L[t])s+=p.second*w[p.first];for(int k=0;k<nb;k++)if(!U[k].empty())for(auto&e:B[k][t])s+=e.v*(U[k][e.i*sz[k]+e.j]+U[k][e.j*sz[k]+e.i])/2;S[r*m+t]=s;}}
    for(int i=0;i<m;i++)S[i*m+i]*=1+1e-17L;if(!chol(S,m)){fprintf(stderr,"schur fail it %d mu %Lg pinf %Lg\n",it,mu,pinf);break;}
    vector<M>dX(nb),dZ(nb),cX,cZ;V dx(nl),dz(nl),dy(m),cx(nl,0),cz(nl,0);D ap=1,ad=1;
    for(int ph=0;ph<2;ph++){D sg=0;if(ph){D mm=0;for(int k=0;k<nl;k++)mm+=(x[k]+ap*dx[k])*(z[k]+ad*dz[k]);for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++)mm+=(X[k][i]+ap*dX[k][i])*(Z[k][i]+ad*dZ[k][i]);mm/=nt;sg=min((D)1,powl(max(mm,(D)0)/mu,2));if(min(ap,ad)<.2)sg=max(sg,(D).3);if(mu<mustop)sg=1;cX=dX;cZ=dZ;cx=dx;cz=dz;}
      V rhs=rp,tl(nl);for(int k=0;k<nl;k++)tl[k]=(sg*mu-(ph?cx[k]*cz[k]:0))/z[k]-x[k]-x[k]*rl[k]/z[k];for(int r=0;r<m;r++)for(auto&p:L[r])rhs[r]-=p.second*tl[p.first];vector<M>TT(nb);
      for(int k=0;k<nb;k++){int n=sz[k];M Qm=mul(X[k],Rd[k],n);if(ph){M q=mul(cX[k],cZ[k],n);for(int i=0;i<n*n;i++)Qm[i]+=q[i];}M T=mul(Qm,Zi[k],n);TT[k].resize(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)TT[k][i*n+j]=sg*mu*Zi[k][i*n+j]-X[k][i*n+j]-(T[i*n+j]+T[j*n+i])/2;for(int r=0;r<m;r++)for(auto&e:B[k][r])rhs[r]-=e.v*TT[k][e.i*n+e.j];}
      for(int i=0;i<m;i++){D s=rhs[i];for(int k=0;k<i;k++)s-=S[i*m+k]*dy[k];dy[i]=s/S[i*m+i];}for(int i=m-1;i>=0;i--){D s=dy[i];for(int k=i+1;k<m;k++)s-=S[k*m+i]*dy[k];dy[i]=s/S[i*m+i];}
      dz=rl;for(int r=0;r<m;r++)for(auto&p:L[r])dz[p.first]-=dy[r]*p.second;for(int k=0;k<nl;k++)dx[k]=(sg*mu-(ph?cx[k]*cz[k]:0))/z[k]-x[k]-x[k]*dz[k]/z[k];
      for(int k=0;k<nb;k++){int n=sz[k];M DD=At(dy,k);dZ[k]=Rd[k];for(int i=0;i<n*n;i++)dZ[k][i]-=DD[i];M T=mul(mul(X[k],DD,n),Zi[k],n);dX[k]=TT[k];for(int i=0;i<n;i++)for(int j=0;j<n;j++)dX[k][i*n+j]+=(T[i*n+j]+T[j*n+i])/2;}
      ap=ad=1;for(int k=0;k<nl;k++){if(dx[k]<0)ap=min(ap,-.95L*x[k]/dx[k]);if(dz[k]<0)ad=min(ad,-.95L*z[k]/dz[k]);}auto st=[&](vector<M>&A,vector<M>&E,D a){for(int k=0;k<nb;k++)while(1){M T=A[k];for(size_t i=0;i<T.size();i++)T[i]+=a/.95L*E[k][i];if(chol(T,sz[k]))break;a*=.9;if(a<1e-15)break;}return a;};ap=st(X,dX,ap);ad=st(Z,dZ,ad);}
    for(int k=0;k<nl;k++){x[k]+=ap*dx[k];z[k]+=ad*dz[k];}for(int i=0;i<m;i++)y[i]+=ad*dy[i];for(int k=0;k<nb;k++)for(size_t i=0;i<X[k].size();i++){X[k][i]+=ap*dX[k][i];Z[k][i]+=ad*dZ[k][i];}}
  printf("%.3Le %.3Le %.3Le\n",mu,pinf,dinf);for(D v:x)printf("%.18Le ",v);puts("");for(auto&A:X){for(D v:A)printf("%.18Le ",v);puts("");}
}
