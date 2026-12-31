// lrlevel.c -- lrtree.c with the level as a parameter: exact search tree over flags for n-tuples with ML(v) < LA/LB.
// usage: lrlevel n N0 [first last [tlim [sym2 [par [LA LB]]]]]   (default level 1/n; with it the program is lrtree)
// Below, 1/n stands for the level LA/LB.
//
//
// Statement verified by a complete run (see the paper, Section "Five and six speeds: a search tree over flags"):
//   every primitive v in Z^n with nonzero entries of pairwise distinct absolute values, ML(v) < 1/n and |v| > N0
//   is, up to signed coordinate permutations, either a line of a leaf reported as CRIT, or a tuple reported as FOUND.
//
// Method. A node of depth k is a saturated lattice L_k of rank k (rows of H), given through a basis A (n x d, d = n-k)
// of Lambda_k = L_k^perp cap Z^n; T_k = R^d / Z^d via eta -> A eta.  A child is a primitive c in Z^d (up to sign):
// L_{k+1} = L_k + Z h with A^T h = c, and m_{k+1} = c^T G^{-1} c with G = A^T A.
// A ball is a centre eta = Y / 2^SH and a radius rho = r / 2^RS such that  ||(A eta)_j|| - 1/n >= rho * w_j  for all j,
// w_j = |P_{E_k} e_j|;  then the Euclidean ball of radius rho around eta in T_k is alive (f >= 1/n on it).
// All decisions that discard something (dead child, line that meets a ball, radius of a ball) use exact integer arithmetic.
// Floating point is used only to propose ball centres and to choose (unimodular) bases; the enumeration of children is exact.
//
// Pruning rules (Lemmas in the paper), for a near-tight v with a Korkine-Zolotarev flag through the node:
//   (R)  m_{k+1} >= (3/4) m_k.
//   (S)  for a ball (eta, rho) of the node and delta = dist(c.eta, Z)/sqrt(m_{k+1}):
//          rho^2 - delta^2 < C_{d-2} / (3 m_{k+1})      if d >= 3   (C_t = sum_{s<t} (4/3)^s),
//          rho^2 - delta^2 < 0                          if d  = 2   (the child is the circle of v).
//   (N)  leaf (d = 2) with P = covol^2: lines with |v|^2 <= N0^2 are left to the exhaustive search.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <time.h>
typedef long long i64; typedef __int128 i128;
#define MAXN 7
#define MAXB 10
#define MAXF 40
#define SH 40
#define RS 30
static int N; static i64 LA=1, LB=1; static double TH, UU; static i64 N0sq=0; static int SYM2=1;
static const i64 CtN[7]={0,1,7,37,175,781,3367}, CtD[7]={1,1,3,9,27,81,243};   // C_t = CtN/CtD
static i64 cnt_nodes[8], cnt_child[8], cnt_linecand, cnt_linetest, cnt_found, cnt_crit, cnt_unres, cnt_sym2skip, cnt_degenerate, cnt_exact_dead, cnt_ballfail;
static double TLIM=1e18; static int TIMEDOUT=0; static clock_t T0;
typedef struct Node { int d,k; i64 A[MAXN][MAXN], B[MAXN][MAXN], H[MAXN][MAXN], R[MAXN][MAXN];
  i64 G[MAXN][MAXN]; i128 adj[MAXN][MAXN]; i64 P, Pprev; i128 Wn[MAXN]; i64 what[MAXN];
  double Gi[MAXN][MAXN], w[MAXN];
  int nb; i64 Y[MAXB][MAXN]; i64 r[MAXB]; } Node;

static i64 gcdll(i64 a,i64 b){ if(a<0)a=-a; if(b<0)b=-b; while(b){i64 t=a%b;a=b;b=t;} return a; }
static i128 det128(i128 M[MAXN][MAXN],int n){ if(n==0) return 1; if(n==1) return M[0][0]; if(n==2) return M[0][0]*M[1][1]-M[0][1]*M[1][0];
  i128 s=0; for(int c=0;c<n;c++){ if(M[0][c]==0) continue; i128 S[MAXN][MAXN]; for(int i=1;i<n;i++){ int cc=0; for(int j=0;j<n;j++) if(j!=c) S[i-1][cc++]=M[i][j]; } i128 v=M[0][c]*det128(S,n-1); s+=(c&1)?-v:v; } return s; }
static i64 isqrt_ceil(i128 x){ if(x<=0) return 0; double g=sqrt((double)x); i64 s=(i64)g; while((i128)s*s<x) s++; while(s>0&&(i128)(s-1)*(s-1)>=x) s--; return s; }
// exact set-up of G, adj, P, Wn, what and the float copies.  returns 0 for a degenerate node (zero row or two rows equal up to sign)
static int setup(Node*nd){ int d=nd->d;
  for(int r=0;r<N;r++){ int z=1; for(int i=0;i<d;i++) if(nd->A[r][i]) z=0; if(z) return 0; }
  for(int r=0;r<N;r++) for(int s=r+1;s<N;s++){ int eq=1,ng=1; for(int i=0;i<d;i++){ if(nd->A[r][i]!=nd->A[s][i]) eq=0; if(nd->A[r][i]!=-nd->A[s][i]) ng=0; } if(eq||ng) return 0; }
  i128 Gm[MAXN][MAXN]; for(int i=0;i<d;i++) for(int j=0;j<d;j++){ i64 s=0; for(int r=0;r<N;r++) s+=nd->A[r][i]*nd->A[r][j]; nd->G[i][j]=s; Gm[i][j]=s; }
  i128 Pd=det128(Gm,d); nd->P=(i64)Pd; if(Pd<=0||Pd>(((i128)1)<<45)){ fprintf(stderr,"FATAL: determinant out of range\n"); exit(1); }
  for(int i=0;i<d;i++) for(int j=0;j<d;j++){ i128 S[MAXN][MAXN]; int rr=0; for(int a=0;a<d;a++) if(a!=j){ int cc=0; for(int b=0;b<d;b++) if(b!=i) S[rr][cc++]=Gm[a][b]; rr++; } i128 v=det128(S,d-1); nd->adj[i][j]=((i+j)&1)?-v:v; }
  for(int i=0;i<d;i++) for(int j=0;j<d;j++) nd->Gi[i][j]=(double)nd->adj[i][j]/(double)nd->P;
  for(int r=0;r<N;r++){ i128 s=0; for(int i=0;i<d;i++) for(int j=0;j<d;j++) s+=(i128)nd->A[r][i]*nd->adj[i][j]*nd->A[r][j]; nd->Wn[r]=s; if(s<=0||s>(i128)nd->P){ fprintf(stderr,"FATAL: weight out of range\n"); exit(1); }
    nd->w[r]=sqrt((double)s/(double)nd->P);
    // what = least integer with what^2 * P >= Wn * 2^(2 RS)
    i128 num=s<<(2*RS); i128 q=num/nd->P; if(q*nd->P<num) q++; i64 wh=isqrt_ceil(q); if((i128)wh*wh*nd->P<num){ fprintf(stderr,"FATAL: what\n"); exit(1); } nd->what[r]=wh; }
  return 1; }
// exact radius of the largest certified ball centred at Y/2^SH (0 if the centre is not strictly alive)
static i64 exact_radius(Node*nd,const i64*Y){ int d=nd->d; i64 rmin=((i64)1)<<(RS+1); i64 one=((i64)1)<<SH;
  for(int j=0;j<N;j++){ i128 s=0; for(int i=0;i<d;i++) s+=(i128)nd->A[j][i]*Y[i]; i64 fr=(i64)(((s%one)+one)%one); i64 num=fr<one-fr?fr:one-fr; i128 val=(i128)LB*num-(i128)LA*one; if(val<=0) return 0;
    i128 q=(val<<(2*RS-SH))/((i128)LB*nd->what[j]); if(q<rmin) rmin=(i64)q; }
  return rmin; }
static void addball(Node*nd,const double*eta){ int d=nd->d; i64 Y[MAXN]; i64 one=((i64)1)<<SH; for(int i=0;i<d;i++){ double e=eta[i]-floor(eta[i]); i64 y=(i64)llround(e*(double)one); y%=one; if(y<0) y+=one; Y[i]=y; }
  i64 r=exact_radius(nd,Y); if(r<=0){ cnt_ballfail++; return; } if(r>(((i64)1)<<31)){ fprintf(stderr,"FATAL: radius range\n"); exit(1); }
  for(int b=0;b<nd->nb;b++){ int same=1,mir=1; for(int i=0;i<d;i++){ if(nd->Y[b][i]!=Y[i]) same=0; if(((nd->Y[b][i]+Y[i])%one)!=0) mir=0; } if(same||mir) return; }
  if(nd->nb<MAXB){ int b=nd->nb++; memcpy(nd->Y[b],Y,sizeof(Y)); nd->r[b]=r; }
  else { int mn=0; for(int b=1;b<MAXB;b++) if(nd->r[b]<nd->r[mn]) mn=b; if(r>nd->r[mn]){ memcpy(nd->Y[mn],Y,sizeof(Y)); nd->r[mn]=r; } } }
static i64 rmax(Node*nd){ i64 m=0; for(int b=0;b<nd->nb;b++) if(nd->r[b]>m) m=nd->r[b]; return m; }
static double nid(double x){ double f=x-floor(x); return f<0.5?f:1-f; }
static double fmargin(Node*nd,const double*y){ double m=1e9; for(int r=0;r<N;r++){ double s=0; for(int i=0;i<nd->d;i++) s+=(double)nd->A[r][i]*y[i]; double v=(nid(s)-TH)/nd->w[r]; if(v<m)m=v; } return m; }
static int finv(double M[MAXN][MAXN], double Rr[MAXN][MAXN], int n){ double a[MAXN][2*MAXN]; for(int i=0;i<n;i++) for(int j=0;j<n;j++){a[i][j]=M[i][j]; a[i][n+j]=(i==j);} for(int i=0;i<n;i++){ int p=i; for(int r=i+1;r<n;r++) if(fabs(a[r][i])>fabs(a[p][i])) p=r; if(fabs(a[p][i])<1e-13) return 0; if(p!=i) for(int c=0;c<2*n;c++){double t=a[i][c];a[i][c]=a[p][c];a[p][c]=t;} double pv=a[i][i]; for(int c=0;c<2*n;c++) a[i][c]/=pv; for(int r=0;r<n;r++) if(r!=i){ double f=a[r][i]; if(f!=0) for(int c=0;c<2*n;c++) a[r][c]-=f*a[i][c]; } } for(int i=0;i<n;i++) for(int j=0;j<n;j++) Rr[i][j]=a[i][n+j]; return 1; }
static i64 idet(i64 M[MAXN][MAXN],int n){ if(n==0) return 1; if(n==1) return M[0][0]; if(n==2) return M[0][0]*M[1][1]-M[0][1]*M[1][0]; i64 s=0; for(int c=0;c<n;c++){ i64 S[MAXN][MAXN]; for(int i=1;i<n;i++){ int cc=0; for(int j=0;j<n;j++) if(j!=c) S[i-1][cc++]=M[i][j]; } i64 v=M[0][c]*idet(S,n-1); s+=(c&1)?-v:v; } return s; }
// floating-point proposal of ball centres: the cells {x in [1/n,1-1/n]^n : H x = p}, p in Z^k, and their weighted Chebyshev radii
//   t(p) = min( u / w_max , min_F (u S_F - |lambda_F . (p - sigma/2)|) / W_F ),  F over (k-1)-subsets of columns.
static void cells(Node*nd){ int d=nd->d,k=nd->k; if(k==0){ double y[MAXN]; for(int i=0;i<d;i++) y[i]=0.5; addball(nd,y); return; }
  int nF=0; static i64 lam[MAXF][MAXN]; static int Fset[MAXF][MAXN]; static i64 Dd[MAXF][MAXN]; double S[MAXF],W[MAXF];
  int idx[MAXN]; for(int i=0;i<k-1;i++) idx[i]=i;
  while(1){ i64 l[MAXN]; if(k==1) l[0]=1; else for(int i=0;i<k;i++){ i64 M[MAXN][MAXN]; int rr=0; for(int a=0;a<k;a++) if(a!=i){ for(int b=0;b<k-1;b++) M[rr][b]=nd->H[a][idx[b]]; rr++; } i64 v=idet(M,k-1); l[i]=(i&1)?-v:v; }
    int nz=0; for(int i=0;i<k;i++) if(l[i]) nz=1; if(nz){ double s=0,w=0; for(int j=0;j<N;j++){ i64 dd=0; for(int i=0;i<k;i++) dd+=l[i]*nd->H[i][j]; Dd[nF][j]=dd; s+=fabs((double)dd); w+=fabs((double)dd)*nd->w[j]; } S[nF]=s; W[nF]=w; memcpy(lam[nF],l,sizeof(l)); for(int b=0;b<k-1;b++) Fset[nF][b]=idx[b]; nF++; }
    if(k==1) break; int i=k-2; while(i>=0&&idx[i]==N-(k-1)+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<k-1;j++) idx[j]=idx[j-1]+1; }
  double wmax=0; for(int j=0;j<N;j++) if(nd->w[j]>wmax) wmax=nd->w[j]; double tcap=UU/wmax;
  i64 sig[MAXN], l1[MAXN]; for(int i=0;i<k;i++){ sig[i]=0; l1[i]=0; for(int j=0;j<N;j++){ sig[i]+=nd->H[i][j]; l1[i]+=llabs(nd->H[i][j]); } }
  i64 lo[MAXN],hi[MAXN],p[MAXN]; for(int i=0;i<k;i++){ lo[i]=(i64)ceil(sig[i]/2.0-UU*l1[i]-1e-9); hi[i]=(i64)floor(sig[i]/2.0+UU*l1[i]+1e-9); p[i]=lo[i]; }
  double bt[MAXB]; i64 bp[MAXB][MAXN]; int bF[MAXB]; int nbst=0;
  while(1){ int cmp=0; for(int i=0;i<k&&!cmp;i++){ if(2*p[i]<sig[i]) cmp=-1; else if(2*p[i]>sig[i]) cmp=1; }
    if(cmp<=0){ double t=tcap; int fm=-1; for(int f=0;f<nF;f++){ double lr=0; for(int i=0;i<k;i++) lr+=(double)lam[f][i]*((double)p[i]-sig[i]/2.0); double tf=(UU*S[f]-fabs(lr))/W[f]; if(tf<t){t=tf;fm=f;} if(t<=1e-12) break; }
      if(t>1e-12){ if(nbst<MAXB){ bt[nbst]=t; memcpy(bp[nbst],p,sizeof(p)); bF[nbst]=fm; nbst++; } else { int mn=0; for(int b=1;b<MAXB;b++) if(bt[b]<bt[mn]) mn=b; if(t>bt[mn]){ bt[mn]=t; memcpy(bp[mn],p,sizeof(p)); bF[mn]=fm; } } } }
    int i=k-1; while(i>=0&&p[i]==hi[i]){ p[i]=lo[i]; i--; } if(i<0) break; p[i]++; }
  for(int b=0;b<nbst;b++){ int f=bF[b]; double xint[MAXN]; for(int j=0;j<N;j++){ double s=0; for(int i=0;i<k;i++) s+=(double)nd->R[j][i]*bp[b][i]; xint[j]=s; }
    double t=bt[b]; double lr=0; if(f>=0) for(int i=0;i<k;i++) lr+=(double)lam[f][i]*((double)bp[b][i]-sig[i]/2.0);
    int inF[MAXN]={0}; if(f>=0) for(int q=0;q<k-1;q++) inF[Fset[f][q]]=1;
    double M[MAXN][MAXN]; double rhs[MAXN]; for(int i=0;i<d;i++){ rhs[i]=0; for(int j=0;j<d;j++) M[i][j]=0; }
    for(int j=0;j<N;j++){ double wt,target; if(f>=0&&fabs(lr)>1e-12&&!inF[j]&&Dd[f][j]!=0){ int eps=((Dd[f][j]>0)==(lr>0))?1:-1; wt=1e6; target=(eps>0?1-TH-t*nd->w[j]:TH+t*nd->w[j])-xint[j]; } else { wt=1; target=0.5-xint[j]; }
      for(int i=0;i<d;i++){ rhs[i]+=wt*nd->A[j][i]*target; for(int i2=0;i2<d;i2++) M[i][i2]+=wt*(double)nd->A[j][i]*nd->A[j][i2]; } }
    double Mi[MAXN][MAXN]; double eta[MAXN]; if(!finv(M,Mi,d)) continue; for(int i=0;i<d;i++){ double s2=0; for(int i2=0;i2<d;i2++) s2+=Mi[i][i2]*rhs[i2]; eta[i]=s2; }
    double tt=t*(1-1e-5); for(int it=0;it<300;it++){ double worst=1e-13; int wj=-1; double wv=0; for(int j=0;j<N;j++){ double a=0; for(int i=0;i<d;i++) a+=(double)nd->A[j][i]*eta[i]; double lo2=TH+tt*nd->w[j]-xint[j], hi2=1-TH-tt*nd->w[j]-xint[j]; if(lo2-a>worst){ worst=lo2-a; wj=j; wv=lo2-a; } if(a-hi2>worst){ worst=a-hi2; wj=j; wv=-(a-hi2); } }
      if(wj<0) break; double ga[MAXN]; double w2=nd->w[wj]*nd->w[wj]; for(int i=0;i<d;i++){ double s2=0; for(int i2=0;i2<d;i2++) s2+=nd->Gi[i][i2]*nd->A[wj][i2]; ga[i]=s2; } for(int i=0;i<d;i++) eta[i]+=wv*ga[i]/w2; }
    if(fmargin(nd,eta)>0) addball(nd,eta); } }
// unimodular completion: c primitive in Z^d. K: d x (d-1) with c.K = 0 ; u with c.u = 1 ; J: (d-1) x d with J K = I, J u = 0
static void completion(const i64*c,int d,i64 K[MAXN][MAXN],i64 J[MAXN][MAXN],i64*u){ i64 U[MAXN][MAXN],V[MAXN][MAXN],g[MAXN]; for(int i=0;i<d;i++){ g[i]=c[i]; for(int j=0;j<d;j++){U[i][j]=(i==j);V[i][j]=(i==j);} }
  while(1){ int p=-1,cntnz=0; for(int i=0;i<d;i++) if(g[i]!=0){ cntnz++; if(p<0||llabs(g[i])<llabs(g[p])) p=i; } if(cntnz<=1) break; for(int q=0;q<d;q++) if(q!=p&&g[q]!=0){ i64 kk=g[q]/g[p]; if(kk!=0){ g[q]-=kk*g[p]; for(int r=0;r<d;r++) U[r][q]-=kk*U[r][p]; for(int r=0;r<d;r++) V[p][r]+=kk*V[q][r]; } } }
  int p=-1; for(int i=0;i<d;i++) if(g[i]!=0) p=i; if(g[p]<0){ for(int r=0;r<d;r++){U[r][p]=-U[r][p]; V[p][r]=-V[p][r];} }
  if(p!=d-1){ for(int r=0;r<d;r++){ i64 t=U[r][p];U[r][p]=U[r][d-1];U[r][d-1]=t; } for(int r=0;r<d;r++){ i64 t=V[p][r];V[p][r]=V[d-1][r];V[d-1][r]=t; } }
  for(int i=0;i<d;i++){ for(int j=0;j<d-1;j++) K[i][j]=U[i][j]; u[i]=U[i][d-1]; } for(int i=0;i<d-1;i++) for(int j=0;j<d;j++) J[i][j]=V[i][j]; }
static void reduceK(Node*par,i64 K[MAXN][MAXN],i64 J[MAXN][MAXN],int d,int d1){ if(d1<2) return; for(int iter=0;iter<1000;iter++){ double Gp[MAXN][MAXN]; for(int i=0;i<d1;i++) for(int j=0;j<d1;j++){ double s=0; for(int a=0;a<d;a++) for(int b=0;b<d;b++) s+=(double)K[a][i]*par->G[a][b]*K[b][j]; Gp[i][j]=s; }
    int changed=0; for(int i=0;i<d1&&!changed;i++) for(int j=0;j<d1&&!changed;j++) if(i!=j){ double q=floor(Gp[i][j]/Gp[j][j]+0.5); if(q!=0){ double newn=Gp[i][i]-2*q*Gp[i][j]+q*q*Gp[j][j]; if(newn<Gp[i][i]-1e-9){ i64 kk=(i64)q; for(int a=0;a<d;a++) K[a][i]-=kk*K[a][j]; for(int a=0;a<d;a++) J[j][a]+=kk*J[i][a]; changed=1; } } }
    if(!changed) break; } }
// exact test ML(v) < 1/N by the corner lemma
static int near_tight(const i64*v){ for(int a=0;a<N;a++) for(int b=a;b<N;b++){ i64 q=v[a]+v[b]; for(i64 m=1;m<q;m++){ int ok=1; for(int i=0;i<N&&ok;i++){ i64 r=(i64)(((i128)(v[i]%q)*m)%q); if(q-r<r) r=q-r; if((i128)r*LB<(i128)LA*q) ok=0; } if(ok) return 0; } } return 1; }
static int quick_ok(const i64*v){ for(int q=2;q<=60;q++) for(int a=1;2*a<=q;a++){ int ok=1; for(int i=0;i<N&&ok;i++){ i64 r=(v[i]%q)*a%q; if(q-r<r) r=q-r; if((i128)r*LB<(i128)LA*q) ok=0; } if(ok) return 1; } return 0; }
// ---- signed permutations and canonical forms (row Hermite normal form of a k x N integer matrix) ----
static void hnf(i64 M[MAXN][MAXN],int k){ int row=0; for(int col=0;col<N&&row<k;col++){ while(1){ int p=-1; for(int i=row;i<k;i++) if(M[i][col]!=0&&(p<0||llabs(M[i][col])<llabs(M[p][col]))) p=i; if(p<0) break; if(p!=row) for(int j=0;j<N;j++){ i64 t=M[row][j];M[row][j]=M[p][j];M[p][j]=t; } int done=1; for(int i=row+1;i<k;i++) if(M[i][col]!=0){ i64 q=M[i][col]/M[row][col]; for(int j=0;j<N;j++) M[i][j]-=q*M[row][j]; if(M[i][col]!=0) done=0; } if(done) break; }
    if(M[row][col]==0) continue; if(M[row][col]<0) for(int j=0;j<N;j++) M[row][j]=-M[row][j]; for(int i=0;i<row;i++){ i64 q=M[i][col]/M[row][col]; if(M[i][col]-q*M[row][col]<0) q--; if(q) for(int j=0;j<N;j++) M[i][j]-=q*M[row][j]; } row++; } }
static int ngrp=0; static signed char (*grp)[MAXN]=NULL;   // g[j] = +-(1+source index): (g x)_j = sign * x_src
static void build_group(void){ int perm[MAXN]; for(int i=0;i<N;i++) perm[i]=i; int nperm=1; for(int i=2;i<=N;i++) nperm*=i; grp=malloc(sizeof(*grp)*(size_t)nperm*(1<<N)); ngrp=0;
  while(1){ for(int sg=0;sg<(1<<N);sg++){ for(int j=0;j<N;j++) grp[ngrp][j]=(signed char)(((sg>>j)&1)?-(perm[j]+1):(perm[j]+1)); ngrp++; }
    int i=N-2; while(i>=0&&perm[i]>perm[i+1]) i--; if(i<0) break; int j=N-1; while(perm[j]<perm[i]) j--; int t=perm[i];perm[i]=perm[j];perm[j]=t; for(int a=i+1,b=N-1;a<b;a++,b--){ t=perm[a];perm[a]=perm[b];perm[b]=t; } } }
static void apply(const signed char*g,const i64*x,i64*y){ for(int j=0;j<N;j++){ int s=g[j]; y[j]=s>0?x[s-1]:-x[-s-1]; } }
static int nstab=0; static int *stab=NULL;
static void build_stab(const i64*h1){ if(!stab) stab=malloc(sizeof(int)*(size_t)ngrp); nstab=0; for(int g=0;g<ngrp;g++){ i64 y[MAXN]; apply(grp[g],h1,y); int eq=1,ng=1; for(int j=0;j<N;j++){ if(y[j]!=h1[j]) eq=0; if(y[j]!=-h1[j]) ng=0; } if(eq||ng) stab[nstab++]=g; } }
static int cmpM(i64 X[MAXN][MAXN],i64 Yy[MAXN][MAXN],int k){ for(int i=0;i<k;i++) for(int j=0;j<N;j++){ if(X[i][j]<Yy[i][j]) return -1; if(X[i][j]>Yy[i][j]) return 1; } return 0; }
// is the rank-2 lattice spanned by the rows of H (2 x N) the lexicographically least in its orbit under the stabiliser?
static int canonical2(i64 H[MAXN][MAXN]){ i64 base[MAXN][MAXN]; memcpy(base,H,sizeof(base)); hnf(base,2); for(int s=0;s<nstab;s++){ i64 M[MAXN][MAXN]; apply(grp[stab[s]],H[0],M[0]); apply(grp[stab[s]],H[1],M[1]); hnf(M,2); if(cmpM(M,base,2)<0) return 0; } return 1; }
// canonical form of a rank-2 lattice of Z^N (rows) under the full group
static void canon_full(i64 rows[MAXN][MAXN],i64 out[MAXN][MAXN]){ int first=1; for(int g=0;g<ngrp;g++){ i64 M[MAXN][MAXN]; apply(grp[g],rows[0],M[0]); apply(grp[g],rows[1],M[1]); hnf(M,2); if(first||cmpM(M,out,2)<0){ memcpy(out,M,sizeof(M)); first=0; } } }
#define CACHE 8192
static int ncache=0; static i64 cache_key[CACHE][2][MAXN], cache_val[CACHE][2][MAXN];
static int ncritknown=0; static i64 critknown[8][MAXN][MAXN]; static const char*critname[8];
static void add_crit(const char*name,const i64*a,const i64*b){ i64 rows[MAXN][MAXN]; memset(rows,0,sizeof(rows)); for(int j=0;j<N;j++){ rows[0][j]=a[j]; rows[1][j]=b[j]; } canon_full(rows,critknown[ncritknown]); critname[ncritknown]=name; ncritknown++; }

static void visit(Node*nd,int depth);
static void report_found(const i64*v);
static int build_child(Node*nd,const i64*c,Node*ch){ int d=nd->d; memset(ch,0,sizeof(Node)); ch->d=d-1; ch->k=nd->k+1; i64 K[MAXN][MAXN],J[MAXN][MAXN],u[MAXN]; completion(c,d,K,J,u); reduceK(nd,K,J,d,d-1);
  for(int r=0;r<N;r++) for(int j=0;j<d-1;j++){ i64 s=0; for(int a=0;a<d;a++) s+=nd->A[r][a]*K[a][j]; ch->A[r][j]=s; }
  for(int i=0;i<d-1;i++) for(int j=0;j<N;j++){ i64 s=0; for(int a=0;a<d;a++) s+=J[i][a]*nd->B[a][j]; ch->B[i][j]=s; }
  for(int i=0;i<nd->k;i++) for(int j=0;j<N;j++) ch->H[i][j]=nd->H[i][j]; for(int j=0;j<N;j++){ i64 s=0; for(int a=0;a<d;a++) s+=c[a]*nd->B[a][j]; ch->H[nd->k][j]=s; }
  for(int j=0;j<N;j++){ for(int i=0;i<nd->k;i++) ch->R[j][i]=nd->R[j][i]; i64 s=0; for(int a=0;a<d;a++) s+=nd->A[j][a]*u[a]; ch->R[j][nd->k]=s; }
  for(int it=0;it<3;it++) for(int i=0;i<nd->k;i++){ double num=0,den=0; for(int j=0;j<N;j++){ num+=(double)ch->H[nd->k][j]*ch->H[i][j]; den+=(double)ch->H[i][j]*ch->H[i][j]; } i64 q=(i64)floor(num/den+0.5); if(q){ for(int j=0;j<N;j++) ch->H[nd->k][j]-=q*ch->H[i][j]; for(int j=0;j<N;j++) ch->R[j][i]+=q*ch->R[j][nd->k]; } }
  { int d1=d-1,k1=nd->k+1; const i64 LIM=((i64)1)<<31; for(int i=0;i<d1;i++) for(int j=0;j<d1;j++){ i128 s=0; for(int r=0;r<N;r++) s+=(i128)ch->B[i][r]*ch->A[r][j]; if(s!=(i==j)){ fprintf(stderr,"FATAL: BA != I\n"); exit(1); } }
    for(int i=0;i<k1;i++) for(int j=0;j<d1;j++){ i128 s=0; for(int r=0;r<N;r++) s+=(i128)ch->H[i][r]*ch->A[r][j]; if(s!=0){ fprintf(stderr,"FATAL: HA != 0\n"); exit(1); } }
    for(int i=0;i<k1;i++) for(int j=0;j<k1;j++){ i128 s=0; for(int r=0;r<N;r++) s+=(i128)ch->H[i][r]*ch->R[r][j]; if(s!=(i==j)){ fprintf(stderr,"FATAL: HR != I\n"); exit(1); } }
    for(int r=0;r<N;r++){ for(int j=0;j<d1;j++) if(llabs(ch->A[r][j])>=LIM||llabs(ch->B[j][r])>=LIM){ fprintf(stderr,"FATAL: entry too large\n"); exit(1); } for(int i=0;i<k1;i++) if(llabs(ch->H[i][r])>=LIM||llabs(ch->R[r][i])>=LIM){ fprintf(stderr,"FATAL: entry too large\n"); exit(1); } } }
  ch->Pprev=nd->P; ch->nb=0; return setup(ch); }
static void report_found(const i64*v){ cnt_found++; i64 s[MAXN]; memcpy(s,v,sizeof(i64)*MAXN); for(int a=0;a<N;a++) for(int b=a+1;b<N;b++) if(s[b]<s[a]){i64 t2=s[a];s[a]=s[b];s[b]=t2;} printf("FOUND"); for(int a=0;a<N;a++) printf(" %lld",s[a]); printf("\n"); fflush(stdout); }
// one candidate child c (primitive, up to sign) of nd: exact rules (R), (S), then the child node
static void process_child(Node*nd,const i64*c,int depth){ int d=nd->d; i64 one=((i64)1)<<SH; i128 P=nd->P;
    int kk=d-1; while(kk>=0&&c[kk]==0) kk--; if(kk<0||c[kk]<0) return; i64 g=0; for(int k2=0;k2<d;k2++) g=gcdll(g,c[k2]); if(g!=1) return;
    i128 Mc=0; for(int a=0;a<d;a++) for(int b=0;b<d;b++) Mc+=(i128)c[a]*nd->adj[a][b]*c[b];      // m = Mc / P exactly
    if(Mc<=0||Mc>(((i128)1)<<45)){ fprintf(stderr,"FATAL: Mc out of range\n"); exit(1); }
    if(nd->Pprev>0 && (i128)4*Mc*nd->Pprev < (i128)3*P*P) return;                               // rule (R)
    cnt_child[depth]++; if((cnt_child[depth]&4095)==0 && (double)(clock()-T0)/CLOCKS_PER_SEC>TLIM) TIMEDOUT=1; if(TIMEDOUT) return;
    // exact inherited data for every ball: val_b = r^2 Mc - Dup^2 P   (rho'^2 = val / (2^(2RS) Mc))
    i128 val[MAXB]; i128 best=0; for(int b=0;b<nd->nb;b++){ i128 s=0; for(int a=0;a<d;a++) s+=(i128)c[a]*nd->Y[b][a]; i64 fr=(i64)(((s%one)+one)%one); i64 D=fr<one-fr?fr:one-fr; i64 Dup=(D+(((i64)1)<<(SH-RS))-1)>>(SH-RS); val[b]=(i128)nd->r[b]*nd->r[b]*Mc-(i128)Dup*Dup*P; if(val[b]>best) best=val[b]; }
    if(d==2){ cnt_linecand++; if(Mc<=(i128)N0sq) return;                                         // rule (N)
      int hit=0; for(int b=0;b<nd->nb;b++) if(val[b]>=0){ hit=1; break; } if(hit) return;            // rule (S), d = 2
      cnt_linetest++; i64 v[MAXN]; int bad=0; for(int r=0;r<N;r++){ v[r]=llabs(nd->A[r][0]*c[1]-nd->A[r][1]*c[0]); if(v[r]==0) bad=1; } for(int a=0;a<N&&!bad;a++) for(int b=a+1;b<N;b++) if(v[a]==v[b]) bad=1; if(bad) return;
      if(quick_ok(v)) return; if(near_tight(v)) report_found(v); return; }
    // rule (S), d >= 3 : dead if rho'^2 >= need
    int dead=0;
    if(d-1>=3){ if((i128)3*CtD[d-2]*best >= (i128)CtN[d-2]*P*(((i128)1)<<(2*RS))) dead=1; }
    else { if((i128)3*best >= P*(((i128)1)<<(2*RS))) dead=1; else if(N0sq>0 && best>0){ i128 lhs=best/Mc; i128 rhs=((Mc<<(2*RS))+(i128)4*N0sq-1)/((i128)4*N0sq); if(lhs>=rhs) dead=1; } }
    if(dead){ cnt_exact_dead++; return; }
    Node ch; if(!build_child(nd,c,&ch)){ cnt_degenerate++; return; }
    if(ch.P!=(i64)Mc){ fprintf(stderr,"FATAL: determinant mismatch %lld %lld\n",ch.P,(i64)Mc); exit(1); }
    if(depth==1 && SYM2 && !canonical2(ch.H)){ cnt_sym2skip++; return; }
    // proposals: projections of the parent's balls, and the cells of the child
    double gic[MAXN]; for(int a=0;a<d;a++){ double s=0; for(int b=0;b<d;b++) s+=nd->Gi[a][b]*(double)c[a==a?b:b]; gic[a]=s; }
    double mf=(double)Mc/(double)P;
    for(int b=0;b<nd->nb;b++) if(val[b]>0){ double yp[MAXN],x[MAXN],e[MAXN]; double s=0; for(int a=0;a<d;a++) s+=(double)c[a]*((double)nd->Y[b][a]/(double)one); double dl=s-floor(s+0.5); for(int a=0;a<d;a++) yp[a]=(double)nd->Y[b][a]/(double)one-dl*gic[a]/mf; for(int j=0;j<N;j++){ double s2=0; for(int a=0;a<d;a++) s2+=(double)nd->A[j][a]*yp[a]; x[j]=s2; } for(int i2=0;i2<d-1;i2++){ double s2=0; for(int j=0;j<N;j++) s2+=(double)ch.B[i2][j]*x[j]; e[i2]=s2-floor(s2); } addball(&ch,e); }
    cells(&ch);
    visit(&ch,depth+1);
  }
// exact enumeration of all c in Z^d with  c^T G^{-1} c < C_{d-1} 2^(2RS) / (4 rmax^2)  (every child that is not dead by rule (S) is among them).
// With G_[i] the leading i x i block of G, Q_i(c_1..c_i) = c^T G_[i]^{-1} c is the minimum of Q over the remaining real coordinates,
// so Q_1 <= Q_2 <= ... <= Q_d = Q and the nested test  KA * (c^T adj(G_[i]) c) < KB * det(G_[i])  is exact and loses nothing.
static i128 eKA,eKB; static i128 eadj[MAXN+1][MAXN][MAXN]; static i128 eDel[MAXN+1];
static void enum_rec(Node*nd,int depth,int lev,i64*c,i128 (*adjL)[MAXN][MAXN],const i128*Del,i128 KA,i128 KB){ int d=nd->d; int bs=lev+1;
  i128 alpha=adjL[bs][lev][lev], beta=0, gamma=0; for(int j=0;j<lev;j++) beta+=adjL[bs][lev][j]*c[j]; for(int j=0;j<lev;j++) for(int l=0;l<lev;l++) gamma+=adjL[bs][j][l]*c[j]*c[l];
  if(alpha<=0){ fprintf(stderr,"FATAL: enumeration form\n"); exit(1); }
  i128 T=KB*Del[bs];
  i128 x0=(-beta)/alpha; if(x0*alpha>-beta) x0--;                                   // floor(-beta/alpha)
  #define QOK(x) (KA*(alpha*(x)*(x)+2*beta*(x)+gamma) < T)
  for(i128 x=x0; QOK(x); x--){ if(x<-(((i128)1)<<40)){ fprintf(stderr,"FATAL: enumeration range\n"); exit(1); } c[lev]=(i64)x; if(lev==d-1) process_child(nd,c,depth); else enum_rec(nd,depth,lev+1,c,adjL,Del,KA,KB); if(TIMEDOUT) return; }
  for(i128 x=x0+1; QOK(x); x++){ if(x>(((i128)1)<<40)){ fprintf(stderr,"FATAL: enumeration range\n"); exit(1); } c[lev]=(i64)x; if(lev==d-1) process_child(nd,c,depth); else enum_rec(nd,depth,lev+1,c,adjL,Del,KA,KB); if(TIMEDOUT) return; }
  #undef QOK
}
static void enumc(Node*nd,int depth){ int d=nd->d; i64 rm=rmax(nd); if(rm<=0){ fprintf(stderr,"FATAL: enumc without ball\n"); exit(1); }
  i128 KA=(i128)4*rm*rm*CtD[d-1], KB=((i128)CtN[d-1])<<(2*RS);
  i128 adjL[MAXN+1][MAXN][MAXN]; i128 Del[MAXN+1];
  for(int bs=1;bs<=d;bs++){ i128 Gm[MAXN][MAXN]; for(int i=0;i<bs;i++) for(int j=0;j<bs;j++) Gm[i][j]=nd->G[i][j]; Del[bs]=det128(Gm,bs);
    if(Del[bs]<=0||Del[bs]>(((i128)1)<<45)){ fprintf(stderr,"FATAL: leading minor out of range\n"); exit(1); }
    for(int i=0;i<bs;i++) for(int j=0;j<bs;j++){ i128 S[MAXN][MAXN]; int rr=0; for(int a=0;a<bs;a++) if(a!=j){ int cc=0; for(int b=0;b<bs;b++) if(b!=i) S[rr][cc++]=Gm[a][b]; rr++; } i128 v=det128(S,bs-1); adjL[bs][i][j]=((i+j)&1)?-v:v; } }
  if(Del[d]!=(i128)nd->P){ fprintf(stderr,"FATAL: minor mismatch\n"); exit(1); }
  for(int i=0;i<d;i++) for(int j=0;j<d;j++) if(adjL[d][i][j]!=nd->adj[i][j]){ fprintf(stderr,"FATAL: adjugate mismatch\n"); exit(1); }
  i64 c[MAXN]; for(int i=0;i<MAXN;i++) c[i]=0; enum_rec(nd,depth,0,c,adjL,Del,KA,KB); }
static void visit(Node*nd,int depth){ int d=nd->d; i64 rm=rmax(nd); i128 P=nd->P;
  if(d==2){ if(rm<=0){ // no certified ball: must be a known critical torus
      i64 rows[MAXN][MAXN],cf[MAXN][MAXN]; memset(rows,0,sizeof(rows)); for(int j=0;j<N;j++){ rows[0][j]=nd->A[j][0]; rows[1][j]=nd->A[j][1]; } { i64 key[MAXN][MAXN]; memcpy(key,rows,sizeof(key)); hnf(key,2); int hit=-1; for(int q=0;q<ncache&&hit<0;q++) if(memcmp(cache_key[q][0],key[0],sizeof(i64)*MAXN)==0&&memcmp(cache_key[q][1],key[1],sizeof(i64)*MAXN)==0) hit=q; if(hit>=0){ memcpy(cf[0],cache_val[hit][0],sizeof(i64)*MAXN); memcpy(cf[1],cache_val[hit][1],sizeof(i64)*MAXN); } else { canon_full(rows,cf); if(ncache<CACHE){ memcpy(cache_key[ncache][0],key[0],sizeof(i64)*MAXN); memcpy(cache_key[ncache][1],key[1],sizeof(i64)*MAXN); memcpy(cache_val[ncache][0],cf[0],sizeof(i64)*MAXN); memcpy(cache_val[ncache][1],cf[1],sizeof(i64)*MAXN); ncache++; } } } int id=-1; for(int t=0;t<ncritknown;t++) if(cmpM(cf,critknown[t],2)==0) id=t;
      if(id>=0){ cnt_crit++; printf("CRIT %s P=%lld\n",critname[id],nd->P); } else { cnt_unres++; printf("UNRESOLVED leaf P=%lld canon=",nd->P); for(int i=0;i<2;i++){ printf("("); for(int j=0;j<N;j++) printf("%lld%s",cf[i][j],j<N-1?",":""); printf(")"); } printf("\n"); } fflush(stdout); return; }
    cnt_nodes[depth]++;
    // lines: m < 2^(2RS)/(4 r^2) ; and |v|^2 = P m > N0^2 ; and m >= (3/4) m_prev
    double mhi=ldexp(1.0,2*RS)/(4.0*(double)rm*(double)rm); if(P*(((i128)1)<<(2*RS)) <= (i128)4*rm*rm*(i128)N0sq) return; if(mhi>1e7){ cnt_unres++; printf("UNRESOLVED huge window P=%lld mhi=%.3g\n",nd->P,mhi); return; }
    enumc(nd,depth); return; }
  cnt_nodes[depth]++;
  if(rm<=0){ fprintf(stderr,"FATAL: no certified ball at depth %d\n",depth); exit(1); }
  // children: m < C_{d-1} 2^(2RS) / (4 r^2)
  enumc(nd,depth); }
int main(int argc,char**argv){ if(argc<3){ fprintf(stderr,"usage: lrlevel n N0 [first last [tlim [sym2 [par [LA LB]]]]]\n"); return 1; }
  N=atoi(argv[1]); i64 N0=atoll(argv[2]); N0sq=N0*N0; int first=argc>3?atoi(argv[3]):0; int last=argc>4?atoi(argv[4]):1000000; if(argc>5) TLIM=atof(argv[5]); if(argc>6) SYM2=atoi(argv[6]); int par=argc>7?atoi(argv[7]):-1;
  LA=1; LB=N; if(argc>9){ LA=atoll(argv[8]); LB=atoll(argv[9]); } if(LA<=0||LB<=0||2*LA>=LB||LB>100000){ fprintf(stderr,"bad level\n"); return 1; } TH=(double)LA/(double)LB; UU=0.5-TH; build_group();
  if(N==6){ i64 a1[6]={1,2,3,4,5,0},b1[6]={0,0,0,0,0,1}; add_crit("UA",a1,b1); i64 a2[6]={1,3,4,5,9,0}; add_crit("UB",a2,b1); i64 a3[6]={1,0,1,2,3,3},b3[6]={0,1,1,1,1,2}; add_crit("UC",a3,b3); }
  if(N==5){ i64 a1[6]={1,2,3,4,0,0},b1[6]={0,0,0,0,1,0}; add_crit("V1",a1,b1); i64 a2[6]={1,3,4,7,0,0}; add_crit("V2",a2,b1); }
  if(N==4){ i64 a1[6]={0,1,2,3,0,0},b1[6]={1,0,0,0,0,0}; add_crit("U1",a1,b1); i64 a2[6]={1,0,1,1,0,0},b2[6]={0,1,1,2,0,0}; add_crit("U2",a2,b2); }
  // depth-1 nodes: canonical (nonincreasing, nonnegative) primitive c with |c|^2 < C_{N-1} / (4 (1/2-1/N)^2)
  double R2=((double)CtN[N-1]/CtD[N-1])/(4*UU*UU); int lim=(int)sqrt(R2)+1; int total=0; static i64 vecs[4000][MAXN];
  { int a[MAXN]; for(a[0]=lim;a[0]>=1;a[0]--) { if(a[0]*a[0]>=R2+1) continue; int lv=1; a[1]=a[0]+1; while(lv>=1){ a[lv]--; if(a[lv]<0){ lv--; continue; } int s=0; for(int i=0;i<=lv;i++) s+=a[i]*a[i]; if(s>=R2+1) continue; if(lv==N-1){ i64 g=0; for(int i=0;i<N;i++) g=gcdll(g,a[i]); int nz=0; for(int i=0;i<N;i++) if(a[i]) nz++; if(g==1&&nz>=2){ for(int i=0;i<N;i++) vecs[total][i]=a[i]; total++; } } else { lv++; a[lv]=a[lv-1]+1; } } } }
  fprintf(stderr,"n=%d N0=%lld level=%lld/%lld R2=%.4f depth-1 canonical nodes: %d (group %d)\n",N,N0,LA,LB,R2,total,ngrp);
  Node root; memset(&root,0,sizeof(root)); root.d=N; root.k=0; for(int i=0;i<N;i++){ root.A[i][i]=1; root.B[i][i]=1; } setup(&root); root.Pprev=0; cells(&root);
  if(root.nb!=1){ fprintf(stderr,"FATAL root\n"); return 1; }
  for(int t=0;t<total;t++){ if(t<first||t>last) continue; if(par>=0&&(t%2)!=par) continue; T0=clock(); TIMEDOUT=0; i64*cc=vecs[t]; i64 before[8]; memcpy(before,cnt_nodes,sizeof(before)); i64 lc=cnt_linecand, lt=cnt_linetest, cr=cnt_crit, fo=cnt_found; cnt_child[0]++;
    // the root's own rule (S): exact test of the child against the root ball
    i128 Mc=0; for(int i=0;i<N;i++) Mc+=cc[i]*cc[i]; i64 one=((i64)1)<<SH; i128 s=0; for(int a=0;a<N;a++) s+=(i128)cc[a]*root.Y[0][a]; i64 fr=(i64)(((s%one)+one)%one); i64 D=fr<one-fr?fr:one-fr; i64 Dup=(D+(((i64)1)<<(SH-RS))-1)>>(SH-RS); i128 val=(i128)root.r[0]*root.r[0]*Mc-(i128)Dup*Dup; int dead=0;
    if(N-1>=3){ if((i128)3*CtD[N-2]*val >= (i128)CtN[N-2]*(((i128)1)<<(2*RS))) dead=1; } else { if((i128)3*val >= (((i128)1)<<(2*RS))) dead=1; }
    Node ch; int ok=0; if(!dead){ ok=build_child(&root,cc,&ch); if(ok){ build_stab(ch.H[0]); cells(&ch); visit(&ch,1); } }
    fprintf(stderr,"d1 #%d c=(",t); for(int i=0;i<N;i++) fprintf(stderr,"%lld%s",cc[i],i<N-1?",":""); fprintf(stderr,") %s nodes:",dead?"dead":(ok?"ok":"degenerate")); for(int kk=1;kk<N-1;kk++) fprintf(stderr," %lld",cnt_nodes[kk]-before[kk]); fprintf(stderr," linecand %lld tests %lld crit %lld found %lld %s %.1fs\n",cnt_linecand-lc,cnt_linetest-lt,cnt_crit-cr,cnt_found-fo,TIMEDOUT?"TIMEOUT":"done",(double)(clock()-T0)/CLOCKS_PER_SEC); fflush(stderr); }
  fprintf(stderr,"TOTAL nodes by depth:"); for(int kk=1;kk<N-1;kk++) fprintf(stderr," %lld",cnt_nodes[kk]); fprintf(stderr,"\nchildren passing (R) by depth:"); for(int kk=0;kk<N-1;kk++) fprintf(stderr," %lld",cnt_child[kk]);
  fprintf(stderr,"\nline candidates %lld, exact line tests %lld, found %lld, critical leaves %lld, unresolved %lld\ndead by (S) %lld, degenerate %lld, skipped by symmetry at depth 2: %lld, rejected ball proposals %lld\n",cnt_linecand,cnt_linetest,cnt_found,cnt_crit,cnt_unres,cnt_exact_dead,cnt_degenerate,cnt_sym2skip,cnt_ballfail); return 0; }
