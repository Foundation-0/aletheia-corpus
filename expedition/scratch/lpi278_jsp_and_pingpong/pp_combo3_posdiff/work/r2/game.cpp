// lexicographic list model: variables with weights, d signed ordered lists. min_w max_sigma w(visible)
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> St; // lists of signed var (j+1)*sgn
mt19937_64 R;
int a,d;
double value(const St&L, vector<double>*wout=0){
  vector<char> seen(1<<a,0); int p3=1; for(int i=0;i<a;i++)p3*=3;
  vector<int> msk; vector<int> lm(d); for(int i=0;i<d;i++){lm[i]=0; for(int v:L[i]) lm[i]|=1<<(abs(v)-1);}
  int cov=0; for(int x:lm)cov|=x; if(cov!=(1<<a)-1) return 2;
  for(int s=0;s<p3;s++){int t=s,sup=0,pos=0; for(int j=0;j<a;j++){int r=t%3;t/=3; if(r){sup|=1<<j; if(r==1)pos|=1<<j;}}
    int vis=0; for(int i=0;i<d;i++){ for(int v:L[i]){int j=abs(v)-1; if(sup>>j&1){ bool q=(pos>>j&1); if(v<0)q=!q; if(q)vis|=lm[i]; break;}}}
    vis&=sup; if(!seen[vis]){seen[vis]=1;msk.push_back(vis);} if(vis==(1<<a)-1) return 1;}
  vector<int> mx; for(int x:msk){bool ok=true; for(int y:msk) if(y!=x&&(x&y)==x){ok=false;break;} if(ok)mx.push_back(x);}
  // LP: max sum z_j s.t. sum_{j in M} z_j <=1 ; value = 1/sum. (min max = scaling) primal simplex, slack basis feasible
  int m=mx.size(), n=a; vector<vector<double>> T(m+1,vector<double>(n+m+1,0)); vector<int>B(m);
  for(int i=0;i<m;i++){for(int j=0;j<n;j++)T[i][j]=mx[i]>>j&1; T[i][n+i]=1; T[i][n+m]=1; B[i]=n+i;}
  for(int j=0;j<n;j++)T[m][j]=-1;
  for(int it=0;it<2000;it++){int c=-1; for(int j=0;j<n+m;j++) if(T[m][j]<-1e-9){c=j;break;} if(c<0)break;
    int r=-1;double b=1e18; for(int i=0;i<m;i++)if(T[i][c]>1e-9){double q=T[i][n+m]/T[i][c]; if(q<b-1e-12||(q<b+1e-12&&B[i]<B[r])){b=q;r=i;}}
    double pv=T[r][c]; for(auto&x:T[r])x/=pv; for(int i=0;i<=m;i++)if(i!=r){double f=T[i][c]; if(fabs(f)>1e-12)for(int j=0;j<=n+m;j++)T[i][j]-=f*T[r][j];} B[r]=c;}
  double s=T[m][n+m]; if(wout){wout->assign(a,0); for(int i=0;i<m;i++)if(B[i]<n)(*wout)[B[i]]=T[i][n+m]/s;}
  return 1/s;}
int main(int c,char**v){d=atoi(v[1]);a=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4]));
  auto t0=chrono::steady_clock::now(); double best=9;
  auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  while(el()<secs){ St L(d); for(int i=0;i<d;i++){vector<int>p(a);iota(p.begin(),p.end(),1);shuffle(p.begin(),p.end(),R);int k=1+R()%a;for(int j=0;j<k;j++)L[i].push_back(R()%2?p[j]:-p[j]);}
    double cur=value(L); double Tm=0.05; for(int it=0;it<6000&&el()<secs;it++){Tm=0.05*(1-it/6000.0)+1e-4; St N=L; int i=R()%d; auto&l=N[i]; int o=R()%4;
      if(o==0&&l.size()){l[R()%l.size()]*=-1;} else if(o==1&&l.size()>1){swap(l[R()%l.size()],l[R()%l.size()]);} else if(o==2&&l.size()>1){l.erase(l.begin()+R()%l.size());}
      else {int x=1+R()%a;bool h=false;for(int q:l)if(abs(q)==x)h=true; if(h)continue; l.insert(l.begin()+R()%(l.size()+1),R()%2?x:-x);}
      double nv=value(N); if(nv<=cur||exp((cur-nv)/Tm)*1e9>R()%1000000000){L=N;cur=nv;}
      if(cur<best-1e-7){best=cur; vector<double>w; value(L,&w); printf("d=%d a=%d best %.6f :",d,a,best); for(auto&l:L){printf(" (");for(int q:l)printf("%d ",q);printf(")");} printf(" w:");for(double q:w)printf(" %.4f",q);puts("");fflush(stdout);} } } }
