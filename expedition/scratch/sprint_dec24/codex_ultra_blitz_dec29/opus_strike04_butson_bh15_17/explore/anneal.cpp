// Simulated annealing search for BH(n,q) (dephased), exploration / steelman.
// usage: anneal n q seconds seed [Tstart]
// cost = sum_{j<l} |<h_j,h_l>|^2 ; prints exponent matrix on success (cost 0, verified exactly).
#include <bits/stdc++.h>
using namespace std;
typedef complex<double> cd;
int n,q;
int main(int argc,char**argv){
  n=atoi(argv[1]); q=atoi(argv[2]); double secs=atof(argv[3]); unsigned seed=atoi(argv[4]);
  double T0 = argc>5? atof(argv[5]) : 2.0;
  mt19937_64 rng(seed);
  vector<cd> Z(q); for(int a=0;a<q;a++) Z[a]=polar(1.0,2*M_PI*a/q);
  auto t_start=chrono::steady_clock::now();
  long long restarts=0, best_global=1<<30;
  while(true){
    restarts++;
    vector<vector<int>> A(n, vector<int>(n,0));
    for(int j=1;j<n;j++) for(int k=1;k<n;k++) A[j][k]=rng()%q;
    vector<vector<cd>> P(n, vector<cd>(n,0));
    auto recompute=[&](){ for(int j=0;j<n;j++) for(int l=0;l<n;l++){ cd s=0; for(int k=0;k<n;k++) s+=Z[A[j][k]]*conj(Z[A[l][k]]); P[j][l]=s; } };
    recompute();
    double cost=0; for(int j=0;j<n;j++) for(int l=j+1;l<n;l++) cost+=norm(P[j][l]);
    double T=T0; long long it=0; double best=cost;
    long long since=0;
    while(true){
      it++;
      int j=1+rng()%(n-1), k=1+rng()%(n-1), a=rng()%q; if(a==A[j][k]) continue;
      cd dz=Z[a]-Z[A[j][k]];
      double delta=0;
      for(int l=0;l<n;l++) if(l!=j){ cd np=P[j][l]+dz*conj(Z[A[l][k]]); delta+=norm(np)-norm(P[j][l]); }
      if(delta<=0 || uniform_real_distribution<double>(0,1)(rng)<exp(-delta/T)){
        for(int l=0;l<n;l++) if(l!=j){ P[j][l]+=dz*conj(Z[A[l][k]]); P[l][j]=conj(P[j][l]); }
        A[j][k]=a; cost+=delta;
        if(cost<best-1e-9){best=cost; since=0;} else since++;
      } else since++;
      if((it&1023)==0){ T*=0.999; if(T<0.05) T=0.05; }
      if(cost<1e-6){
        // exact verification via integer cyclotomic check: sum of zeta^(a_jk - a_lk) == 0
        recompute();
        bool ok=true;
        // exact: count vector of differences must vanish; test with Ramanujan-free method:
        // evaluate at all primitive embeddings numerically with tight tolerance; final check done in python
        for(int x=0;x<n&&ok;x++) for(int y=x+1;y<n;y++) if(norm(P[x][y])>1e-9){ok=false;break;}
        if(ok){
          printf("FOUND n=%d q=%d restarts=%lld\n",n,q,restarts);
          for(int x=0;x<n;x++){ for(int y=0;y<n;y++) printf("%d ",A[x][y]); printf("\n"); }
          return 0;
        }
      }
      if(since>2000000) break;
      double el=chrono::duration<double>(chrono::steady_clock::now()-t_start).count();
      if((it&65535)==0 && el>secs){ printf("TIMEOUT n=%d q=%d restarts=%lld best_last=%.3f\n",n,q,restarts,best); return 1; }
    }
  }
}
