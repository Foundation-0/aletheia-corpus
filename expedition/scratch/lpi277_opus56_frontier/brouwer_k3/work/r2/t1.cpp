// numeric test of sharp hub lemma: gap_k(G) >= Phi_{k-1}(G-u, nonneighbours) - eps
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef vector<vector<double>> Mt;
vector<double> eig(Mt a){int n=a.size();for(int s=0;s<60;s++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=a[i][j]*a[i][j];if(o<1e-22)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(fabs(a[p][q])<1e-15)continue;double th=(a[q][q]-a[p][p])/(2*a[p][q]);double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s=t*c;
 for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-s*y;a[k][q]=s*x+c*y;}for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-s*y;a[q][k]=s*x+c*y;}}}
 vector<double> e(n);for(int i=0;i<n;i++)e[i]=a[i][i];sort(e.rbegin(),e.rend());return e;}
int main(){mt19937 r(1);double worst=1e9,tight=1e9;long N=0;
 for(int it=0;it<300000;it++){int n=4+r()%9;double pr=0.05+0.9*(r()%1000)/1000.;Mt A(n,vector<double>(n,0));int e=0;
  double hub=(r()%2)?0.9:pr;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){double q=(j<2)?hub:pr;if((r()%10000)/10000.<q){A[i][j]=A[j][i]=1;e++;}}
  vector<int>d(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=A[i][j];
  int u=r()%n;if(r()%2)u=max_element(d.begin(),d.end())-d.begin();if(d[u]<1)continue;double D=d[u];
  Mt L(n,vector<double>(n,0));for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i][j]=i==j?d[i]:-A[i][j];auto mu=eig(L);
  vector<int>W;for(int i=0;i<n;i++)if(i!=u)W.push_back(i);int m=n-1;Mt B(m,vector<double>(m));for(int i=0;i<m;i++)for(int j=0;j<m;j++)B[i][j]=L[W[i]][W[j]];auto nu=eig(B);
  double ka=0,g2=0;for(int i:W){double c=0;for(int j:W)if(A[i][j]&&A[u][i]!=A[u][j])c++;g2+=c*c;if(A[u][i])ka+=c;}
  double S=0,T=0;for(int k=1;k<=n-1;k++){S+=mu[k-1];if(k>1)T+=nu[k-2];double a=D+1+ka/(D*(D+1));double den=a-nu[k-1];if(den<=0)continue;
   double bound=a+T+g2/(D*(D+1)*den);N++;worst=min(worst,bound-S);}
 }printf("tests %ld min slack %.6g\n",N,worst);}
