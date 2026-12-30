// Exact Fourier-average table for the CMS LP.
// stdin: n q ; nc ; nc lines of q counts (classes) ; nz ; nz lines of q counts (z)
// stdout: per z one line: "num/den num/den ..." (one entry per class), phi = num/den
#include <cstdio>
#include <vector>
#include <numeric>
#include <cstdint>
using namespace std;
typedef __int128 i128;
typedef long long ll;
static ll Cb[64][64];
static int q, m;
static vector<int> gb, gd, rad;
static vector<i128> nd;

static void pr(i128 x){ if(x<0){putchar('-'); x=-x;} char b[64]; int k=0; if(x==0)b[k++]='0'; while(x){b[k++]='0'+(int)(x%10); x/=10;} while(k) putchar(b[--k]); }

static void go(int j,int left,int*sp,const int*rem,int a,int s,i128 w,int st){
  if(j==m-1){
    if(left>rem[j]) return;
    sp[j]=left;
    i128 ww=w; int s2=s; int st2=st;
    for(int k=0;k<m;k++) if(sp[k]){ ww*=Cb[rem[k]][sp[k]]; s2=(int)((s2+(ll)a*gb[k]*sp[k])%q); st2-=sp[k]*rad[k]; }
    nd[(size_t)st2*q+s2]+=ww;
    return;
  }
  for(int v=0; v<=left && v<=rem[j]; v++){ sp[j]=v; go(j+1,left-v,sp,rem,a,s,w,st); }
}

int main(){
  for(int i=0;i<64;i++){Cb[i][0]=1; for(int j=1;j<=i;j++) Cb[i][j]=Cb[i-1][j-1]+(j<=i-1?Cb[i-1][j]:0);}
  int n; if(scanf("%d %d",&n,&q)!=2) return 1;
  auto mob=[&](int x){int r=1; for(int p=2;p*p<=x;p++) if(x%p==0){x/=p; if(x%p==0) return 0; r=-r;} if(x>1) r=-r; return r;};
  auto tot=[&](int x){int c=0; for(int k=1;k<=x;k++) if(std::gcd(k,x)==1) c++; return c;};
  int ph=tot(q); vector<int> ram(q);
  for(int s=0;s<q;s++){int g=std::gcd(s,q); int mm=q/g; ram[s]=mob(mm)*ph/tot(mm);}
  int nc; if(scanf("%d",&nc)!=1) return 1;
  vector<vector<int>> cl(nc, vector<int>(q));
  for(auto&v:cl) for(auto&x:v) if(scanf("%d",&x)!=1) return 1;
  int nz; if(scanf("%d",&nz)!=1) return 1;
  for(int zi=0; zi<nz; zi++){
    vector<int> d(q); for(auto&x:d) if(scanf("%d",&x)!=1) return 1;
    gb.clear(); gd.clear();
    for(int b=0;b<q;b++) if(d[b]){gb.push_back(b); gd.push_back(d[b]);}
    m=gb.size(); rad.assign(m,0);
    int S=1; for(int j=0;j<m;j++){rad[j]=S; S*=(gd[j]+1);}
    int st0=0; for(int j=0;j<m;j++) st0+=gd[j]*rad[j];
    for(int ci=0; ci<nc; ci++){
      const vector<int>& c=cl[ci];
      vector<i128> dp((size_t)S*q, 0);
      dp[(size_t)st0*q]=1;
      for(int a=0;a<q;a++){
        int ca=c[a]; if(!ca) continue;
        nd.assign((size_t)S*q,0);
        int rem[32], sp[32];
        for(int st=0; st<S; st++){
          int t=st; for(int j=0;j<m;j++){rem[j]=t%(gd[j]+1); t/=(gd[j]+1);}
          for(int s=0;s<q;s++){
            i128 w=dp[(size_t)st*q+s]; if(!w) continue;
            go(0,ca,sp,rem,a,s,w,st);
          }
        }
        dp.swap(nd);
      }
      i128 num=0, cnt=0;
      for(int s=0;s<q;s++){ i128 w=dp[s]; num+=w*ram[s]; cnt+=w; }
      pr(num); putchar('/'); pr(cnt*ram[0]); putchar(ci+1<nc?' ':'\n');
    }
  }
  return 0;
}
