#include <bits/stdc++.h>
using namespace std;
using U=unsigned long long;
mt19937 rng(12018);
int n,r,s,goal,l,d,a,b,q,c,h,offset,idx[66][66],iv[66];
U F(int x){return 1ull<<x;}
int pc(U x){return __builtin_popcountll(x);}
int mult[64][64]; int mul(int i,int j){return mult[i][j];}
vector<U> orbs;
U m[64];
int eval(U x,int cutoff=INT_MAX){
 int val=0;
 int dd=pc(x);
 for(int i=1;i<n;i++){
  int dx=pc(x&m[i])-(x&F(i)?r-1:s+1+2*dd-n);
  if(dx>0){val+=dx*dx;if(val>=cutoff)break;}
 }
 return val;
}
void toggle(int j){
 for(int i=1;i<n;i++)m[i]^=U(idx[i][j])|(U(idx[0][0])<<32);
}
U rows[64][64];
int best=1000;
void run(){
 orbs.clear();
 U seen=1;
 for(int i=1;i<n;i++)if(!(seen&F(i))){
  int t=0;while(mul(i,t))t++;
  orbs.push_back(F(i)|F(t));
  seen|=orbs.back();
 }
 int k=orbs.size();
 for(int j=0;j<k;j++){
  for(int i=0;i<n;i++){
   U M=0;
   for(U z=orbs[j];z;z&=z-1)M|=F(mul(i,__builtin_ctzll(z)));
   rows[j][i]=M;
  }
 }
 auto flip=[k](int j){for(int i=0;i<n;i++)m[i]^=rows[j][i];};
 int forb[64]={};
 for(int rep=0;rep<h;rep++){
  memset(m,0,sizeof m);memset(forb,0,sizeof forb);
  for(int j=0;j<k;j++)if((int)(rng()%n)<n/2-(s-r)/3)flip(j);
  int H=500+rng()%700;
  for(int it=1;it<H;it++){
   int lo=100000,ii=-1,jj=-1,cnt=0;
   for(int i=0;i<k;i++){
    if(forb[i]>=it)continue;
    flip(i);
    int cost=eval(m[0],lo+1);
    if(cost<lo||(cost==lo&&rng()%++cnt==0)){if(cost<lo)cnt=1;lo=cost;ii=i;jj=-1;}
    if((rng()&3)==0){
     int j=rng()%k;
     if(j!=i&&forb[j]<it){
      flip(j);cost=eval(m[0],lo+1);
      if(cost<lo){lo=cost;ii=i;jj=j;cnt=1;}
      flip(j);
     }
    }
    flip(i);
   }
   flip(ii);forb[ii]=it+3+rng()%(k/4);
   if(jj!=-1){flip(jj);forb[jj]=it+3+rng()%(k/4);}
   if(lo<best){
    best=lo;
    cout<<r<<" "<<s<<" "<<n<<" best "<<lo<<" "<<a<<" "<<b<<" "<<q<<" "<<c<<" "<<m[0]<<" "<<pc(m[0])<<endl;
    if(lo==0)return;
   }
  }
 }
}

int main(int argc,char**argv){
 int x;h=atoi(argv[1]);
 int be[20][25]={};
 ifstream groups("groups");
 while(groups>>n>>a){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)groups>>mult[i][j];
  ifstream inp("params");
  int y;
  while(inp>>r>>s>>y>>x){
   if(y!=n)continue;
   if(argc>2&&n!=atoi(argv[2]))continue;
   if(argc>3&&r!=atoi(argv[3]))continue;
   best=be[r][s]?be[r][s]:100;
   run();
   be[r][s]=best;
   if(!best)return 0;
  }
 }
}
