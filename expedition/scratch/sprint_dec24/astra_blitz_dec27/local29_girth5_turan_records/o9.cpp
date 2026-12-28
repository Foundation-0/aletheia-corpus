#include<bits/stdc++.h>
using namespace std;
struct F{
 int k,ne,A[20]={},score[2048]={};
 vector<pair<int,int>> E,cur,ed[2048];
 bool ok(int x,int y){
  if(A[x]&A[y])return false;
  for(int z=A[x];z;z&=z-1)if(A[__builtin_ctz(z)]&A[y])return false;
  return true;
 }
 void go(int i,int used){
   if((int)cur.size()>score[used]){ed[used]=cur;score[used]=cur.size();}
   for(int j=i;j<ne;j++){
    auto [x,y]=E[j];if(!ok(x,y))continue;
    A[x]|=1<<y;A[y]|=1<<x;cur.push_back(E[j]);
    go(j+1,used|1<<x|1<<y);
    cur.pop_back();A[x]^=1<<y;A[y]^=1<<x;
   }
 }
 void prep(int n,int mask){
  k=n;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(mask>>(min(j-i,n-j+i)-1)&1)E.push_back({i,j});
  ne=E.size();go(0,0);
  for(int i=0;i<(1<<n);i++)for(int a=i;a;a&=a-1){int j=i^(a&-a);if(score[i]<score[j]){score[i]=score[j];ed[i]=ed[j];}}
  cerr<<mask<<" max "<<score[(1<<n)-1]<<endl;
 }
} f[2];
int K,G,N;vector<int> a[256]; int best[260];string prefix;
mt19937 rng(38973);
int md[256],live[256],setm[32],seqv[256];
void add(int x,int y){a[x].push_back(y);a[y].push_back(x);}
void writeg(int n,int val){
 best[n]=val;
 int id[256],t=0;for(int i=0;i<N;i++)if(live[i])id[i]=t++;
 if(n!=t)abort();
 ofstream o(prefix+to_string(n)+".txt");o<<n<<" "<<val<<"\n";
 for(int i=0;i<N;i++)if(live[i])for(int j:a[i])if(live[j]&&i<j){o<<id[i]<<" "<<id[j]<<"\n";val--;}
 for(int b=0;b<2*G;b++)for(auto [x,y]:f[b>=G].ed[setm[b]]){o<<id[b*K+x]<<" "<<id[b*K+y]<<"\n";val--;}
 if(val!=0)abort();
 ofstream p(prefix+to_string(n)+".set");for(int i=0;i<G*2;i++)p<<setm[i]<<" ";p<<endl;
}
int flip(int x){
 int b=x/K,w=live[x]?-1:1;live[x]^=1;
 int &s=setm[b],*m=f[b>=G].score,r=m[s];s^=1<<(x%K);
 for(int i:a[x])md[i]+=w;
 return m[s]-r+md[x]*w;
}
void sa(int n,int it){
 fill(live,live+N,0);fill(md,md+N,0);fill(setm,setm+G*2,0);iota(seqv,seqv+N,0);shuffle(seqv,seqv+N,rng);
 int val=0;for(int i=0;i<n;i++)val+=flip(seqv[i]);
 for(int k=0;k<it;k++){
  int i=rng()%n,j=n+rng()%(N-n),x=seqv[i],y=seqv[j];
  int d=flip(x);d+=flip(y);
  if(d>=0 || rng()<4294967296.*exp(d/(0.52-0.51*k/it))){
    val+=d;swap(seqv[i],seqv[j]);if(val>best[n]&&k>it/2)writeg(n,val);
  }else {flip(y); flip(x);}
 }
 if(val>best[n])writeg(n,val);
}
int main(int argc,char**argv){
 K=atoi(argv[1]);int mask=atoi(argv[2]);G=10;N=2*G*K;prefix=argv[3];
 f[0].prep(K,mask);f[1].prep(K,15-mask);
 for(int b=0;b<G;b++)for(int c=0;c<G;c++)for(int i=0;i<K;i++){
  if(b==c)continue;
  int p[]={1,4,6,7,2,8,3,5}; // (1+t)^2=2t, t^2=-1; 2t*(1+t)=1+2t
  int j=0;
  if(c!=9&&b!=9){
   int z=(c%3-b%3+3)%3+3*((c/3-b/3+3)%3);while(p[j]!=z)++j;
  }
  add(b*K+i,(G+c)*K+((b==9||c==9)?i:(j+8-i)%8));
 }
 for(int r=0;r<atoi(argv[6]);r++){
  for(int n=atoi(argv[4]);n<=atoi(argv[5]);n++)if(n<137||n>144)sa(n,atoi(argv[7]));
  if(r%5==0){cerr<<r<<": ";for(int n=atoi(argv[4]);n<=atoi(argv[5]);n++)cerr<<best[n]<<" ";cerr<<endl;}
 }
}
