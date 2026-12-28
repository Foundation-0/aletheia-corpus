#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
mt19937 gen(412);
int g,p,n,N,K,deg[64],limit=200,solution,checked;
U a[64],full;
vector<T> tri;
int pc(U m){return __builtin_popcountll(m);}
int bit(U m){return __builtin_ctzll(m);}
U f(int x){return U(1)<<x;}
int shift(int x,int b){return x/p*p+(x%p+b)%p;}
void flip(T t){
 for(int b=0;b<p;b++) for(int i=0;i<3;i++){
  int x=shift(t[i],b),y=shift(t[(i+1)%3],b);
  a[x]^=f(y);a[y]^=f(x);
 }
}
bool check(T t){
 for(int x:t){
  int i=x/p*p;
  if(pc(a[i])!=2*deg[x/p])return false;
  U m=a[i],seen=0;
  while(m){
   int j=bit(m);m&=m-1;
   U s=a[j]&~f(i);
   if(s&seen)return false;
   seen|=s;
  }
 }
 return true;
}
int countIS(U V,int k,int bound){
 if(k==1)return pc(V);
 int r=0;
 while(pc(V)>=k){
  int i=bit(V);V^=f(i);
  r+=countIS(V&~a[i],k-1,bound-r);
  if(r>=bound)break;
 }
 return r;
}
int quality(int best){
 int c=0;
 for(int i=0;i<g&&c<best*K;i++)c+=countIS(full&~(a[i*p]|f(i*p)),K-1,best*K-c);
 return c*p/K;
}
int main(int argc,char**argv){
 p=atoi(argv[1]);g=atoi(argv[2]);K=atoi(argv[3]);n=p*g; full=f(n)-1;
 int best=100000;
 for(int rep=1;rep<=15000000;rep++){
  memset(deg,0,sizeof deg);memset(a,0,sizeof a);tri.clear();
  vector<int> free;
  for(int i=0;i<g*3;i++)free.push_back(i/3);
  for(int h=0;h<g;h++){
   bool done=false;
   for(int attempt=0;attempt<25;attempt++){
    T t;
    int u=free.size();
    for(int l=0;l<3;l++){
     swap(free[gen()%(u-l)],free[u-l-1]);
     int v=free[u-l-1];deg[v]++;
     t[l]=v*p+gen()%p;
    }
    if(t[0]!=t[1]&&t[0]!=t[2]&&t[1]!=t[2]){
     flip(t);
     if(check(t)){tri.push_back(t);free.resize(u-3);done=true;break;}
     flip(t);
    }
    for(int x:t)deg[x/p]--;
   }
   if(!done)break;
  }
  if((int)tri.size()==g){
   checked++;
   int c=quality(best);
   if(c<best){
    best=c;cout<<n<<" "<<rep<<" checked "<<checked<<" best "<<best<<"  ";
    for(auto t:tri)cout<<" "<<t[0]<<","<<t[1]<<","<<t[2];
    cout<<endl;
    if(!best)return 0;
   }
  }
  if(rep%100000==0)cerr<<rep<<" checked "<<checked<<endl;
 }
}
