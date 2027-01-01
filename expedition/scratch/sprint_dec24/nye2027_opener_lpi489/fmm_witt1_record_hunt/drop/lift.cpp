// C3 orbit Hensel lift, fixed diagonal terms. Full integer verification below.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
constexpr int N=25,E=N*N*N,W=40;
using U=uint64_t;
using Row=array<U,W>;
using V=array<int,N>;
using A=array<V,3>;
using Scheme=vector<A>;
constexpr int tr(int i){return i%5*5+i/5;}
static int origRank,d,n;
static Scheme X;
static Row J[E],elim[E];
static int rhs[E],idx[3*25*33];
void read(const string& file,int fixed){
 d=fixed;
 ifstream f(file);int m1,m2,m3;f>>origRank>>m1>>m2>>m3;
 assert(f&&m1==25&&m2==25&&m3==25&&(origRank-d)%3==0&&origRank-d<=99);
 n=(origRank-d)/3;
 X.resize(n+d);
 for(int i=0;i<origRank;i++){
    int k=i<d?i:d+(i-d)/3,shift=i<d?0:(i-d)%3;
    for(int t=0;t<3;t++){
      unsigned x;f>>x;assert(f&&x>0&&x<(1u<<25));
      V&a=X[k][(t+shift)%3];
      for(int b=0;b<25;b++){
         int z=(x>>(t==2?tr(b):b))&1;
         if(shift==0)a[b]=z;else assert(a[b]==z);
      }
    }
 }
}
static int contract(const Scheme&s,int mod){
 int err=0;
 for(int u=0;u<25;u++)for(int v=0;v<25;v++)for(int w=0;w<25;w++){
   long long z=-int(u%5==v/5&&v%5==w/5&&w%5==u/5);
   for(int a=0;a<n+d;a++){
     auto&x=s[a];
     z+=1LL*x[0][u]*x[1][v]*x[2][w];
     if(a>=d)z+=1LL*x[1][u]*x[2][v]*x[0][w]+1LL*x[2][u]*x[0][v]*x[1][w];
   }
   assert(z%mod==0);err+=z!=0;
   rhs[(u*25+v)*25+w]=(z/mod)&1;
 }
 return err;
}
static int build(bool support){
 memset(J,0,sizeof J);
 int cols=0;
 for(int a=0;a<n;a++)for(int t=0;t<3;t++)for(int u=0;u<25;u++){
   auto&x=X[d+a];
   if(support&&!x[t][u])continue;
   idx[cols]=(a*3+t)*25+u;
   for(int v=0;v<25;v++)if(x[(t+1)%3][v])for(int w=0;w<25;w++)if(x[(t+2)%3][w]){
     U bit=1ULL<<(cols%64);
     J[(u*25+v)*25+w][cols/64]^=bit;
     J[(v*25+w)*25+u][cols/64]^=bit;
     J[(w*25+u)*25+v][cols/64]^=bit;
   }
   cols++;
 }
 return cols;
}
static int solve(Scheme&s,int m,int cols){
 Row*P[2500]={};
 int val[2500];int rank=0;
 for(int k=0;k<E;k++){
   Row&r=elim[k];r=J[k];int b=rhs[k];
   for(int i=(cols-1)/64;i>=0;i--){
     while(r[i]){
        int t=i*64+63-__builtin_clzll(r[i]);
        if(!P[t]){P[t]=&r;rank++;val[t]=b;goto next;}
        for(int j=0;j<=i;j++)r[j]^=(*P[t])[j];b^=val[t];
     }
   }
   if(b)return -1;
   next:;
 }
 Row sol{};
 for(int i=0;i<cols;i++)if(P[i]){
    int b=val[i];U q=0;for(int j=0;j<=i/64;j++)q^=sol[j]&(*P[i])[j];b^=__builtin_parityll(q);
    if(b){
      sol[i/64]|=1ULL<<(i%64);
      int k=idx[i];int&c=s[d+k/75][(k/25)%3][k%25];
      c=c>0?c-m:c+m;
    }
 }
 return rank;
}
void dump(const string&file,const string&source,const Scheme&s,int m,int rank,int cols,bool support){
 assert(contract(s,m)==0);
 ofstream f(file);assert(f);
 f<<"{\"shape\":[5,5,5],\"rank\":"<<origRank<<",\"ring\":\"Z\",\"source\":\""<<source<<"\",\"mode\":\""<<(support?"cyclic support":"cyclic full")<<"\",\"fixed_diagonals\":"<<d<<",\"modulus\":"<<m<<",\"cyclic_jacobian_rank\":"<<rank<<",\"cyclic_variables\":"<<cols<<",\"errors\":0,\"equations\":15625,\"terms\":[";
 for(int i=0;i<origRank;i++){
   int k=i<d?i:d+(i-d)/3,shift=i<d?0:(i-d)%3;
   f<<(i?",[":"[");
   for(int t=0;t<3;t++){
     f<<(t?",[":"[");
     for(int b=0;b<25;b++)f<<(b?",":"")<<s[k][(t+shift)%3][t==2?tr(b):b];
     f<<"]";
   }f<<"]";
 }
 f<<"]}\n";assert(f);
}
int main(int argc,char**argv){
 assert(argc==4);read(argv[1],stoi(argv[2]));
 for(bool support:{true,false}){
   Scheme s=X;int cols=build(support),rank=0;
   cout<<argv[1]<<" R="<<origRank<<" support="<<support<<" vars="<<cols;
   for(int m=2;m<=1024;m*=2){
     int e=contract(s,m);
     cout<<" m="<<m<<" exact_errors="<<e;
     if(!e){
       dump(argv[3],argv[1],s,m,rank,cols,support);
       cout<<" EXACT"<<endl;return 0;
     }
     if(m==1024)break;
     rank=solve(s,m,cols);cout<<" rank="<<rank;
     if(rank<0)break;
   }
   cout<<endl;
 }
 return 1;
}
