#include <iostream>
#include <algorithm>
#include <random>
#include <bitset>
#include <cstring>
using namespace std;
int n,m,g,f[513],a[64],nodes,top,steps,rounds;
mt19937 gen(1973);
int R(int x){return ((uint64_t)gen()*x)>>32;}
template<int B>
struct Search{
    using Mask = bitset<B>;
    using Wide = bitset<2*B>;
    Mask chosen;
    Wide sat;
    Mask shifted(int x) {
      Mask r;
      auto t=sat>>(B-x);
      memcpy((void*)&r,(void*)&t,sizeof r);return r;
    }
    bool dfs(int i, Mask cand){
        if(i>top)top=i;
        if(++nodes>steps) return false;
        while((int)cand.count()>=n-i){
          // alternate ends
          int x = i%2? cand._Find_first():last(cand);
          cand.reset(x); a[i]=x;
          int k=0,h=0,d[64],newd[64];
          for(;k<i;k++){
            int b=abs(x-a[k]);d[k]=b;
            if(f[b]>=g)break;
            if(++f[b]==g)newd[h++]=b;
          }
          if(k==i){
             if(i+1==n)return true;
             chosen.set(x);
             Mask c = cand & ~shifted(x);
             for(int j=0;j<h;j++){
               int y=newd[j];
               sat.set(B+y);sat.set(B-y);
               c&=~((chosen<<y)|(chosen>>y));
             }
             if((int)c.count()>=n-i-1&&dfs(i+1,c))return true;
             chosen.reset(x);
             for(int j=0;j<h;j++){
               int y=newd[j];sat.reset(B+y);sat.reset(B-y);
             }
          }
          while(k) --f[d[--k]];
          if(nodes>=steps)return false;
        }
        return false;
    }
    int last(const Mask &c){
        uint64_t v[B/64];memcpy(v,&c,sizeof(v));for(int i=B/64-1;i>=0;--i)if(v[i])return 64*i+63-__builtin_clzll(v[i]);return -1;
    }
    int run(){
      top=0;int total=0;
      for(int t=0; t<rounds; t++){
        int init= (n*2)/3-2+R(4);
        chosen.reset();sat.reset();
        memset(f,0,sizeof(f));nodes=0;
        int i=0;
        int u=0,v=m;
        for(int j=0;j<50&&i<init;j++){
            int x;
            if(i<2)x=i?m:0;
            else{
               int step=i/2;
               int l=(step-1)*m*75/(n*100);
               int r=(step+1)*m*98/(n*100);
               x=l+R(r-l);
               if(i%2)x=m-x;
            }
            if(chosen[x])continue;
            int k=0;
            for(;k<i;k++){
              int d=abs(x-a[k]);
              if(f[d]>=g)break;
              f[d]++;
            }
            if(k<i){while(k) --f[abs(x-a[--k])];continue;}
            a[i++]=x;chosen.set(x);if(x<m/2)u=max(u,x);else v=min(v,x);
        }
        if(i!=init)continue;
        for(int b=1;b<=m;b++)if(f[b]==g){sat.set(B+b);sat.set(B-b);}
        Mask c=~chosen;
        c&=(~Mask())>>(B-1-m);
        if(R(2)) c &= ((~Mask())<<u)&((~Mask())>>(B-1-v));
        for(int j=0;j<i;j++)c &=~shifted(a[j]);
        if(dfs(i,c))return t;
        total+=nodes;
      }
      cerr<<" nodes "<<total<<" top "<<top;return -1;
    }
};
int main(int argc,char**argv){
 rounds=atoi(argv[1]);steps=atoi(argv[2]);
 while(cin>>g>>n>>m){
  for(;;m--){
    int k=m<128?Search<128>().run():m<192?Search<192>().run():m<256?Search<256>().run():Search<320>().run();
    if(k<0)break;
    sort(a,a+n);cout<<g<<" "<<n<<" "<<m<<" "<<k<<" :";for(int i=0;i<n;i++)cout<<" "<<a[i];cout<<endl;
  }
  cerr<<" stuck "<<g<<" "<<n<<" "<<m<<" at "<<clock()/1e6<<endl;
 }
}
