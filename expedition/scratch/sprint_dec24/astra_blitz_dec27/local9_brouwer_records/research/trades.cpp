#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,w,d,t,limit,owner[1<<24],place[15],hit[10],freq[10];
vector<U> code;
struct Cand{U x; int k,h[5];};
vector<Cand> alt;
template<int T> void recur(int dep,int from,U x,int k){
 if(dep==w) {
  if(k==1 && code[hit[0]]==x)return;
  Cand c{x,k}; copy_n(hit,k,c.h); alt.push_back(c); ++freq[k];return;
 }
 for(int a=from;a<=n-w+dep;a++){
  place[dep]=a; int j=k;
  auto add=[&](int id) __attribute__((always_inline)) {
    int h=owner[id]; if(!h)return true;
    for(int z=0;z<j;++z) if(hit[z]==h)return true;
    if(j==limit)return false;
    hit[j++]=h;return true;
  };
  for(int b=0;b<dep;b++) for(int c=0;c<b;c++){
    int id=(place[c]*64+place[b])*64+a;
    if constexpr(T==3){ if(!add(id))goto failed; }
    else for(int e=0;e<c;e++) if(!add(place[e]*262144+id))goto failed;
  }
  recur<T>(dep+1,a+1,x|(1ULL<<a),j);
  failed:;
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);d=atoi(argv[2]);w=atoi(argv[3]);t=w-d/2+1;limit=atoi(argv[4]);
 code.push_back(0);U x;string s;
 while(cin>>s)if(s[0]!='$'){
  x=stoull(s,0,16); if(popcount(x)!=w || x>>n)return 2;
  code.push_back(x);int k=0;for(U z=x;z;z&=z-1)place[k++]=countr_zero(z);
  auto put=[&](int id){if(owner[id])exit(3);owner[id]=code.size()-1;};
  for(int a=0;a<w;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
   int id=(place[c]*64+place[b])*64+place[a];if(t==3)put(id);else for(int e=0;e<c;e++)put(place[e]*262144+id);
  }
 }
 if(t==3)recur<3>(0,0,0,0);else if(t==4)recur<4>(0,0,0,0);else return 4;
 cerr<<n<<","<<d<<","<<w<<" "<<code.size()-1<<" hits "; for(int z=0;z<=limit;z++)cerr<<freq[z]<<" ";cerr<<clock()*1./CLOCKS_PER_SEC<<endl;
 if(argc>5)for(auto c:alt){cout<<hex<<c.x<<dec;for(int j=0;j<c.k;j++)cout<<" "<<c.h[j];cout<<"\n";}
}
