#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=vector<int>;
int g=8,q=7,w=8,n=56,r=0,order=56,ext=0;
using Key=array<int,70>;
vector<Key> keys;
vector<U> reps;
int pc(U x){return __builtin_popcountll(x);}
U trans(U x){
 U y=x>>n; x&=(1ULL<<n)-1;
 U e=ext?(1ULL<<ext)-1:0;
 y=(y&~e)|(ext?(((y<<1)&e)|((y>>(ext-1))&1)):0);
 return (x>>1)|((x&1)<<(n-1))|(y<<n);
}
unordered_map<U,int> tags;
int tag(U x){
 if(tags.count(x))return tags.at(x);
 static int nextTag=0; int number=++nextTag;
 for(int i=0;i<order;i++){tags[x]=number;x=trans(x);}
 return number;
}
U fixpoint;
int pow2(int p){return p==0?0:1+pow2(p>>1);}
void add(U x){
 U y=x;
 for(int i=1;i<order;i++){y=trans(y);if(((y&1)&&y<=x)||pc(x&y)>w-5)return;}
 if(fixpoint){y=x;for(int i=0;i<order;i++){if(pc(fixpoint&y)>3)return;y=trans(y);}}
 Key z{};int cnt=0;
 for(U a=x;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)for(U c=b&(b-1);c;c&=c-1){
   U t=(a&-a)|(b&-b)|(c&-c);
   if(w==7)z[cnt++]=tag(t);
   else for(U d=c&(c-1);d;d&=d-1)z[cnt++]=tag(t|(d&-d));
 }
 keys.push_back(z);reps.push_back(x);
}
U fix;
void generate(){
 vector<vector<U>> v(g);
 for(int i=0;i<g;i++)for(int j=1;j<(1<<q);j++)if(pc(j)<=4){
   U m=0;for(int h=0;h<q;h++)if((j>>h)&1)m|=1ULL<<(i+h*g);
   v[i].push_back(m);
 }
 for(U e=0;e<(1U<<r);e++)if(pc(e)<=3){
   int old=reps.size();
   for(int j=1;j<g;j++)for(int k=j+1;k<g;k++)
    for(U a:v[0])if(pc(a)>=2&&pc(a)<=3)
    for(U b:v[j])if(pc(b)>=2&&pc(b)<=3)
    for(U c:v[k])if(pc(c)>=2&&pc(c)<=3&&pc(a|b|c)+pc(e)==w){
      U x=(a|b|c)|(e<<n);
      if(x&1)add(x);
    }
   cerr<<e<<" -> "<<reps.size()-old<<endl;
 }
 cerr<<reps.size()<<" candidates "<<tags.size()<<" tags\n";
}
int main(int argc,char**argv){
 fixpoint=stoull(argv[7],nullptr,16);r=stoi(argv[1]);ext=stoi(argv[2]);generate();int target=stoi(argv[3]),steps=stoi(argv[4]);mt19937 rng(stoul(argv[5]));
 const int m=reps.size(),B=(m+63)/64;
 int T=0;for(auto &k:keys)for(int z:k)T=max(T,z);
 cerr<<"T "<<T<<" bytes "<<8LL*B*m<<endl;
 vector<vector<U>> masks(T+1,vector<U>(B)),adj(m,vector<U>(B));
 for(int i=0;i<m;i++)for(int z:keys[i])masks[z][i/64]|=1ULL<<(i%64);
 int minD=m,maxD=0;long long sum=0;
 for(int i=0;i<m;i++){
  auto &f=adj[i];for(int z:keys[i])for(int j=0;j<B;j++)f[j]|=masks[z][j];
  int d=0;for(U &b:f)b=~b,d+=pc(b);
  if(m%64)f.back()&=(1ULL<<(m%64))-1;
  minD=min(d,minD);maxD=max(d,maxD);sum+=d;
 }
 cerr<<"degrees "<<minD<<" "<<sum/m<<" "<<maxD<<endl;
 vector<V> classes(256);V cl(m);
 for(int i=0;i<m;i++){
  int v=0;for(int j=0;j<8;j++)if(reps[i]&(0x01010101010101ULL<<j))v|=1<<j;
  int c=v;for(int j=1;j<8;j++)c=min(c,((v<<j)&255)|(v>>(8-j)));
  classes[c].push_back(i);cl[i]=c;
 }
 vector<pair<int,int>> pairs;
 for(int c=0;c<256;c++)if(classes[c].size()){
  int p=pairs.size();
  for(int i:classes[c])for(int j:classes[c])if(j>i&&(adj[i][j/64]>>(j%64)&1))pairs.push_back({i,j});
  cerr<<c<<" size "<<classes[c].size()<<" paired "<<pairs.size()-p<<endl;
 }
 int best=0;ofstream logf(string(argv[6])+".hits");set<V> found;
 vector<U> avail(B);
 for(int iter=0;iter<steps;iter++){
  auto [pa,pb]=pairs[rng()%pairs.size()];
  V current={pa,pb};
  for(int j=0;j<B;j++)avail[j]=adj[pa][j]&adj[pb][j];
  if(target>=9){
   int z=0;for(int count=0;count<100;count++){
    auto [a,b]=pairs[rng()%pairs.size()];
    if(!(avail[a/64]>>(a%64)&1)||!(avail[b/64]>>(b%64)&1))continue;
    current.push_back(a);current.push_back(b);
    for(int j=0;j<B;j++)avail[j]&=adj[a][j]&adj[b][j];
    if(++z>=target-8)break;
   }
   if(!z)continue;
  }
  for(;;){
   int tot=0;for(U u:avail)tot+=pc(u);
   if(!tot)break;
   if(tot<=120){
    V ids;for(int t=0;t<B;t++)for(U u=avail[t];u;u&=u-1)ids.push_back(t*64+__builtin_ctzll(u));
    auto rec=[&](auto &&self,V &list)->bool{
     if((int)current.size()>=target-1){
       V copy=current;sort(copy.begin(),copy.end());if(found.insert(copy).second){for(int i:copy)logf<<hex<<reps[i]<<" ";logf<<endl;}
     }
     if((int)current.size()>best){
       best=current.size();cerr<<"best "<<best<<" iter "<<iter<<endl;
       ofstream f(argv[6]);for(int i:current)f<<hex<<reps[i]<<"\n";if(best>=target)return true;
     }
     while((int)(current.size()+list.size())>=target-1&&list.size()){
      int a=list.back();list.pop_back();V sub;
      for(int b:list)if(adj[a][b/64]>>(b%64)&1)sub.push_back(b);
      current.push_back(a);if(self(self,sub))return true;current.pop_back();
     }
     return false;
    };
    if(rec(rec,ids))return 0;break;
   }
   int k=rng()%tot,j=0;while(k>=pc(avail[j]))k-=pc(avail[j++]);U u=avail[j];while(k-->0)u&=u-1;
   int p=j*64+__builtin_ctzll(u);
   current.push_back(p);for(int t=0;t<B;t++)avail[t]&=adj[p][t];
  }
 }
}
