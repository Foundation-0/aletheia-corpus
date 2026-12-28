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
int pow2(int p){return p==0?0:1+pow2(p>>1);}
void add(U x){
 U y=x;
 for(int i=1;i<order;i++){y=trans(y);if(((y&1)&&y<x))return;}
 reps.push_back(x);return;Key z{};int cnt=0;
 for(U a=x;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)for(U c=b&(b-1);c;c&=c-1){
   U t=(a&-a)|(b&-b)|(c&-c);
   if(w==7)z[cnt++]=tag(t);
   else for(U d=c&(c-1);d;d&=d-1)z[cnt++]=tag(t|(d&-d));
 }
 keys.push_back(z);reps.push_back(x);
}
void generate(){
 vector<vector<U>> v(g);
 for(int i=0;i<g;i++)for(int j=1;j<(1<<q);j++)if(pc(j)<=7){
   U m=0;for(int h=0;h<q;h++)if((j>>h)&1)m|=1ULL<<(i+h*g);
   v[i].push_back(m);
 }
 for(U e=0;e<(1U<<r);e++)if(pc(e)<=3){
   int old=reps.size();
   for(int j=1;j<g;j++)for(int k=j+1;k<g;k++)
    for(U a:v[0])if(true)
    for(U b:v[j])if(true)
    for(U c:v[k])if(pc(a|b|c)+pc(e)==w){
      U x=(a|b|c)|(e<<n);
      if(x&1)add(x);
    }
   cerr<<e<<" -> "<<reps.size()-old<<endl;
 }
 cerr<<reps.size()<<" candidates "<<tags.size()<<" tags\n";
}
int period=56;
U shift(U x,int s){while(s--)x=trans(x);return x;}
U owner[1000000];
vector<vector<U>> lists;
vector<U> base;int K;
U coverage;
int digs[64];
template<class F> void quads(U x,F fn){
 for(U a=x;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)for(U c=b&(b-1);c;c&=c-1)
 for(U d=c&(c-1);d;d&=d-1)fn((a&-a)|(b&-b)|(c&-c)|(d&-d));
}
int rank4(U x){
 int h=0;for(int i=0;i<4;i++){h=(h<<6)|__builtin_ctzll(x);x&=x-1;}return h;
}
int own[1<<24];
U check(U x){
 U c=0;
 quads(x,[&](U t){int z=own[rank4(t)];if(z)c|=U(1)<<(z-1);});return c;
}
vector<U> good;
vector<vector<U>> group;
vector<U> cover;
vector<int> zero;
int step;
U one[1<<24];
void init(int s){
 step=s;group.clear();good.clear();cover.clear();
 memset(one,0,sizeof one);
 for(int i=0;i<(int)base.size();i++){
   U y=base[i];
   for(int j=0;j<56;j++){quads(y,[&](U t){one[rank4(t)]=1ULL<<(i*s+j%s);});y=trans(y);}
 }
 for(U x:reps){
   for(int t=0;t<s;t++,x=trans(x)){
     U c=0;quads(x,[&](U v){c|=one[rank4(v)];});if(pc(c)>K)continue;
     U y=x;bool ok=true;
     for(int j=s;j<56;j+=s){y=shift(y,s);if(pc(x&y)>=4){ok=false;break;}}
     if(!ok)continue;
     good.push_back(x);cover.push_back(c);
   }
 }
}
bool compat(U x,U y){for(int i=0;i<56;i+=step){if(pc(x&y)>=4)return false;y=shift(y,step);}return true;}
int M;
vector<U> result;
bool findset(vector<int>& v,int need){
 if(!need)return true;
 while((int)v.size()>=need){
  int i=v.back();v.pop_back();vector<int> nx;
  for(int j:v)if(compat(good[i],good[j]))nx.push_back(j);
  if(findset(nx,need-1)){result.push_back(good[i]);return true;}
 }
 return false;
}
bool solve(int s){
 init(s);
 int m=base.size()*step;
 vector<int> cnt(K+1);for(U c:cover)cnt[pc(c)]++;
 cerr<<m<<" : ";for(int z:cnt)cerr<<z<<" ";cerr<<endl;
 for(int k=0;k<=K;k++){
  U v=(1ULL<<k)-1;
  while(v<(1ULL<<m)){
    vector<int> ids;
    for(int i=0;i<(int)good.size();i++)if(!(cover[i]&~v))ids.push_back(i);
    result.clear();
    if(findset(ids,k+1)){
      cerr<<"win "<<s<<" "<<k<<endl;
      for(int i=0;i<m;i++)if(!(v>>i&1))result.push_back(shift(base[i/s],i%s));
      cout<<s;for(U y:result)cout<<" "<<hex<<y;cout<<endl;
      return true;
    }
    if(!k)break;
    U h=v&-v,t=v+h;v=t+((t^v)>>2)/h;
  }
 }
 return false;
}
int main(int argc,char**argv){
 r=stoi(argv[1]);ext=stoi(argv[2]);
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int k=j+1;k<8;k++){
  U pool=(((U(1)<<i)|(U(1)<<j)|(U(1)<<k))*0x01010101010101ULL)|(((U(1)<<r)-1)<<56);
  if(i!=0)continue;
  auto rec=[&](auto&& self,U x,U avail,int n)->void{
   if(!n){add(x);return;}
   while(pc(avail)>=n){
    self(self,x|(avail&-avail),avail&(avail-1),n-1);avail&=avail-1;
   }
  };rec(rec,1,pool-1,7);
 }
 sort(reps.begin(),reps.end());reps.erase(unique(reps.begin(),reps.end()),reps.end());
 int m=reps.size(),B=(m+63)/64;
 vector<vector<U>> ban(12500,vector<U>(B));
 cerr<<m<<" words "<<endl;
 for(int i=0;i<m;i++)quads(reps[i],[&](U t){ban.at(tag(t))[i/64]|=1ULL<<(i%64);});
 string line;int l=0;
 while(getline(cin,line)){
  l++;stringstream ss(line);U x;vector<U> v(B,~U(0));if(m%64)v.back()=(1ULL<<(m%64))-1;
  while(ss>>hex>>x)quads(x,[&](U t){auto &b=ban.at(tag(t));for(int i=0;i<B;++i)v[i]&=~b[i];});
  int cnt=0;
  for(int i=0;i<B;i++)for(U y=v[i];y;y&=y-1){U x=reps[i*64+__builtin_ctzll(y)],q=x;do {cnt++;q=trans(q);}while(q!=x);}
  cout<<cnt<<" "<<l<<" "<<line<<endl;
 }
}
