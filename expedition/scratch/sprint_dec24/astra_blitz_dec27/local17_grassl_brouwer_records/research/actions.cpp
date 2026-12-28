#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using V=vector<int>;
int g=8,q=7,w=8,n=56,r=0,order=56,ext=0;
using Key=array<int,70>;
vector<Key> keys;
vector<U> reps;
int pc(U x){return __builtin_popcountll(x);}

int mode; int perm[56][64];
int gf(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a*=2;if(a&8)a^=11;}return z;}
void initPerm(){
 for(int i=0;i<56;i++){
  int a=i%8,b=i/8,l=1;for(int j=0;j<b;j++)l=gf(l,2);
  for(int x=0;x<56;x++){
   int h=x%8,j=x/8;
   int z=0;
   if(mode==1)z=h^a;
   if(mode==2)z=gf(h,l)^a;
   if(mode==3)z=(h+a)%8;
   if(mode==4)z=((h^a)&4)|((h+a)&3);
   if(mode==5)z=((h^a)&4)|(((a&4)?a-h:a+h)&3);
   if(mode==6)z=((h^a)&4)|(((a&4)?a-h+((h&4)?2:0):a+h)&3);
   perm[i][x]=z+8*((j+b)%7);
  }
  for(int x=0;x<r;x++)perm[i][56+x]=56+(ext?((x+a)%ext):x);
 }
}
U act(U x,int i){U y=0;while(x){y|=1ULL<<perm[i][__builtin_ctzll(x)];x&=x-1;}return y;}
unordered_map<U,int> tags;
int tag(U x){
 if(tags.count(x))return tags.at(x);
 static int nextTag=0; int number=++nextTag;
 for(int i=0;i<order;i++){tags[act(x,i)]=number;}
 return number;
}
U fixpoint;
int pow2(int p){return p==0?0:1+pow2(p>>1);}
void add(U x){
 U y=x;
 for(int i=1;i<order;i++){y=act(x,i);if(((y&1)&&y<=x)||pc(x&y)>w-5)return;}
 if(fixpoint){y=x;for(int i=0;i<order;i++){if(pc(fixpoint&y)>3)return;y=act(x,(i+1)%order);}}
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
 fixpoint=stoull(argv[7],nullptr,16);r=stoi(argv[1]);ext=stoi(argv[2]);mode=stoi(argv[8]);initPerm();generate();int target=stoi(argv[3]),steps=stoi(argv[4]);mt19937 rng(stoul(argv[5]));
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
 int best=0;V sol; set<V> found; ofstream logf(string(argv[6])+".hits");
 for(int iter=0;iter<steps;iter++){
  V current;
  if(iter%4&&sol.size()>3){
    current=sol;shuffle(current.begin(),current.end(),rng);
    current.resize(rng()%(current.size()-2)+1);
  }
  vector<U> avail(B,~U(0));
  if(m%64)avail.back()&=(1ULL<<(m%64))-1;
  for(int i:current)for(int j=0;j<B;j++)avail[j]&=adj[i][j];
  for(;;){
   int tot=0;for(U u:avail)tot+=pc(u);
   if(!tot)break;
   int tries=min({tot,1+int(rng()%10),iter%3?10:2}),deg=-1,pick=-1;
   while(tries--){
    int k=rng()%tot,j=0;while(k>=pc(avail[j]))k-=pc(avail[j++]);U u=avail[j];while(k-->0)u&=u-1;
    int p=j*64+__builtin_ctzll(u),d=0;
    for(int t=0;t<B;t++)d+=pc(avail[t]&adj[p][t]);
    if(d>deg)deg=d,pick=p;
   }
   current.push_back(pick);for(int j=0;j<B;j++)avail[j]&=adj[pick][j];
  }
  if(current.size()>=target-1){V copy=current;sort(copy.begin(),copy.end());if(found.insert(copy).second){for(int i:copy)logf<<hex<<reps[i]<<" ";logf<<endl;}}
  if((int)current.size()>best){
    best=current.size();cerr<<"best "<<best<<" iter "<<iter<<endl;
    ofstream f(argv[6]);for(int i:current)f<<hex<<reps[i]<<"\n";
    sol=current;if(best>=target)return 0;
  }else if(best==(int)current.size()||rng()%40==0)sol=current;
 }
}
