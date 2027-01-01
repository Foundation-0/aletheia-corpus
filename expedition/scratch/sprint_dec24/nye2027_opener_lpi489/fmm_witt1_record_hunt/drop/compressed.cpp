// Construct paths through the ordinary 125-term algorithm by projecting one
// input slice at a time and row-reducing equal-factor groups over F2.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<unsigned,3>;
using V=vector<T>;
using Op=pair<V,V>;
using Path=vector<Op>;
using U=uint64_t;
static U state;
static inline U rand64(){U z=(state+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
static inline int randn(int n){return ((U)(uint32_t)rand64()*n)>>32;}
int t,u,v;
struct Scheme{
 V s;Path p;
 int peak;
 bool save;
 void record(V a,V b){
   if(save)p.emplace_back(move(a),move(b));
 }
 // RREF the factors in leg x by pair flips. If the pivot term
 // vanishes restart RREF because an earlier pivot may have vanished.
 void rref(unsigned mask,int x,int y){
   for(;;){
     vector<int> idx;
     int m=s.size();for(int k=0;k<m;k++)if(s[k][t]==mask)idx.push_back(k);
     bool again=false;int r=0;
     for(int bit=0;bit<25&&!again;bit++){
       int q=r;
       while(q<(int)idx.size()&&!(s[idx[q]][x]&(1u<<bit)))q++;
       if(q==(int)idx.size())continue;
       swap(idx[q],idx[r]);int i=idx[r++];
       for(int j:idx)if(i!=j&&(s[j][x]&(1u<<bit))){
          T a=s[i],b=s[j];
          s[j][x]^=s[i][x];s[i][y]^=s[j][y];
          if(!s[j][x]||!s[i][y]){
             V keep;
             if(s[i][y])keep.push_back(s[i]);
             if(s[j][x])keep.push_back(s[j]);
             record({a,b},keep);
             s.erase(s.begin()+max(i,j));s.erase(s.begin()+min(i,j));
             for(T z:keep)s.push_back(z);
             again=true;break;
          }
          if(save)record({a,b},{s[i],s[j]});
       }
     }
     if(!again)break;
   }
 }
 void reduce(unsigned mask,bool finish=false){
   rref(mask,u,v);rref(mask,v,u);if(finish)rref(mask,u,v);
 }

 void simplify(unsigned avail,int w){
   for(int step=0;step<500;step++){
     int z[300],n=0;
     for(int k=0;k<(int)s.size();k++)if(s[k][t]&avail)z[n++]=k;
     int best=0,I=0,H=0;T X{},Y{};
     for(int l=0;l<n;l++){
       int i=z[l];T a=s[i];
       for(int h=0;h<l;h++){
         int j=z[h];T b=s[j];
         if(a[0]!=b[0]&&a[1]!=b[1]&&a[2]!=b[2])continue;
         int c=a[0]==b[0]?0:a[1]==b[1]?1:2;
         for(int q=1;q<=2;q++){
           int x=(c+q)%3,y=3-c-x;
           int m=a[x]^b[x],r=b[y]^a[y];
           int score=(__builtin_popcount(a[x])-__builtin_popcount(m))*(x==t?w:1)+(__builtin_popcount(b[y])-__builtin_popcount(r))*(y==t?w:1);
           if(!m||!r)score+=1000;
           if(score>best||(score>0&&score==best&&randn(3)==0)){
              best=score;I=i;H=j;X=a;Y=b;X[x]=m;Y[y]=r;
           }
         }
       }
     }
     if(!best)break;
     V keep;if(X[0]&&X[1]&&X[2])keep.push_back(X);if(Y[0]&&Y[1]&&Y[2])keep.push_back(Y);
     record({s[I],s[H]},keep);
     s.erase(s.begin()+max(I,H));s.erase(s.begin()+min(I,H));
     for(auto x:keep)s.push_back(x);
   }
 }
 void extract(int b){
   unsigned bit=1u<<b;
   set<unsigned> masks;
   for(;;){
     int i=0;
     while(i<(int)s.size()&&(!(s[i][t]&bit)||s[i][t]==bit))i++;
     if(i==(int)s.size())break;
     T z=s[i],q=z;q[t]=bit;s[i][t]^=bit;
     unsigned rem=s[i][t];masks.insert(rem);
     record({z},{s[i],q});
     s.push_back(q);peak=max(peak,(int)s.size());
     // Pair reductions to keep the path short and peak term count small.
     bool change=true;while(change){
       change=false;
       for(int k=0;k<(int)s.size()&&!change;k++)if(s[k][t]==bit||s[k][t]==rem)
         for(int j=0;j<k;j++)if(s[j][t]==s[k][t]&&(s[k][u]==s[j][u]||s[k][v]==s[j][v])){
            T a=s[j],d=s[k];int w=a[u]==d[u]?v:u;
            s[j][w]^=d[w];s.erase(s.begin()+k);
            if(s[j][w])record({a,d},{s[j]});else{record({a,d},{});s.erase(s.begin()+j);}
            change=true;break;
         }
     }
   }
   reduce(bit,true);
   for(unsigned m:masks){int c=0;for(auto&a:s)c+=a[t]==m;if(c>=3)reduce(m);}
   int z=0;
   for(auto&a:s)if(a[t]==bit){assert(__builtin_popcount(a[u])==1&&__builtin_popcount(a[v])==1);z++;}
   assert(z==5);
 }
};
V read(const string&file){
 ifstream f(file);int n,m;f>>n>>m>>m>>m;
 assert(f&&n<=96);V s(n);for(auto&z:s)for(auto&a:z)f>>a;assert(f);return s;
}
void print(ostream&f,const V&a){
 bool comma=false;f<<"[";for(auto z:a){if(comma)f<<",";comma=true;f<<"["<<z[0]<<","<<z[1]<<","<<z[2]<<"]";}f<<"]";
}

using Move=array<int,3>;
vector<Move> ops;
void compress(int x,int y,int z,int w,Path& p,Path& log){
 for(int k:{0,2}){
    array<int,2> id[3];
    int first=t==0?0:t==1?1:0,second=t==0?1:2;
    id[first]={x,y};id[second]={z,w};id[3-first-second]={k,k+1};
    vector<T> a;
    for(int i:id[0])for(int j:id[1])for(int l:id[2])a.push_back({1u<<(5*i+j),1u<<(5*j+l),1u<<(5*i+l)});
    for(auto [i,j,r]:ops){
       auto c=a[i],d=a[j];
       if(r<0){
          int b=0;while(c[b]==d[b])b++;c[b]^=d[b];
          p.push_back({{a[i],a[j]},{c}});
       }else{
          int b=(r+1)%3,e=(r+2)%3;
          c[b]^=d[b];d[e]^=a[i][e];
          p.push_back({{a[i],a[j]},{c,d}});a[i]=c;a[j]=d;
       }
       log.push_back(p.back());
    }
 }
}
int main(int argc,char**argv){
 assert(argc==5);ifstream f0("small.moves");int m;f0>>m;assert(m==8);ops.resize(m);for(auto& z:ops)for(auto& a:z)f0>>a;assert(f0);
 string file=argv[1];U seed=state=stoull(argv[2]);
 int tries=stoi(argv[3]);string out=argv[4];
 V start=read(file);int peak=1000,length=1<<30,axis=-1;vector<int> best;
 Path cert;
 for(t=0;t<3;t++){
   u=(t+1)%3;v=(t+2)%3;
   for(int rep=0;rep<tries;rep++){
      Scheme g{start,{},(int)start.size(),true};
      vector<int> order;
      unsigned avail=(1u<<25)-1;
      Path log;int compressed=0,reducedPeak=125;unsigned reserved=0;int w=1+rep%9;while(avail){
         g.simplify(avail,w);
         vector<pair<double,int>> a;
         for(int b=0;b<25;b++)if(avail&(1u<<b)){
           int deg=0,single=0;
           for(T z:g.s)if((z[t]>>b)&1){if(z[t]==(1u<<b))single++;else deg++;}
           a.emplace_back(deg-0.45*single+randn(1000)*(rep%8)*0.001,b);
         }
         int b=min_element(a.begin(),a.end())->second;
         order.push_back(b);avail^=1u<<b;
         g.peak=g.s.size();g.extract(b);
         reducedPeak=max(reducedPeak,g.peak-compressed);
         if(reducedPeak>peak)break;
         for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(i!=b/5&&j!=b%5){
           unsigned u=(1u<<b)|(1u<<(5*i+j))|(1u<<(5*i+b%5))|(1u<<(5*(b/5)+j));
           if(((reserved|avail)&u)==0){
             reserved|=u;
             compressed+=2;
             compress(i,b/5,j,b%5,g.p,log);
           }
         }
      }
      g.peak=reducedPeak;
      if(g.peak>peak)continue;
      for(auto k=log.rbegin();k!=log.rend();k++)g.record(k->second,k->first);
      assert(g.s.size()==125);
      if(g.peak<peak||int(g.p.size())<length){
        peak=g.peak;length=g.p.size();axis=t;best=order;cert=g.p;
      }
   }
 }
 ofstream f(out);assert(f);
 f<<"{\"source\":\""<<file<<"\",\"seed\":"<<seed<<",\"trials_per_axis\":"<<tries<<",\"axis\":"<<axis<<",\"peak\":"<<peak<<",\"order\":[";
 for(int h=0;h<25;h++)f<<(h?",":"")<<best[h];
 f<<"],\"steps\":[";
 bool comma=false;int cancel=0;
 for(auto&[a,b]:cert){
    if(comma)f<<",";comma=true;f<<"[";print(f,a);f<<",";print(f,b);f<<"]";
    cancel+=b.empty();
 }
 f<<"]}\n";
 cout<<file<<" -> standard peak="<<peak<<" moves="<<length<<" axis="<<axis<<" cancellations="<<cancel<<endl;
}
