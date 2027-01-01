#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<unsigned,3>;
using V=vector<T>;
struct Op{V before,after;int delta;};
struct DAG{vector<Op> p;vector<vector<int>> succ;vector<int> indeg;int r;};
void readfile(DAG&g,string name){
 ifstream f(name);int n;f>>n;assert(f);
 while(n--){
   int a,b;f>>a>>b;Op o{V(a),V(b),b-a};
   for(auto&x:o.before)for(auto&v:x)f>>v;
   for(auto&x:o.after)for(auto&v:x)f>>v;
   assert(f);g.p.push_back(o);
 }
}
void graph(DAG&g,string source){
 int n=g.p.size();g.succ.resize(n);g.indeg.resize(n);
 map<T,vector<int>> owner;
 int d;ifstream f(source);f>>g.r>>d>>d>>d;assert(f);
 for(int i=0;i<g.r;i++){T x;for(auto&v:x)f>>v;owner[x].push_back(-1);}
 for(int i=0;i<n;i++){
   auto&o=g.p[i];
   for(T x:o.before){
      auto &a=owner[x];assert(!a.empty());int j=a.back();a.pop_back();
      if(j>=0){g.succ[j].push_back(i);g.indeg[i]++;}
   }
   for(T x:o.after)owner[x].push_back(i);
 }
}
int main(int argc,char**argv){
 assert(argc==7);DAG g;readfile(g,argv[1]);readfile(g,argv[2]);graph(g,argv[3]);
 int n=g.p.size(),best=g.r,r0=g.r;
 vector<int> winner;
 for(int i=0;i<n;i++){winner.push_back(i);r0+=g.p[i].delta;best=max(best,r0);}

 mt19937 rng(stoul(argv[4]));
 for(int trial=0;trial<stoi(argv[5]);trial++){
   vector<int> left=g.indeg,ready[3],path;
   int r=g.r,high=r;
   for(int i=0;i<n-3;i++)if(!left[i])ready[g.p[i].delta+1].push_back(i);
   while(int(path.size())<n-3){
     int t=!ready[0].empty()?0:!ready[1].empty()?1:2;
     auto&q=ready[t];assert(!q.empty());
     int k=rng()%q.size();
     if(t==2){
       int score=-1000000;
       for(int j=0;j<(int)q.size();j++){
         int s=int(rng()%(1+trial%60));
         for(int h:g.succ[q[j]])s+=(left[h]==1?9:0)+(1-g.p[h].delta)*6;
         if(trial==0)s=-q[j];
         else if(trial%5==1)s-=q[j]*20;
         else if(trial%5==2)s-=q[j];
         else if(trial%5==3)s-=q[j]/5;
         else if(trial%5==4)s-=q[j]/15;
         if(s>score)score=s,k=j;
       }
     }
     int i=q[k];q[k]=q.back();q.pop_back();
     path.push_back(i);r+=g.p[i].delta;high=max(high,r);
     if(high>=best)break;
     for(int j:g.succ[i])if(!--left[j]&&j<n-3)ready[g.p[j].delta+1].push_back(j);
   }
   if(high<best){
      assert(r==96&&int(path.size())==n-3);
      for(int i=n-3;i<n;i++)path.push_back(i);
      best=high;winner=path;
   }
 }
 ofstream f(argv[6]);assert(f);
 f<<best<<" "<<n<<"\n";for(int i:winner)f<<i<<" ";f<<"\n";
 cout<<argv[3]<<" peak="<<best<<" n="<<n<<endl;
}
