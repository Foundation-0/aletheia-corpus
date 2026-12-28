#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Bag {
 vector<int> v,p;
 void init(int n){p.assign(n,-1);}
 void add(int i) {p[i]=v.size();v.push_back(i);}
 void del(int i) {int k=p[i];p[v.back()]=k;v[k]=v.back();v.pop_back();p[i]=-1;}
 int draw(mt19937 &g){return v[g()%v.size()];}
};
int main(int argc,char**argv){
 int steps=atoi(argv[1]);mt19937 rng(atoi(argv[2]));int stall=atoi(argv[3]),kick=atoi(argv[4]);
 vector<U>x; string s;
 for(ifstream f("start");f>>s;)if(s[0]!='$')x.push_back(stoull(s,0,16));
 int m=x.size();
 while(getline(cin,s))x.push_back(stoull(s,0,16));
 int n=x.size(); if(n>50000)return 2;
 vector<vector<int>> e(n);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(popcount(x[i]&x[j])>=4){e[i].push_back(j);e[j].push_back(i);}
 vector<int> cnt(n),in(n),ban(n),id(n),best(n);
 Bag q[3],diff;
 for(auto&b:q)b.init(n);
 diff.init(n);
 for(int i=0;i<n;i++)q[0].add(i);
 int size=0;
 auto mark=[&](int i,int d){
  if(d>0)q[0].del(i); else q[0].add(i);
  size+=d; in[i]=d>0;
  if(in[i]!=best[i])diff.add(i); else diff.del(i);
  for(int j:e[i]){
    int &k=cnt[j];if(k<3)q[k].del(j);k+=d;id[j]^=i;if(k<3)q[k].add(j);
  }
 };
 for(int i=0;i<m;i++)mark(i,1);
 int optimum=m-1,stale=0;
 for(int r=1;r<=steps;r++){
   while(!q[0].v.empty())mark(q[0].draw(rng),1);
   if(size>optimum || (size==optimum && r%500==0)){
     best=in;optimum=size;
     diff.v.clear();stale=0;
     if(size>m)cerr<<m<<" -> "<<optimum<<" at "<<r<<endl;
     ofstream out("win");for(int i=0;i<n;++i)if(best[i])out<<hex<<x[i]<<'\n';
   }
   if(++stale>stall || size<optimum-1){
     auto restore=diff.v;
     for(int i:restore)if(!best[i])mark(i,-1);
     for(int i:restore)if(best[i])mark(i,1);
     stale=0;
   }
   if(!q[1].v.empty() && (q[2].v.empty() || (size<optimum && rng()%400) || rng()%kick)){
     int i;
     for(int t=0;t<15;++t){i=q[1].draw(rng); if(ban[i]<r)break;}
     int j=id[i];mark(j,-1);ban[j]=r+30;mark(i,1);
   }else if(!q[2].v.empty()){
     int i=q[2].draw(rng);
     for(int j:e[i])if(in[j]){mark(j,-1);ban[j]=r+12;}
     mark(i,1);
   }else break;
 }
}
