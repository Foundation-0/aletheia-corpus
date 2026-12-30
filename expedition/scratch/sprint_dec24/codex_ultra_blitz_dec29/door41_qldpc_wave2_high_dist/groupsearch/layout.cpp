#include <algorithm>
#include <iostream>
#include <cmath>
#include <random>
#include <vector>
#include <fstream>
#include <string>
using namespace std;
struct Pt {int x,y; double r;};
int dist(Pt a,Pt b){int i=a.x-b.x,j=a.y-b.y;return i*i+j*j+i*j;}
int cost[80][80],G[80][80],adj[80][80],deg[80],loc[80],savep[80];
mt19937 rng(413);
int main(int argc,char **argv){
 string name; int n,h,k;
 int rep=atoi(argv[1]),its=atoi(argv[2]),red=atoi(argv[3]),extra=atoi(argv[4]);
 while(cin>>name>>n>>h>>k){
  fill(deg,deg+80,0);
  for(int i=0;i<80;++i)fill(G[i],G[i]+80,0);
  vector<vector<int>> rows;
  for(int i=0;i<h+k;++i){int m;cin>>m;vector<int> r(m);for(int&v:r)cin>>v;rows.push_back(r);}
  if(!red&&h+k<n){cerr<<"reduced only\n";return 1;}
  for(auto &r:rows)for(int i:r)for(int j:r)if(i!=j&&!G[i][j]++)adj[i][deg[i]++]=j;
  int best=100000;
  for(int trial=0;trial<rep&&best;++trial){
   double a[]={0,0.5,1./3,0.15,0.12},b[]={0,0,1./3,0.25,0.44};
   vector<Pt> all;
   for(int x=-5;x<=5;x++)for(int y=-5;y<=5;y++){
    double i=x-a[trial%5],j=y-b[trial%5]; all.push_back({x,y,i*i+i*j+j*j});
   }
   sort(all.begin(),all.end(),[](Pt x,Pt y){return x.r<y.r;});
   int z=n+extra;
   for(int i=0;i<z;i++){
    loc[i]=i;
    for(int j=0;j<z;j++){
     int d=dist(all[i],all[j]);cost[i][j]=d<=16?0:d-12;
    }
   }
   shuffle(loc,loc+z,rng);
   int score=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(G[i][j])score+=cost[loc[i]][loc[j]];
   double T=12,mult=pow(0.06/12,1./its);
   for(int it=0;it<its&&score;++it,T*=mult){
    int i=rng()%n,j=rng()%z;
    if(i==j)continue;
    auto delta=[&](int i,int j){
     int v=0;
     for(int t=0;t<deg[i];++t){
      int b=adj[i][t];
      v+=cost[loc[j]][loc[b]]-cost[loc[i]][loc[b]];
     }
     return v;
    };
    int d=delta(i,j)+delta(j,i)+(G[i][j]?2*cost[loc[i]][loc[j]]:0);
    if(d<=0||rng()<4294967296.*exp(-d/T)){
     swap(loc[i],loc[j]);score+=d;
     if(best>score){
      best=score;
      if(best==0){
       ofstream f("layouts/"+name);f<<"{\"coordinates\":[";
       for(int x=0;x<n;x++)f<<(x?",[":"[")<<all[loc[x]].x<<","<<all[loc[x]].y<<"]";
       f<<"],\"X\":[";
       for(int r=0;r<h+k;r++){
        if(r==h)f<<"],\"Z\":[";
        f<<((r==0||r==h)?"[":",[");
        bool first=true;
        for(int v:rows[r]){f<<(first?"":",")<<v;first=false;}
        f<<"]";
       }
       f<<"]}\n";
      }
     }
    }
   }
  }
  cout<<name<<" "<<best<<endl;
 }
}
