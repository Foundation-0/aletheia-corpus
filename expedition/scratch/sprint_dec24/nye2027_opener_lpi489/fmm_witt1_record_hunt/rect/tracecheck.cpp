#include <bits/stdc++.h>
#include <cassert>
using namespace std;
using T=array<int,3>;
using S=vector<T>;
S load(string path){ifstream f(path);int r,m,n,p;f>>r>>m>>n>>p;assert(m==4&&n==4&&p==5);S s(r);for(auto &x:s)f>>x[0]>>x[1]>>x[2];assert(f);return s;}
void flip(S&s,int i,int j,int t){
 assert(i!=j&&s[i][t]==s[j][t]);int b=(t+1)%3,c=(t+2)%3;
 s[i][b]^=s[j][b];s[j][c]^=s[i][c];assert(s[i][b]&&s[j][c]);
}
int main(){
 auto s=load("445.in");ifstream in("scratch/trace.log");string line;
 ofstream out("445.path.json");
 out<<"{\"input\":\"445.in\",\"output\":\"runs/r1_445_0_0002.in.json\",\"seed\":20274450,\"restart_step\":70000000,\"flips\":[";
 int count=0;
 while(getline(in,line)){
  if(line.rfind("RED ",0)==0){
   int i,j,t;istringstream f(line.substr(4));f>>i>>j>>t;assert(f);
   assert(s[i][(t+1)%3]==s[j][(t+1)%3]&&s[i][(t+2)%3]==s[j][(t+2)%3]);s[i][t]^=s[j][t];assert(s[i][t]);s[j]=s.back();s.pop_back();
   out<<"],\"merge_swap_pop\":["<<i<<","<<j<<","<<t<<"]}\n";
   assert(s==load("runs/r1_445_0_0002.in"));assert(count==109709);cout<<"replayed "<<count<<" flips, one reduction to "<<s.size()<<endl;return 0;
  }
  int i,j,t;istringstream f(line);if(!(f>>i>>j>>t))continue;
  flip(s,i,j,t);if(count++)out<<",";out<<"["<<i<<","<<j<<","<<t<<"]";
 }
 return 1;
}
