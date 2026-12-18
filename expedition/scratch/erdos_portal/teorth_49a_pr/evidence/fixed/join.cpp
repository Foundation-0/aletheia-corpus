#include<bits/stdc++.h>
using namespace std;
struct L {int e,x;};
vector<int> idx[32768];
vector<L> prevs,cand;
bool R[10][10][10];
inline bool bad(int e,int f,int g){return R[e/10][f/10][g/10]&&(!R[e%10][f%10][g%10]||(e%10==f%10&&f%10==g%10));}
inline bool ok2(int i,int j,int a,int b){
 auto [e,x]=cand[i];auto [f,y]=cand[j];
 if((!(x&~y)&&bad(e,e,f))||(!(y&~x)&&bad(f,f,e)))return false;
 int z=x&y,m=32767^(x|y);
 for(int s=m;;s=(s-1)&m){
  for(int t:idx[z|s])if(t!=a&&t!=b&&bad(e,f,prevs[t].e))return false;
  if(!s)break;
 }
 return true;
}
inline bool ok3(int i,int j,int k){
 auto [e,x]=cand[i];auto [f,y]=cand[j];auto [g,z]=cand[k];
 return ((x&y&~z)|(z&(x^y)))||!bad(e,f,g);
}
using Key=array<int,5>;
map<Key,long long> totals;
long long tries[4],kept[4];
void run(int a,int b,vector<int>&v){
 int n=v.size();
 if(n<(b==-1?2:3))return;
 vector<char> mat(n*n);
 for(int i=1;i<n;i++)for(int j=0;j<i;j++){
   if(b==-1)tries[2]++;else tries[3]+=j;
   if(!ok2(v[i],v[j],a,b))continue;
   mat[n*i+j]=1;
   if(b<0){
     kept[2]++;totals[{prevs[a].e,-1,cand[v[i]].e,cand[v[j]].e,-1}]++;
   }else for(int k=0;k<j;k++)if(mat[n*i+k]&&mat[n*j+k]&&ok3(v[i],v[j],v[k])){
     kept[3]++;totals[{prevs[a].e,prevs[b].e,cand[v[i]].e,cand[v[j]].e,cand[v[k]].e}]++;
   }
 }
}
int main(int argc,char**argv){
 ifstream f("../teorth_c49a/gupta.txt");
 int n,nt,m;f>>n>>nt;
 for(int i=0,s,t,u;i<nt;i++){f>>s>>t>>u;R[s][t][u]=1;}
 f>>m;
 for(int i=0,s,t,c,w;i<m;i++){f>>s>>t>>c;int e=s*10+t;while(c--){f>>w;idx[w].push_back(prevs.size());prevs.push_back({e,w});}}
 if(argc>1){
   memset(R,0,sizeof R);ifstream h(argv[1]);int s,t,u;while(h>>s>>t>>u)R[s][t][u]=1;
 }
 map<pair<int,int>,int> dict;
 int a,b,e,w;
 map<int,set<int>> A;
 map<pair<int,int>,set<int>> B;
 while(cin>>e>>w>>a>>b){
   int id=dict.emplace(make_pair(e,w),cand.size()).first->second;
   if(id==cand.size())cand.push_back({e,w});
   if(b<0)A[a].insert(id);else B[minmax(a,b)].insert(id);
 }
 for(auto&[i,P]:A){
   vector<int> v(P.begin(),P.end());run(i,-1,v);
   for(auto&[j,Q]:A)if(i<j&&P.size()+Q.size()>=3)B[{i,j}];
 }
 for(auto&[ab,T]:B){
   auto [a,b]=ab;
   T.insert(A[a].begin(),A[a].end());T.insert(A[b].begin(),A[b].end());
   vector<int> v(T.begin(),T.end());run(a,b,v);
 }
 cerr<<"one-two "<<tries[2]<<" valid "<<kept[2]<<"; two-three "<<tries[3]<<" valid "<<kept[3]<<"\n";
 for(auto&[key,c]:totals){for(int x:key)cout<<x<<" ";cout<<c<<"\n";}
}
