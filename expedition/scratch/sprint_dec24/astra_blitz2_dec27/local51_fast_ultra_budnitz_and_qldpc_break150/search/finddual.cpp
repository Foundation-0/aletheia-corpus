#include <bits/stdc++.h>
using namespace std;
constexpr int m=592,n=1332;
int h[m][6],deg[n],rev[n][3],hit[n],used[n],odd[m],processed[m],Nodd;
bitset<m> adj[m];
vector<int> path;
void toggle(int q){
 for(int k=0;k<deg[q];k++){
   int i=rev[q][k];
   odd[i]^=1;
   Nodd+=odd[i]?1:-1;
 }
}
long long num=0;
bool dfs(vector<int> &oddset,int left,int parity){
 num++;
 if(Nodd==0)return parity;
 if(left<=0||Nodd>3*left)return false;
 int i=-1,cost=10,lower=0;
 bitset<m> seen;
 for(int j:oddset)if(odd[j]){
    if(!seen[j]){
      seen|=adj[j];lower++;
      if(lower>left)return false;
    }
    int c=0;for(int q:h[j])c+=!used[q];
    if(c<cost)cost=c,i=j;
 }
 if(!cost)return false;
 int banned[6],L=0;
 for(int q:h[i])if(!used[q]){
   used[q]=1;banned[L++]=q;
   toggle(q);
   if(Nodd<=3*(left-1)){
    vector<int> next;
    for(int j:oddset)if(odd[j])next.push_back(j);
    for(int z=0;z<deg[q];z++)if(odd[rev[q][z]])next.push_back(rev[q][z]);
    path.push_back(q);
    if(dfs(next,left-1,parity^hit[q]))return true;
    path.pop_back();
   }
   toggle(q);
 }
 for(int k=0;k<L;k++)used[banned[k]]=0;
 return false;
}
int main(int argc,char**argv){
 int d=stoi(argv[1]);
 for(int i=0;i<m;i++)for(int &q:h[i]){
    cin>>q;rev[q][deg[q]++]=i;
 }
 for(int q=0;q<n;q++)for(int i=0;i<deg[q];i++)for(int j=0;j<deg[q];j++)adj[rev[q][i]][rev[q][j]]=true;
 int q;
 while(cin>>q)hit[q]=1;
 for(q=0;q<n;q++)if(hit[q]){
   vector<int> oddset(rev[q],rev[q]+deg[q]);
   toggle(q);used[q]=1;path.push_back(q);
   if(dfs(oddset,d-1,1)){for(int x:path)cout<<x<<" ";cout<<endl;break;}
   toggle(q);path.pop_back();
 }
 cerr<<argc<<" "<<num<<endl;
}
