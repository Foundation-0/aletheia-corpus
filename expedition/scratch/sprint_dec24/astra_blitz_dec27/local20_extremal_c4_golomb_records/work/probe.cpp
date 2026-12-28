#include<bits/stdc++.h>
using namespace std;
using B=bitset<256>;
const int N=256;
B a[N],c[N],all;
int n,m;
void readg(string g){
 n=(g[2]-63)*64+g[3]-63;m=0;all.reset();
 int k=0;
 for(int i=0;i<n;i++){
  a[i].reset();all.set(i);
  for(int j=0;j<i;j++,k++)if(((g[4+k/6]-63)>>(5-k%6))&1)
   a[i].set(j),a[j].set(i),m++;
 }
}
#define each(x,S) for(int x=(S)._Find_first();x<N;x=(S)._Find_next(x))
int freq[N],co[N][N];
void dfs(B cand,int d){
 freq[d]++;
 each(i,cand){cand.reset(i); dfs(cand&c[i],d+1);}
}
void calc(){
 for(int i=0;i<n;i++){ c[i]=all&~a[i];c[i].reset(i);each(j,a[i]) c[i]&=~a[j];}
}
int main(){
 string g; while(cin>>g){
 readg(g); calc();memset(freq,0,sizeof(freq));dfs(all,0);
 int t[20]={};
 for(int i=0;i<n;i++){each(j,c[i]) if(j<i){int w=0; each(k,a[i]) w+=(a[k]&a[j]).count(); t[min(w,19)]++;}}
 cout<<n<<" "<<m<<"   ";for(int i=3;freq[i];i++) cout<<i<<":"<<freq[i]<<" ";
 cout<<"    ";for(int i=0;i<=5;i++)cout<<i<<":"<<t[i]<<" "; cout<<endl;
 }
}
