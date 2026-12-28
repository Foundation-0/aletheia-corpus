#include <bits/stdc++.h>
using namespace std;
using L=uint32_t;
int subtab[243][243],lo[19683],hi[19683];
int sum(int a,int b){
 return subtab[lo[a]][lo[b]]+243*subtab[hi[a]][hi[b]];
}
void init(){
 for(int i=0;i<19683;i++)lo[i]=i%243,hi[i]=i/243;
 for(int i=0;i<243;i++)for(int j=0;j<243;j++){
  int c=0;
  for(int k=1;k<243;k*=3)c+=((i/k%3+j/k%3)%3)*k;
  subtab[i][j]=c;
 }
}
int opp[19683];
int norm(int x){return min(x,opp[x]);}
int add(int x,int y){return norm(sum(x,y));}
using V=vector<int>;
long long calls[8];
struct Linear{
 int d,n;
 V forms,helpers;
 L loc[19683]={};
 bool block[19683]={};
 int id[19683]={},stamp=0;
 struct Rule{L a,b;};
 vector<Rule> rules;
 L start,full;
 Linear(int width,const V &t):d(width){
  int x=1;for(int i=0;i<d;i++,x*=3)forms.push_back(x);
  for(int a:t)if(find(forms.begin(),forms.end(),a)==forms.end())forms.push_back(a);
  n=forms.size();start=(1u<<d)-1;full=(1u<<n)-1;
  for(int i=0;i<n;i++){int a=forms[i];loc[a]=1u<<i;block[a]=true;}
  for(int i=1;i<n;i++)for(int j=0;j<i;j++)for(int a:{forms[j],opp[forms[j]]}){
   L b=loc[add(forms[i],a)];
   if(b)rules.push_back({(1u<<i)|(1u<<j),b});
  }
 }
 L close(L have){
  L prev;
  do{
   prev=have;
   for(auto [a,b]:rules)if((a&have)==a)have|=b;
  }while(prev!=have);
  return have;
 }
 bool search(L have,int rem){
  calls[rem]++;
  if(have==full)return true;
  if(rem==0)return false;
  int known[48],k=0;
  for(L a=have;a;a&=a-1)known[k++]=forms[__builtin_ctz(a)];
  for(int a:helpers)known[k++]=a;
  int opt[2048],c=0;
  stamp++;
  for(int i=1;i<k;i++)for(int j=0;j<i;j++)for(int y:{known[j],opp[known[j]]}){
   int a=add(known[i],y);
   if(!block[a]&&id[a]!=stamp)id[a]=stamp,opt[c++]=a;
  }
  L need=full^have;
  for(int j=0;j<c;j++){
   int x=opt[j];block[x]=true;
   L seen=have;
   for(int i=0;i<k;i++)seen|=loc[add(x,known[i])]|loc[add(x,opp[known[i]])];
   if(rem==1&&seen==have)continue;
   size_t prev=rules.size();
   for(L a=need;a;a&=a-1){
    int i=__builtin_ctz(a),f=forms[i];
    L b=(loc[add(x,f)]|loc[add(x,opp[f])])&need;
    if(b)rules.push_back({1u<<i,b});
   }
   helpers.push_back(x);
   if(search(close(seen),rem-1))return true;
   helpers.pop_back();
   rules.resize(prev);
  }
  for(int j=0;j<c;j++)block[opt[j]]=false;
  return false;
 }
 bool solve(int k){return search(close(start),k);}
};
int main(int,char**argv){
 init();
 for(int x=0;x<19683;x++)opp[x]=sum(x,x);
 int idx;
 while(cin>>idx){
  string kind;int n,r;
  for(int i=0,v;i<9;i++)cin>>v;
  cin>>kind>>n>>r; V all[3];
  for(int l=0;l<r;l++)for(int s=0;s<3;s++){
   int a=0;
   for(int i=0;i<(s==2?9:6);i++){int x;cin>>x;a=3*a+(x+3)%3;}
   all[s].push_back(norm(a));
  }
  int cost=5;
  for(int s=0;s<3;s++){
   Linear p(s==2?9:6,all[s]);cost+=p.n-p.d;
   int budget=s<2?1:atoi(argv[1])-cost;
   if(s==2&&budget>=0)cerr<<"index "<<idx<<" bound "<<cost<<" budget "<<budget<<endl;
   for(int k=0;k<=budget;k++){
    if(p.solve(k)){
     if(s==2){cout<<"found "<<idx<<" cost "<<cost<<" helpers";for(auto a:p.helpers)cout<<" "<<a;cout<<endl;}
     break;
    }
    cost++;
   }
  }
 }
 for(int i=0;i<8;i++)cerr<<calls[i]<<" ";
 cerr<<endl;
}
