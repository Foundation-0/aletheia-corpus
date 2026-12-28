#include <bits/stdc++.h>
using namespace std;
// A vector is stored as a base-three integer. Two short addition tables
// implement digitwise field addition without cross-coordinate carries.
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
int canonical(int x){return min(x,opp[x]);}
int add(int x,int y){return canonical(sum(x,y));}
using V=vector<int>;

// Required forms and coordinate wires are called terminals. Each has
// a bit. Extra wires (helpers) are enumerated after closing all rules
// whose operands are already available. Each form is stored up to sign.
struct Linear{
 int d,n;
 V forms,helpers;
 L loc[19683]={}, touch[19683]={};
 bool block[19683]={};
 int id[19683]={},stamp=0;
 struct Rule{L a,b;};
 vector<Rule> rules;
 L start,full;
 int neighbors[24][80],degree[24]={};
 Linear(int width,const V &t):d(width){
  int x=1;for(int i=0;i<d;i++,x*=3)forms.push_back(x);
  for(int a:t)if(find(forms.begin(),forms.end(),a)==forms.end())forms.push_back(a);
  n=forms.size();start=(1u<<d)-1;full=(1u<<n)-1;
  for(int i=0;i<n;i++){int a=forms[i];loc[a]=1u<<i;block[a]=true;}
  for(int i=1;i<n;i++)for(int j=0;j<i;j++)for(int a:{forms[j],opp[forms[j]]}){
   L b=loc[add(forms[i],a)];
   neighbors[i][degree[i]++]=add(forms[i],a);
   neighbors[j][degree[j]++]=add(forms[i],a);
   touch[add(forms[i],a)]|=(1u<<i)|(1u<<j);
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
 // A terminal without any relation yet must occur in a new relation.
// With one helper left it must be the sum or difference of that
// helper and some other terminal or previously selected helper.
bool search(L have,int rem,L isolated){

  if(have==full)return true;
  if(rem==0)return false;
  int known[48],k=0;
  for(L a=have;a;a&=a-1)known[k++]=forms[__builtin_ctz(a)];
  for(int a:helpers)known[k++]=a;
  int opt[2048],c=0;
  stamp++;
  if(rem==1 && isolated){
   
   auto consider=[&](int x){
    if(!x||block[x])return;
    L touched=touch[x];

    if((isolated&~touched)!=0)return;
    for(int i=1;i<k;i++)for(int j=0;j<i;j++)
     if(add(known[i],known[j])==x||add(known[i],opp[known[j]])==x){
       opt[c++]=x;return;
     }
   };
   int i=__builtin_ctz(isolated);
   for(int j=0;j<degree[i];j++)consider(neighbors[i][j]);
  }else for(int i=1;i<k;i++)for(int j=0;j<i;j++)for(int y:{known[j],opp[known[j]]}){
   int a=add(known[i],y);
   if(!block[a]&&id[a]!=stamp)id[a]=stamp,opt[c++]=a;
  }
  L need=full^have;
  if(rem>=2){
   auto score=[&](int x){
    L u=have;
    for(int i=0;i<k;i++)u|=loc[add(x,known[i])]|loc[add(x,opp[known[i]])];
    return __builtin_popcount(close(u))*10+__builtin_popcount(touch[x]&need)*3;
   };
   vector<pair<int,int>> sel;
   for(int j=0;j<c;j++)sel.emplace_back(-score(opt[j]),opt[j]);
   sort(sel.begin(),sel.end());
   for(int j=0;j<c;j++)opt[j]=sel[j].second;
  }
  for(int j=0;j<c;j++){
   // Earlier siblings remain forbidden. If one is used later it
   // can be moved forward to the earlier branch without added cost.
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
   L left=isolated&~(touch[x]|seen);
   // Maintain the incident terminals of a prospective last helper.
   // Append the two possible signs, restoring these lists on backtracking.
   L saved[24][2];
   if(rem>1&&left){
    for(L a=left;a;a&=a-1){
     int i=__builtin_ctz(a),f=forms[i];
     for(int z=0;z<2;z++){
      int u=add(x,z?opp[f]:f);
      neighbors[i][degree[i]++]=u;saved[i][z]=touch[u]&(1u<<i);
      touch[u]|=1u<<i;
     }
    }
   }
   helpers.push_back(x);
   if(search(close(seen),rem-1,left))return true;
   helpers.pop_back();
   if(rem>1&&left){
    for(L a=left;a;a&=a-1){
     int i=__builtin_ctz(a);
     for(int z=1;z>=0;z--){
      int u=neighbors[i][--degree[i]];
      touch[u]=(touch[u]&~(1u<<i))|saved[i][z];
     }
    }
   }
   rules.resize(prev);
  }
  for(int j=0;j<c;j++)block[opt[j]]=false;
  return false;
 }
 bool solve(int k){
  L isolated=full^start;
  for(auto rule:rules)isolated&=~rule.b;
  return search(close(start),k,isolated);
 }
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
   all[s].push_back(canonical(a));
  }
  int cost=5;
  for(int s=0;s<3;s++){
   Linear p(s==2?9:6,all[s]);cost+=p.n-p.d;
   int budget=s<2?1:atoi(argv[1])-cost;
   if(s==2&&budget>=0)cerr<<"index "<<idx<<" bound "<<cost<<" budget "<<budget<<endl;
   for(int k=s<2?0:budget;k<=budget;k++){
    if(p.solve(k)){
     if(true){cout<<"found "<<idx<<" cost "<<cost<<" helpers";for(auto a:p.helpers)cout<<" "<<a;cout<<endl;}
     break;
    }
    cost++;
   }
  }
 }
 cerr<<endl;
}
