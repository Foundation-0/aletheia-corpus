#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n,w,t;
U bad[64][64][64],x[10];
int own[64][64][64][64],count0,count1,count2;
vector<U> words;
int a[9]; int thr;
int conflict(int l,int p,int q){
 for(int i=0;i<l;i++) for(int j=0;j<i;j++) {
   if(t==3){int r=own[0][a[j]][a[i]][a[l]];if(r&&r!=p&&r!=q)return r;}
   else for(int k=0;k<j;k++){int r=own[a[k]][a[j]][a[i]][a[l]];if(r&&r!=p&&r!=q)return r;}
 }
 return 0;
}
vector<vector<U>> swap1;
void extend(int l,U pool,U mask,U f,int p,int q){
 while(pool){
   if(__builtin_popcountll(pool)<w-l)return;
   int v=__builtin_ctzll(pool); U bit=U(1)<<v; pool^=bit;
   a[l]=v; int r=p,s=q;
   if((f&bit)!=0){
     while(int u=conflict(l,r,s)){
       if(s||(r&&thr<2)||thr==0) goto next;
       if(r)s=u;else r=u;
     }
   }
   if(l+1==w) {
     if(s)count2++;else if(r){count1++;swap1[r].push_back(mask|bit);} else cerr<<hex<<(mask|bit)<<"\n",count0++;
   }else{
    U nf=f;
    if(t==3){for(int i=0;i<l;i++)nf|=bad[0][a[i]][v];}
    else for(int i=0;i<l;i++)for(int j=0;j<i;j++)nf|=bad[a[j]][a[i]][v];
    extend(l+1,pool & (~nf|(s?words[s]:0)|(r?words[r]:0)),mask|bit,nf,r,s);
    if(thr && (!r||(thr==2&&!s)))extend(l+1,pool & nf & ~(r?words[r]:0),mask|bit,nf,r,s);
   }
   next:;
 }
}
void dfs(int l,U pool,U mask,U f,int p,int q){
 while(pool){
   if(__builtin_popcountll(pool)<w-l)return;
   int v=__builtin_ctzll(pool); U bit=U(1)<<v; pool^=bit;
   a[l]=v; int r=p,s=q;
   if((f&bit)!=0){
     while(int u=conflict(l,r,s)){
       if(s||(r&&thr<2)||thr==0) goto next;
       if(r)s=u;else r=u;
     }
   }
   if(l+1==w) {
     if(s)count2++;else if(r){count1++;swap1[r].push_back(mask|bit);} else cerr<<hex<<(mask|bit)<<"\n",count0++;
   }else{
    U nf=f;
    if(t==3){for(int i=0;i<l;i++)nf|=bad[0][a[i]][v];}
    else for(int i=0;i<l;i++)for(int j=0;j<i;j++)nf|=bad[a[j]][a[i]][v];
    dfs(l+1,(!thr || (thr==1&&r)||s)? pool & (~nf|(s?words[s]:0)|(r?words[r]:0)) :pool,mask|bit,nf,r,s);
   }
   next:;
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);w=atoi(argv[2]);t=w-4;thr=atoi(argv[3]);string line;
 words.push_back(0);
 cin>>line;
 while(cin>>line){
  U b=stoull(line,nullptr,16);int id=words.size();words.push_back(b); vector<int> d;
  for(int i=0;i<n;i++)if(b>>i&1)d.push_back(i);
  if(d.size()!=w) return 1;
  for(int i:d) for(int j:d) if(i<j)for(int k:d) if(j<k) {
   if(t==3)bad[0][i][j]|=U(1)<<k,own[0][i][j][k]=id;
   else for(int h:d)if(k<h)bad[i][j][k]|=U(1)<<h,own[i][j][k][h]=id;
  }
 }
 swap1.resize(words.size());dfs(0,~U(0)>>(64-n),0,0,0,0);
 int possible=0;
 for(auto &v:swap1)for(auto x:v)for(auto y:v) if(x<y&&__builtin_popcountll(x&y)<t)possible++;
 cout<<n<<" "<<w<<" "<<words.size()-1<<" : "<<count0<<" "<<count1<<" "<<count2<<" available "<<possible<<" time "<<clock()/1000<<endl;
}
