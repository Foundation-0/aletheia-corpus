#include<bits/stdc++.h>
using namespace std;
using U=__uint128_t;
U A[2][128],one=1;
int pop(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int idx(U x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
vector<U> clauses[2];
void rec(int c,int d,bool near,U pool,U common,U set){
 if(!d){
 if(!near)clauses[c].push_back(set);
 else for(U x=common;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)clauses[c].push_back(set|(x&-x)|(y&-y));
 return;}
 while(pop(pool)>=d){
 int v=idx(pool);pool&=pool-1;rec(c,d-1,near,pool&A[c][v],common&A[c][v],set|(one<<v));}
}
int main(int argc,char**argv){
 ifstream f(argv[1]);string s;int n=0;vector<string>g;
 while(f>>s){g.push_back(s);for(int i=0;i<s.size();i++)if(i!=n)A[s[i]=='0'][n]|=one<<i;n++;}
 U full=(one<<n)-1;
 for(int c:{0,1}){int k=stoi(argv[2+c]);rec(c,abs(k)-1-2*(k<0),k<0,full,full,0);cerr<<clauses[c].size()<<" ";}
 cerr<<endl;
 mt19937_64 gen(42);
 int best=INT_MAX;
 for(int r=0;r<75;r++){
 U state=r<n?A[0][r]:((U(gen())<<64)|gen())&full;
 auto score=[&](U st,int cap){int z=0;for(int c:{0,1}){U y=c?st:~st;for(U p:clauses[c])if(!(p&y)&&++z>cap)return z;}return z;};
 int val=score(state,INT_MAX);
 for(int t=0;t<1500;t++){
 if(val<best){best=val;cerr<<best<<" ";if(!best){for(int i=0;i<n;i++)cout<<g[i]<<int(state>>i&1)<<endl;for(int i=0;i<n;i++)cout<<int(state>>i&1);cout<<"."<<endl;return 0;}}
 U ns=state^(one<<(gen()%n));int cap=val-int(log((gen()%100000+1)/100001.)*(.15+2*pow(1.-t/1500.,3)));int z=score(ns,cap);
 if(z<=cap)state=ns,val=z;
 }
 }
}
