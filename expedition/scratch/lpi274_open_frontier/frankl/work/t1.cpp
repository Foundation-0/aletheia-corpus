#include "fc.hpp"
// levelwise classification of all families with sets of given sizes on m points
int m;vector<int>sets;int idx[128];vector<vector<int>>perms;
typedef unsigned __int128 M;
vector<array<array<M,256>,16>>*tab;int nb;
M canon(M x){M best=~(M)0;for(auto&t:*tab){M r=0;for(int b=0;b<nb;b++)r|=t[b][(int)(x>>(8*b)&255)];if(r<best)best=r;}return best;}
string show(M x){string s;for(size_t i=0;i<sets.size();i++)if(x>>i&1){if(s.size())s+=" ";for(int j=0;j<m;j++)if(sets[i]>>j&1)s+=char('1'+j);}return s;}
int main(int c,char**v){m=atoi(v[1]);vector<int>sz;for(char*p=v[2];*p;p++)sz.push_back(*p-'0');int maxlev=c>3?atoi(v[3]):99;
 for(int s:sz)for(int i=0;i<1<<m;i++)if(__builtin_popcount(i)==s){idx[i]=sets.size();sets.push_back(i);}
 int n=sets.size();nb=(n+7)/8;tab=new vector<array<array<M,256>,16>>();vector<int>p(m);iota(p.begin(),p.end(),0);
 do{tab->emplace_back();auto&t=tab->back();vector<int>im(n);for(int i=0;i<n;i++)im[i]=idx[permset(sets[i],p.data(),m)];for(int b=0;b<nb;b++)for(int x=0;x<256;x++){M r=0;for(int k=0;k<8;k++)if(x>>k&1&&8*b+k<n)r|=(M)1<<im[8*b+k];t[b][x]=r;}}while(next_permutation(p.begin(),p.end()));
 map<M,vector<BS>>cur;cur[0]={};ll totmin=0;
 for(int lev=1;lev<=maxlev&&!cur.empty();lev++){
  map<M,vector<BS>>cand; vector<pair<M,vector<BS>>>cv(cur.begin(),cur.end());
  vector<vector<M>>kids(cv.size());
  #pragma omp parallel for schedule(dynamic,16)
  for(size_t q=0;q<cv.size();q++){set<M>k;for(int i=0;i<n;i++)if(!(cv[q].first>>i&1))k.insert(canon(cv[q].first|(M)1<<i));kids[q].assign(k.begin(),k.end());}
  map<M,int>src;for(size_t q=0;q<cv.size();q++)for(M k:kids[q])src.emplace(k,q);
  vector<pair<M,int>>cs(src.begin(),src.end());vector<int>res(cs.size());vector<FCRes>R(cs.size());
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<cs.size();i++){M x=cs[i].first;bool all=true;for(int j=0;j<n&&all;j++)if(x>>j&1){M y=canon(x&~((M)1<<j));if(!cur.count(y))all=false;}
   if(!all){res[i]=2;continue;}
   vector<int>G;for(int j=0;j<n;j++)if(x>>j&1)G.push_back(sets[j]);
   // warm start: families from all parents would need relabeling; use canonical facets with identity only
   vector<BS>warm;for(int j=0;j<n;j++)if(x>>j&1){M y=x&~((M)1<<j);auto it=cur.find(y);if(it!=cur.end())for(auto&A:it->second)warm.push_back(A);}
   R[i]=decide(m,G,warm);res[i]=R[i].fc;}
  map<M,vector<BS>>nx;ll nf=0,ne=0,mxn=0;for(size_t i=0;i<cs.size();i++){if(res[i]==2){ne++;continue;}mxn=max(mxn,R[i].nodes);if(res[i]==1){nf++;printf("MINFC %s | w",show(cs[i].first).c_str());for(ll w:R[i].w)printf(" %lld",w);printf(" | nodes %lld it %d\n",R[i].nodes,R[i].iters);}else nx[cs[i].first]=R[i].fam;}
  totmin+=nf;printf("LEVEL %d classes: nonFC %zu minimalFC %lld containsFC>= %lld maxnodes %lld\n",lev,nx.size(),nf,ne,mxn);fflush(stdout);
  if(nx.empty()||nx.size()<=6)for(auto&e:nx)printf("  NONFC %s\n",show(e.first).c_str());
  cur=nx;}
 printf("TOTAL minimal FC classes %lld\n",totmin);}
