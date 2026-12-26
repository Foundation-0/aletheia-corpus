#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M; typedef long long ll;
int m,N;vector<int>Sp;ll c[128];ll nodes;ll cap;
struct St{M I,O;vector<int>J;ll lb;}; // lb = sum pos(I) - sum neg(not O)
#define B(x,i) ((int)((x)>>(i)&1))
// returns -1 ok, else joiner index conflict
int add(St&s,int a){for(int j:s.J)if(B(s.O,a|j))return j;vector<int>nw;for(int j:s.J){int t=a|j;if(!B(s.I,t)){s.I|=(M)1<<t;if(c[t]>0)s.lb+=c[t];nw.push_back(t);}}s.J.insert(s.J.end(),nw.begin(),nw.end());return -1;}
void rec(St s,string&out){nodes++;if(nodes>cap)return;
 string tail;bool ch=true;
 while(true){ if(s.lb>=0){out+=".l"+tail;return;}
  int bs=-1;ll bv=LLONG_MIN;St bl;bool did=false;
  for(int a=0;a<N;a++)if(c[a]<0&&!B(s.I,a)&&!B(s.O,a)){int cj=-1;for(int j:s.J)if(B(s.O,a|j)){cj=j;break;}
   if(cj>=0){out+="(.x "+to_string(a)+" "+to_string(cj)+" ";tail+=")";s.O|=(M)1<<a;s.lb-=c[a];did=true;continue;}
   St l=s;add(l,a);ll d1=min(0LL,l.lb)-s.lb,d2=min(0LL,s.lb-c[a])-s.lb;ll v=d1*d2+min(d1,d2);if(l.lb>=0)v+=1e15-0*d2+d2;if(v>bv){bv=v;bs=a;bl=l;}}
  if(did)continue;
  if(bs<0){out+="FAIL"+tail;return;}
  out+="(.b "+to_string(bs)+" ";tail+=")";rec(bl,out);out+=" ";s.O|=(M)1<<bs;s.lb-=c[bs];nodes++;if(nodes>cap)return;}
}
int main(int n,char**v){m=atoi(v[1]);N=1<<m;cap=atoll(v[2]);vector<ll>w(m);ll W=0;for(int i=0;i<m;i++){w[i]=atoll(v[3+i]);W+=w[i];}
 set<int>sp{0};for(int k=3+m;k<n;k++){int g=0;for(char*p=v[k];*p;p++)g|=1<<(*p-'1');set<int>q=sp;for(int x:q)sp.insert(x|g);}Sp.assign(sp.begin(),sp.end());
 St s;s.I=s.O=0;s.J=Sp;s.lb=0;for(int a=0;a<N;a++){c[a]=-W;for(int i=0;i<m;i++)if(a>>i&1)c[a]+=2*w[i];if(c[a]<0)s.lb+=c[a];}
 string o;rec(s,o);fprintf(stderr,"nodes %lld len %zu fail %d\n",nodes,o.size(),(int)(o.find("FAIL")!=string::npos));if(nodes<=cap)puts(o.c_str());}
