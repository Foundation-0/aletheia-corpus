#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M; typedef long long ll;
int m,N;vector<int>Sp;ll c[128],c0[128];ll nodes;ll cap;
struct St{M I,O;vector<int>J;ll lb,l0;}; // lb = sum pos(I) - sum neg(not O)
#define B(x,i) ((int)((x)>>(i)&1))
// returns -1 ok, else joiner index conflict
int add(St&s,int a){for(int j:s.J)if(B(s.O,a|j))return j;vector<int>nw;for(int j:s.J){int t=a|j;if(!B(s.I,t)){s.I|=(M)1<<t;if(c[t]>0)s.lb+=c[t];if(c0[t]>0)s.l0+=c0[t];nw.push_back(t);}}s.J.insert(s.J.end(),nw.begin(),nw.end());return -1;}
void rec(St s,string&out){nodes++;if(nodes>cap)return;
 string tail;bool ch=true;
 while(true){ if(s.lb>=0||s.l0>=0){out+=".l"+tail;return;}
  bool pr=false;for(int a=0;a<N;a++)if(c[a]<0&&!B(s.I,a)&&!B(s.O,a))pr=true;int bs=-1;ll bv=LLONG_MIN;St bl;bool did=false;
  for(int a=0;a<N;a++)if((c[a]<0||c0[a]<0)&&!B(s.I,a)&&!B(s.O,a)){int cj=-1;for(int j:s.J)if(B(s.O,a|j)){cj=j;break;}
   if(cj>=0){out+="(.x "+to_string(a)+" "+to_string(cj)+" ";tail+=")";s.O|=(M)1<<a;s.lb-=min(0LL,c[a]);s.l0-=min(0LL,c0[a]);did=true;continue;}
   if(pr&&c[a]>=0)continue;St l=s;add(l,a);if(!pr){swap(l.lb,l.l0);swap(s.lb,s.l0);for(int q=0;q<N;q++)swap(c[q],c0[q]);}ll d1=min(0LL,l.lb)-s.lb,d2=min(0LL,s.lb-min(0LL,c[a]))-s.lb;ll v=d1*d2+min(d1,d2);if(l.lb>=0||l.l0>=0)v+=1e15-0*d2+d2;if(!pr){swap(l.lb,l.l0);swap(s.lb,s.l0);for(int q=0;q<N;q++)swap(c[q],c0[q]);}if(v>bv){bv=v;bs=a;bl=l;}}
  if(did)continue;
  if(bs<0){out+="FAIL"+tail;return;}
  out+="(.b "+to_string(bs)+" ";tail+=")";rec(bl,out);out+=" ";s.O|=(M)1<<bs;s.lb-=min(0LL,c[bs]);s.l0-=min(0LL,c0[bs]);nodes++;if(nodes>cap)return;}
}
ll fl[128][128];
bool aug(int s,vector<char>&vis,vector<ll>&rem,ll&amt){ // s negative; find positive with rem
 for(int j:Sp){int t=s|j;if(c[t]<=0||vis[t])continue;vis[t]=1;if(rem[t]>0){ll x=min(amt,rem[t]);rem[t]-=x;fl[s][t]+=x;amt=x;return true;}
  for(int s2=0;s2<N;s2++)if(fl[s2][t]>0){ll x=min(amt,fl[s2][t]);ll y=x;if(aug(s2,vis,rem,y)){fl[s2][t]-=y;fl[s][t]+=y;amt=y;return true;}}}
 return false;}
int main(int n,char**v){m=atoi(v[1]);N=1<<m;cap=atoll(v[2]);vector<ll>w(m);ll W=0;for(int i=0;i<m;i++){w[i]=atoll(v[3+i]);W+=w[i];}
 set<int>sp{0};for(int k=3+m;k<n;k++){int g=0;for(char*p=v[k];*p;p++)g|=1<<(*p-'1');set<int>q=sp;for(int x:q)sp.insert(x|g);}Sp.assign(sp.begin(),sp.end());
 for(int a=0;a<N;a++){c[a]=-W;for(int i=0;i<m;i++)if(a>>i&1)c[a]+=2*w[i];c0[a]=c[a];}
 {vector<ll>rem(N);for(int a=0;a<N;a++)rem[a]=max(0LL,c[a]);for(int a=N-1;a>=0;a--)if(c[a]<0){ll d=-c[a];while(d>0){vector<char>vis(N,0);ll x=d;if(!aug(a,vis,rem,x))break;d-=x;}}
 string f;for(int a=0;a<N;a++)for(int t=0;t<N;t++)if(fl[a][t]){f+=(f.empty()?"":", ")+string("(")+to_string(a)+","+to_string(t&~a)+","+to_string(fl[a][t])+")";c[a]+=fl[a][t];c[t]-=fl[a][t];}
 printf("[%s]\n",f.c_str());}
 St s;s.I=s.O=0;s.J=Sp;s.lb=s.l0=0;for(int a=0;a<N;a++){if(c[a]<0)s.lb+=c[a];if(c0[a]<0)s.l0+=c0[a];}
 string o;rec(s,o);fprintf(stderr,"nodes %lld len %zu fail %d\n",nodes,o.size(),(int)(o.find("FAIL")!=string::npos));if(nodes<=cap)puts(o.c_str());}
