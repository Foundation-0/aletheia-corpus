#include <bits/stdc++.h>
using namespace std;
int n; vector<int> f0; vector<signed char> G0; typedef vector<signed char> V; vector<V> F; // F[f][i*n+j]
struct St{vector<int> fs; vector<int> reps;}; 
string nm(int w){return "w"+to_string(w/n)+to_string(w%n);}
bool feas(const vector<int>&fs,const vector<int>&reps){ // all required distinctness separable by some f
  for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(f0[i]==f0[j]){bool ok=false;for(int f:fs)if(F[f][j*n+i]){ok=true;break;} if(!ok)return false;}
  for(size_t a=0;a<reps.size();a++)for(size_t b=a+1;b<reps.size();b++){bool ok=false;for(int f:fs)if(F[f][reps[a]]!=F[f][reps[b]]){ok=true;break;} if(!ok)return false;}
  return true;}
long leaves=0,nodes=0; int target; bool pr=false; int width=3;
// returns cost of closing tree
vector<int> restrict_(const vector<int>&fs,int a,int b){vector<int>r;for(int f:fs)if(F[f][a]==F[f][b])r.push_back(f);return r;}
long solve(const vector<int>&fs,const vector<int>&reps,int beam,string&out,int depth){
  if((int)reps.size()>=target){out+="D";return 0;}
  // candidates
  vector<pair<double,int>> c;
  for(int j=0;j<n;j++)for(int i=0;i<n;i++){if(i==j)continue;int w=j*n+i; bool nz=(j>i&&f0[i]==f0[j])||f0[j]>f0[i]; 
    bool known=false; for(int r:reps){bool eq=true;for(int f:fs)if(F[f][r]!=F[f][w]){eq=false;break;} if(eq)known=true;} if(known)continue;
    double sc=0;int cnt=0; for(int r:reps){ if(r==0&&nz)continue; if(G0[r]!=G0[w])continue; auto g=restrict_(fs,r,w); if(feas(g,reps)){cnt++;sc+=0.2+log(g.size()+1.0)/10;}}
    c.push_back({sc,w});}
  sort(c.begin(),c.end()); long best=1e9;string bo;
  if(c.empty())return 1e9;
  int B=c[0].first==0?1:min((int)c.size(),depth<2?beam:(depth<4?min(beam,3):1));
  for(int q=0;q<B;q++){int w=c[q].second; string o="("+nm(w); long tot=0; 
    for(int r:reps){auto g=restrict_(fs,r,w); if(G0[r]!=G0[w])continue; if(r==0&&w/n>w%n&&f0[w/n]==f0[w%n]){continue;} tot++; if(!feas(g,reps)){o+=" ["+nm(r)+" X]";continue;} o+=" ["+nm(r)+" "; tot+=solve(g,reps,beam,o,depth+1); o+="]"; if(tot>=best)break;}
    if(tot>=best)continue; auto r2=reps;r2.push_back(w); vector<int> all=fs; o+=" [+ "; tot+=solve(fs,r2,beam,o,depth+(c[q].first>0)); o+="])"; if(tot<best){best=tot;bo=o;}}
  out+=bo;return best;}
int main(int c,char**v){n=atoi(v[1]);int Bm=atoi(v[2]);target=n;int beam=atoi(v[3]); for(int i=0;i<n;i++)f0.push_back(v[4][i]-'0'); for(int i=0;i<n;i++)for(int j=0;j<n;j++)G0.push_back(max(0,f0[i]-f0[j])); set<V> s; vector<int>x(n,0);
  while(1){ if(*min_element(x.begin(),x.end())==0){V p(n*n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)p[i*n+j]=max(0,x[i]-x[j]);
      // canonical relabel (0 stays 0)
      signed char m[64];memset(m,-1,64);m[0]=0;int k=1;for(auto&q:p){if(m[(int)q]<0)m[(int)q]=k++;q=m[(int)q];} s.insert(p);}
    int i=0;while(i<n&&x[i]==Bm)x[i++]=0; if(i==n)break; x[i]++;}
  F.assign(s.begin(),s.end()); printf("patterns %zu\n",F.size()); vector<int> all(F.size());iota(all.begin(),all.end(),0); string o; long L=solve(all,{0},beam,o,0); printf("cost %ld\n%s\n",L,o.c_str());}
