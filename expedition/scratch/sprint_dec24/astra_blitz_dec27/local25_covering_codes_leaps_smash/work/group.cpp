#include <bits/stdc++.h>
using namespace std;
using VI=vector<int>;
mt19937 rng(42719);
int randn(int m){return rng()%m;}
int t,b,r,k,n;
VI radix,place;
int getd(int x,int i){return x/place[i]%radix[i];}
int add(int x,int y){
 int z=0;
 for(int i=0;i<t+b;i++)z+=place[i]*((getd(x,i)+getd(y,i))%radix[i]);
 return z;
}
VI gens;
void span(VI& g,int h,int p){int sz=g.size();for(int i=sz;i<sz*p;i++)g.push_back(add(g[i-sz],h));}
int best=INT_MAX;
bool search(int a,int d,int tries,int steps){
 VI g={0};int group= (1<<a)*int(pow(3,d));int K=k/group;
 if(K<2)return false;
 for(int i=0;i<d+a;i++){
  bool tt=i<d;
  int cnt=tt?t:b,off=tt?0:t,dim=tt?d:a;
  int x=place[off+(tt?i:i-d)];
  for(int j=dim;j<cnt;j++){
   int y=randn(tt?3:2);
   if(dim==1)y=(j<=randn(cnt)?1:0);
   x+=place[off+j]*y;
  }
  span(g,x,tt?3:2);
 }
 VI id(n,-1),rep;
 for(int i=0;i<n;i++)if(id[i]<0){
  for(int h:g)id[add(i,h)]=rep.size();
  rep.push_back(i);
 }
 int m=rep.size();VI offsets;
 for(int i=0;i<n;i++){
  int e=0;for(int j=0;j<b+t;j++)e+=getd(i,j)>0;
  if(e<=r)offsets.push_back(id[i]);
 }
 sort(offsets.begin(),offsets.end());offsets.erase(unique(offsets.begin(),offsets.end()),offsets.end());
 int v=offsets.size();
 if(v*K<m||v*K<m*1.045||m>6000||m*v>3000000)return false;
 vector<VI> balls(m);
 for(int i=0;i<m;i++){balls[i].reserve(v);for(int h:offsets) balls[i].push_back(id[add(rep[i],rep[h])]);}
 VI c(K),H(m),ix(m),freq(m),chosen(m);
 int nh=0;
 auto insert=[&](int x){chosen[x]=1;for(int y:balls[x])if(!freq[y]++){ix[H[ix[y]]=H[--nh]]=ix[y];}};
 auto erase=[&](int x){chosen[x]=0;for(int y:balls[x])if(!--freq[y]){ix[y]=nh;H[nh++]=y;}};
 for(int loop=0;loop<tries;loop++){
  iota(H.begin(),H.end(),0);ix=H;nh=m;
  fill(freq.begin(),freq.end(),0);fill(chosen.begin(),chosen.end(),0);
  for(int& x:c){do{x=randn(m);}while(chosen[x]); insert(x);}
  double Tmax=v*.10,Tmin=.11+.002*v;
  for(int st=0;st<steps;st++){
   if(!nh){
    string name="win-"+to_string(t)+"-"+to_string(b)+"-"+to_string(r)+"-"+to_string(group*K);
    cerr<<name<<" Group "<<group<<" m "<<m<<endl;
    ofstream f(name);for(int x:c)for(int y:g)f<<add(rep[x],y)<<" ";f<<endl;return true;
   }
   int h=H[randn(nh)],to=balls[h][randn(v)],p=randn(K);
   if(randn(5)==0){to=balls[c[p]][randn(v)];if(chosen[to])continue;}
   int old=nh;erase(c[p]);
   int gain=0;for(int x:balls[to])gain+=freq[x]==0;
   int delta=nh-old-gain;
   if(delta<=0||rng()<4294967296.*exp(-delta/(Tmax*pow(Tmin/Tmax,double(st)/steps))))insert(c[p]=to);
   else insert(c[p]);
   best=min(best,nh*group);
  }
 }
 return false;
}
int main(){
 int loops,steps;
 while(cin>>t>>b>>r>>k>>loops>>steps){
  n=1;place.clear();radix.clear();best=INT_MAX;
  for(int j=0;j<t+b;j++){place.push_back(n);radix.push_back(j<t?3:2);n*=radix.back();}
  bool done=false;
  for(int l=0;l<loops&&!done;l++)
  for(int a=0;a<=b&&!done;a++)for(int d=0;d<=t&&!done;d++){
   int g=(1<<a)*int(pow(3,d));
   if(g<2||g>k/2||k%g>k*.12||g<n/3000||k/g>60)continue;
   done=search(a,d,1,steps);
  }
  if(!done)cerr<<t<<" "<<b<<" "<<r<<" "<<k<<" best "<<best<<endl;
 }
}
