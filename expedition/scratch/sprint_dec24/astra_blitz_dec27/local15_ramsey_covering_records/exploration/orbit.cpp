#define main old
#include "opt.cpp"
#undef main
int l[10][10],edges=0,goal,mindeg,mintri;
int lower[10],upper[10],D[10],mat[10][10],loops[10];
struct Cand{int diff;vector<int> list;};
vector<Cand> L[5],L0[5];
void genlist(int m,int next,int diff,vector<int> w){
 if(!w.empty()){
  L[w.size()].push_back({diff,w});
  if(!w[0])L0[w.size()].push_back({diff,w});
 }
 if(w.size()>=4)return;
 for(int j=next;j<p;j++){
  int d=diff;bool good=true;
  for(auto i:w){
   int s=min(j-i,p-j+i);
   if((s*2==p)||(d&(1<<s))){good=false;break;}
   d|=1<<s;
  }
  if(good){
   w.push_back(j);genlist(m,j+1,d,w);w.pop_back();
  }
 }
}
int completed,tot,cnt[51];
vector<pair<int,int>> cross;
void fillXY(int h){
 if(h==(int)cross.size()){
  ++tot;
  int t=0;
  for(int i=0;i<n;i+=p)for(U z=a[i];z;z&=z-1)t+=pc(a[i]&a[bit(z)]);
  cnt[t/6]++;
  if(t<mintri*6)return;
  checked++;
  int c=quality(best);
  if(c<best){
   best=c;
   cout<<n<<" "<<tot<<" tri "<<t/6<<" best "<<best<<" ";
   for(auto [i,j]:add)cout<<" "<<i<<","<<j;
   cout<<endl;if(c==0)exit(0);
  }
  return;
 }
 auto [i,j]=cross[h];
 int b=mat[i][j];
 if(b==0){fillXY(h+1);return;}
 for(auto &cand:(i==0?L0[b]:L[b])){
  if((D[i]|D[j])&cand.diff)continue;
  for(int u:cand.list)change(i*p,j*p+u);
  if(extcheck(i*p,j*p)){
   D[i]^=cand.diff;D[j]^=cand.diff;
   for(int u:cand.list)add.push_back({i*p,j*p+u});
   fillXY(h+1);
   add.resize(add.size()-b);D[i]^=cand.diff;D[j]^=cand.diff;
  }
  for(int u:cand.list)change(i*p,j*p+u);
 }
}
void sizes(int h,int count){
 if(h==(int)cross.size()){
  if(count<goal)return;
  for(int i=0;i<g;i++)if(deg[i]<mindeg)return;
  for(int i=0;i<g;i++)for(int j=0;j<=i;j++){
    int t=0;for(int k=0;k<g;k++)t+=mat[i][k]*mat[j][k];
    if(i==j){if(t-deg[i]>p-1)return;}else if(t>p)return;
  }
  // permute equal loop classes
  vector<int> pi(g);iota(pi.begin(),pi.end(),0);
  do{
   bool ok=true;
   for(int i=0;i<g;i++)if(loops[pi[i]]!=loops[i])ok=false;
   if(!ok)continue;
   for(auto [i,j]:cross)if(mat[pi[i]][pi[j]]!=mat[i][j]){
    if(mat[pi[i]][pi[j]]>mat[i][j])return;
    break;
   }
  }while(next_permutation(pi.begin(),pi.end()));
  completed++;
  fillXY(0);return;
 }
 int rest=cross.size()-h;
 if(count+rest*3<goal)return;
 auto [i,j]=cross[h];
 for(int b=3;b>=1;b--){
  if(deg[i]+b>8||deg[j]+b>8)continue;
  mat[i][j]=mat[j][i]=b;deg[i]+=b;deg[j]+=b;
  sizes(h+1,count+b);
  deg[i]-=b;deg[j]-=b;mat[i][j]=mat[j][i]=0;
 }
}
void self(int i,int minval,int count){
 if(i==g){
  sizes(0,count);return;
 }
 for(int d=minval;d<=p/2;d++){
  if(i==0&&d>1)break;
  if(minval==0&&d>1)break;
  if(2*d==p || d*4==p)continue;
  loops[i]=d;
  if(!d){self(i+1,d,count);continue;}
  mat[i][i]=deg[i]=2;
  D[i]=1<<min(2*d,p-2*d);
  change(i*p,i*p+d);add.push_back({i*p,i*p+d});
  self(i+1,d,count+1);
  change(i*p,i*p+d);add.pop_back();
  mat[i][i]=deg[i]=D[i]=0;
 }
}
int main(int argc,char**argv){
 p=atoi(argv[1]);g=atoi(argv[2]);K=atoi(argv[3]);n=p*g; full=f(n)-1;goal=atoi(argv[4]);mindeg=atoi(argv[5]);mintri=atoi(argv[6]);
 for(int i=0;i<g;i++)for(int j=i+1;j<g;j++)cross.push_back({i,j});
 genlist(4,0,0,{});
 self(0,0,0);
 cerr<<"types "<<completed<<" total "<<tot<<" checked "<<checked<<endl;
 for(int i=0;i<25;i++)if(cnt[i])cerr<<i<<" "<<cnt[i]<<endl;
}
