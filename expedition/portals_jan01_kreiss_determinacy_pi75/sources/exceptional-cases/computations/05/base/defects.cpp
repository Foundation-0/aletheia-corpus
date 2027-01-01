// Tensor occurrence at a fixed moving weight.
#include<bits/stdc++.h>
using namespace std;
using vec=array<int,8>;
int n,det;
vec A[8],B[8];
int dot(vec x,vec y){return inner_product(x.begin(),x.end(),y.begin(),0);}
vec add(vec x,vec y,int a){for(int i=0;i<n;i++)x[i]+=a*y[i];return x;}
vec basis(int i){vec x{};x[i]=1;return x;}
vec lab(vec x){vec m{};for(int i=0;i<n;i++)m[i]=dot(x,A[i]);return m;}
vec wt(vec x){vec m{};for(int i=0;i<n;i++)m[i]=dot(x,B[i]);return m;}
vector<vec> roots;
void init(string group){
 n=group[1]-'0'; assert(n>=2&&n<=8);
 for(int i=0;i<n;i++)A[i][i]=2;
 for(int j=1;j<n;j++){
   int i=j-1;
   if(group[0]=='D'&&j==n-1)i=n-3;
   if(group[0]=='E'){if(j==1)i=3;if(j==2)i=0;}
   A[i][j]=A[j][i]=-1;
 }
 det=group[0]=='E'?9-n:group[0]=='D'?4:n+1;
 for(int i=0;i<n;i++){
   vec x{};bool done=false;
   for(int k=0;k<10000&&!done;k++){
     done=true;
     for(int j=0;j<n;j++){
       int diff=(i==j?det:0)-dot(A[j],x);
       if(diff>0){x[j]+=(diff+1)/2;done=false;}
     }
   }
   assert(lab(x)==add({},basis(i),det));B[i]=x;
 }
 set<vec>s;
 for(int i=0;i<n;i++)s.insert(basis(i));
 for(vec u:s)for(int j=0;j<n;j++)if(dot(u,A[j])<0)s.insert(add(u,basis(j),1));
 roots.assign(s.begin(),s.end());
}

vec mu, rho;
int norm(vec x){return dot(x,wt(x));}
vec dominant(vec x){
  for(int i=0;i<n;){
    if(x[i]<0){x=add(x,A[i],-x[i]);i=0;}else i++;
  }
  return x;
}

using ll=long long;
vector<vec> rs;
map<vec,ll> mult;
int deficit;
vec theta;
long long multi(vec b){
 b=dominant(b);
 auto it=mult.find(b);if(it!=mult.end())return it->second;
 for(int x:wt(add(mu,b,-1)))if(x<0)return 0;
 if(b==mu)return 1;
 ll sum=0;
 for(int j=0;j<int(rs.size());j++){
    for(int k=1;;k++){
      ll m=multi(add(b,rs[j],k));if(m==0)break;
      sum+=m*(dot(roots[j],b)+2*k);
    }
 }
 ll den=norm(add(mu,rho,1))-norm(add(b,rho,1));
 assert(den>0 && (2*det*sum)%den==0);
 return mult[b]=sum*2*det/den;
}
vector<vec> domweights(){
  set<vec> vw{mu};queue<vec>q;q.push(mu);
  while(!q.empty()){
    auto b=q.front();q.pop();
    for(int j=0;j<int(rs.size());j++)if(dot(b,roots[j])>=2){
       vec a=dominant(add(b,rs[j],-1));
       if(vw.insert(a).second)q.push(a);
    }
  }
  return vector<vec>(vw.begin(),vw.end());
}
// Unique parent of a point w*x: move along first negative Dynkin label.
ll racah(vec wx,int budget,vec y){
   ll s=multi(add(y,wx,-1));
   if(!s)return 0;
   for(int i=0;i<n;i++){
     int c=wx[i];if(c<1||c*y[i]>budget)continue;
     bool ok=true;
     for(int j=0;j<i;j++)if(wx[j]-c*A[i][j]<0){ok=false;break;}
     if(!ok)continue;
     s-=racah(add(wx,A[i],-c),budget-c*y[i],y);
   }
   return s;
}
long long nzeros,nmax,nall,ntop,neasy;
map<pair<int,int>,long long> hist;
void check(vec b){
  vec lk{},x{},y{};
  int c=1;
  for(int i=0;i<n;i++){
    x[i]=1+max(-b[i],0);y[i]=1+max(b[i],0);
    int k=1;while(k*(k+abs(b[i]))<=deficit)++k;
    c*=k;lk[i]=k;
  }
  nall+=c;ntop++;
  if(racah(x,deficit,y)>0){neasy++;return;}
  vector<bool>zero(c);
  for(int h=0;h<c;++h){
    int v=h,shift=1;vec xp=x,yp=y;
    bool covered=false;
    for(int i=0;i<n;i++){
      int u=v%lk[i];v/=lk[i];xp[i]+=u;yp[i]+=u;
      if(u&&!zero[h-shift])covered=true;
      shift*=lk[i];
    }
    if(covered)continue;
    ntop++;
    ll s=racah(xp,deficit,yp);assert(s>=0);
    if(!s){nzeros++;zero[h]=true;}
  }
  for(int h=0;h<c;h++)if(zero[h]){
    int v=h,shift=1;vec xp=x,yp=y;
    bool covered=false;
    for(int i=0;i<n;i++){
      int u=v%lk[i];v/=lk[i];xp[i]+=u;yp[i]+=u;
      if(u+1<lk[i]&&zero[h+shift])covered=true;
      shift*=lk[i];
    }
    if(covered)continue;
    nmax++;
    int act=0,level=0;
    for(int i=0;i<n;i++)if(xp[i]*yp[i]<=deficit){
      act++;level=max(level,min(xp[i],yp[i])-1);
    }
    hist[{act,level}]++;
    for(int i=0;i<n;i++)cout<<b[i]<<" ";
    for(int i=0;i<n;i++)cout<<(xp[i]*yp[i]>deficit?-1:xp[i]-1)<<" ";
    cout<<"\n";
  }
}
void go(vec m,bool all){
  mu=m;mult[m]=1;
  for(auto r:roots){rs.push_back(lab(r));if(accumulate(theta.begin(),theta.end(),0)<accumulate(r.begin(),r.end(),0))theta=r;}
  for(int i=0;i<n;i++)rho[i]=1;
  long long dim=0;
  for(vec b:domweights()){
    auto diff=wt(add(mu,b,-1));bool isint=true;
    for(int i=0;i<n;i++)isint&=diff[i]>0;
    ll q=multi(b);
    deficit=(norm(mu)-norm(b))/(2*det);
    int cnt=0;
    auto iter=[&](auto&&self,vec a)->void{
      cnt++;
      if((all||isint)&&deficit>0)check(a);
      for(int i=0;i<n;i++)if(a[i]>0){
        bool ok=true;
        for(int j=0;j<i;j++)if(a[j]-a[i]*A[i][j]<0){ok=false;break;}
        if(ok)self(self,add(a,A[i],-a[i]));
      }
    };
    iter(iter,b);dim+=ll(cnt)*q;
    cerr<<deficit<<" mult "<<q<<" size "<<cnt<<" cells "<<nall<<" eval "<<ntop<<" zeros "<<nzeros<<" max "<<nmax<<endl;
  }
  cerr<<"dim "<<dim<<endl;
  for(auto [a,v]:hist)cerr<<a.first<<"/"<<a.second<<"="<<v<<" ";cerr<<endl;
}
int main(int argc,char**argv){
 init(argv[1]);vec x{};
 for(char c:string(argv[2]))x[c-'1']++;
 go(x,argc>3);
 return 0;
}
