#include <bits/stdc++.h>
using namespace std;
using B=uint32_t;
int wt(B x){return __builtin_popcount(x);}
B one(int i){return B(1)<<i;}
int take(B &x){int i=__builtin_ctz(x);x&=x-1;return i;}
struct Term{B f[3];};
struct State{int r;Term a[80];};
int n,d[3],r;
string kind;
int T[25][25][25], ind[3][5][5],sgn[3][5][5];
struct Transform{B f[3][25];};
vector<Transform> shears;
void init(){
 for(int s=0;s<3;s++){
  char c=s==2?'g':kind[s];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   if(c=='g'||i<j||(i==j&&c!='k')){
    ind[s][i][j]=d[s]++;sgn[s][i][j]=1;
   }else if(i!=j){
    ind[s][i][j]=ind[s][j][i];sgn[s][i][j]=c=='k'?-1:1;
   }
  }
 }
 for(int i=0;i<n;i++)for(int k=0;k<n;k++)for(int j=0;j<n;j++)
  T[ind[0][i][k]][ind[1][k][j]][i*n+j]+=sgn[0][i][k]*sgn[1][k][j];
 for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v){
  Transform g{};
  for(int s=0;s<3;s++){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    if(s!=2&&kind[s]!='g'&&i>j)continue;
    if(!sgn[s][i][j])continue;
    B &x=g.f[s][ind[s][i][j]];
    auto add=[&](int a,int b){if(sgn[s][a][b])x^=one(ind[s][a][b]);};
    add(i,j);
    int p=s==0?u:v,q=s==0?v:u;
    bool a=i==p,b=j==p;
    if(s==1&&kind[1]=='g')b=false;
    if(s==2){b=j==u&&kind[1]!='g';}
    if(a)add(q,j);
    if(b)add(i,s==2?v:q);
    if(a&&b)add(q,s==2?v:q);
   }
  }
  shears.push_back(g);
 }
}
State read_seed(){
 cin>>kind>>n>>r;init();
 State a{};a.r=r;
 for(int i=0;i<r;i++)for(int s=0;s<3;s++)for(int j=0;j<d[s];j++){
  int k;cin>>k;if(k%2)a.a[i].f[s]|=one(j);
 }
 return a;
}
void trans(State &a,const Transform &g){
 for(int l=0;l<a.r;l++)for(int s=0;s<3;s++){
  B x=a.a[l].f[s],y=0;while(x)y^=g.f[s][take(x)];a.a[l].f[s]=y;
 }
}
mt19937_64 gen;
int pick(int m){return gen()%m;}
int nnz(const State &a){
 int v=0;for(int i=0;i<a.r;i++)for(B x:a.a[i].f)v+=wt(x);return v;
}
void reduce(State &a){
 for(int i=0;i<a.r;i++){
  if(!a.a[i].f[0]||!a.a[i].f[1]||!a.a[i].f[2]){a.a[i--]=a.a[--a.r];continue;}
  for(int j=0;j<i;j++){
   int t=-1;
   for(int s=0;s<3;s++)if(a.a[i].f[s]!=a.a[j].f[s]){if(t>=0){t=-2;break;}t=s;}
   if(t>=-1){
    if(t==-1)t=0;
    a.a[j].f[t]^=a.a[i].f[t];a.a[i]=a.a[--a.r];i=j-1;break;
   }
  }
 }
}
struct Move{int i,j,s;};
int moves(const State &a,Move *v){
 int l=0;
 for(int i=0;i<a.r;i++)for(int j=0;j<i;j++)for(int s=0;s<3;s++)
  if(a.a[i].f[s]==a.a[j].f[s])v[l++]={i,j,s};
 return l;
}
void flip(State &a,Move m){
 int b=(m.s+1)%3,c=(m.s+2)%3;
 a.a[m.i].f[b]^=a.a[m.j].f[b];a.a[m.j].f[c]^=a.a[m.i].f[c];
}
void plus_step(State &a){
 int i=pick(a.r),j=pick(a.r-1);if(j>=i)j++;
 int s=pick(3);
 a.a[a.r]=a.a[i];a.a[a.r++].f[s]^=a.a[j].f[s];
 a.a[i].f[s]=a.a[j].f[s];flip(a,{i,j,s});
}
constexpr int MAXV=1024;
struct Row{
 uint64_t a[MAXV/64];
 void toggle(int i){a[i/64]^=1ULL<<(i%64);}
 int test(int i)const{return (a[i/64]>>(i%64))&1;}
};
struct Signed{int v[80][3][25];};
bool lift(const State &a,Signed &out){
 static Row system[15625],basis[MAXV];
 static int residual[15625],index[80][3][25];
 int nvar=nnz(a),count=d[0]*d[1]*d[2];
 if(nvar>=MAXV)return false;
 int words=nvar/64+1;
 bool piv[MAXV]={};
 for(int i=0;i<count;i++)memset(system[i].a,0,words*8);
 int q=0;
 for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++)residual[q++]=-T[i][j][k];
 int id=0;
 for(int l=0;l<a.r;l++){
  const B *f=a.a[l].f;
  for(int s=0;s<3;s++)for(B w=f[s];w;)index[l][s][take(w)]=id++;
  for(B x=f[0];x;){int i=take(x);for(B y=f[1];y;){int j=take(y);for(B z=f[2];z;){
   int k=take(z),h=(i*d[1]+j)*d[2]+k;residual[h]++;
   system[h].toggle(index[l][0][i]);system[h].toggle(index[l][1][j]);system[h].toggle(index[l][2][k]);
  }}}
 }
 for(int h=0;h<count;h++){
  Row &w=system[h];
  if(residual[h]%2)throw runtime_error("parity");
  if((residual[h]/2)%2)w.toggle(nvar);
  for(int p=0;p<words;p++){
   while(w.a[p]){
    int col=64*p+__builtin_ctzll(w.a[p]);
    if(col==nvar)return false;
    if(!piv[col]){
     piv[col]=true;memcpy(basis[col].a,w.a,8*words);goto next;
    }
    for(int k=p;k<words;k++)w.a[k]^=basis[col].a[k];
   }
  }
  next:;
 }
 for(int trial=0;trial<6;trial++){
  Row sol{};sol.toggle(nvar);
  for(int i=nvar-1;i>=0;i--){
   if(!piv[i]){if(trial&&pick(2))sol.toggle(i);continue;}
   int v=0;for(int k=i/64;k<words;k++)v^=__builtin_parityll(basis[i].a[k]&sol.a[k]);
   if(v)sol.toggle(i);
  }
  q=0;
  for(int i=0;i<d[0];i++)for(int j=0;j<d[1];j++)for(int k=0;k<d[2];k++)residual[q++]=-T[i][j][k];
  for(int l=0;l<a.r;l++){
   const B *f=a.a[l].f;
   for(int s=0;s<3;s++)for(int i=0;i<d[s];i++)out.v[l][s][i]=!(f[s]&one(i))?0:1-2*sol.test(index[l][s][i]);
   for(B x=f[0];x;){int i=take(x);for(B y=f[1];y;){int j=take(y);for(B z=f[2];z;){
    int k=take(z);residual[(i*d[1]+j)*d[2]+k]+=out.v[l][0][i]*out.v[l][1][j]*out.v[l][2][k];
   }}}
  }
  if(all_of(residual,residual+count,[](int x){return !x;}))return true;
 }
 return false;
}
void dump(const State &a,const Signed &out,ostream &os){
 os<<kind<<" "<<n<<" "<<a.r<<"\n";
 for(int l=0;l<a.r;l++){
  for(int s=0;s<3;s++)for(int i=0;i<d[s];i++)os<<out.v[l][s][i]<<" ";
  os<<"\n";
 }
}
int main(int argc,char**argv){
 gen.seed(atoi(argv[1]));
 State initA=read_seed(),best=initA,cur=initA;
 int hi=100000,low=nnz(best);Move v[10000];Signed out;
 cerr<<kind<<n<<" initial "<<low<<" flips "<<moves(cur,v)<<"\n";
 int m=moves(cur,v);
 for(int it=0;it<=atoi(argv[2]);it++){
  if(it%1000==0){cur=pick(2)?initA:best;m=moves(cur,v);}
  State a=cur;
  int k=pick(100);
  if(it){
   if(k<10)trans(a,shears[pick(shears.size())]);
   else if(k<13||!m){if(a.r>=r+2)continue;plus_step(a);}
   else {Move z=v[pick(m)];if(pick(2))swap(z.i,z.j);flip(a,z);}
   reduce(a);
  }
  int size=nnz(a);
  if(a.r<=r&&size+1000*a.r<hi&&(size<=low+20||it%100==0)&&lift(a,out)){
   cerr<<it<<" lift "<<a.r<<" "<<size<<"\n";
   hi=size+1000*a.r;
   ofstream os(argv[3]);dump(a,out,os);
  }
  int diff=size-nnz(cur)+(a.r-cur.r)*12;
  if(diff<=0||pick(100000)<[&](){int p=100000;for(int l=0;l<diff;l++)p=p*(35+((it/1000)%6)*10)/100;return p;}()){
   cur=a;m=moves(cur,v);
   if(a.r<best.r||(a.r==best.r&&size<low)){
    best=a;low=size;
    cerr<<it<<" low "<<a.r<<" "<<low<<"\n";
   }
  }
 }
}
