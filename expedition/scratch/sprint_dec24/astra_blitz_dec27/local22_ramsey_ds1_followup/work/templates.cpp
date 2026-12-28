#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int N,n,w,k,r;
int sz[64],id[64];U mask[64],A[64],adj[64];
mt19937 rng(1841);
int bit(U x){return __builtin_ctzll(x);}
int pc(U x){return __builtin_popcountll(x);}
int mono(U x,int t){
 if(t==1)return pc(x);
 int sum=0;
 while(pc(x)>=t){
  int j=bit(x);x&=x-1;sum+=mono(x&adj[j],t-1);
 }
 return sum;
}
int large(U x,int s){
 if(s<=0)return 1;
 if(!x)return 0;
 int a=bit(x);x&=x-1;
 return large(x&~adj[a],s-sz[a])+large(x,s);
}
int delta(int i,int j){
 U x=A[i],y=A[j];int u=0;
 for(U a=x;a;a&=a-1)u+=pc(A[id[bit(a)]]&y);
 // A includes group itself. Remove choices of identical vertices or endpoints.
 int h=sz[i],l=sz[j];
 u-=pc(x&y)+(h+l-1)*(h+l-2);
 // actual paths: after adding all edges i-j to nonblack, new cycles with 1,2,3,4 of these edges
 // Recompute directly by difference of codegree sums across all pairs with an endpoint i,j.
 int d=0;
 for(int a=0;a<n;a++)if(a!=i&&a!=j){
  if(A[a]&mask[j])d+=sz[a]*h*l*(2*(pc(A[a]&x)-2*!!(A[a]&mask[i]))+l-1);
  if(A[a]&mask[i])d+=sz[a]*l*h*(2*(pc(A[a]&y)-2*!!(A[a]&mask[j]))+h-1);
 }
 d+=h*(h-1)/2*l*(2*(pc(x)-2)+l-1)+l*(l-1)/2*h*(2*(pc(y)-2)+h-1);
 d+=h*l*(h+l-2)*(2*pc(x&y)+h+l-3);
 return d/4;
}
void toggle(int i,int j){
 A[i]^=mask[j];A[j]^=mask[i];
 adj[i]^=1ULL<<j;adj[j]^=1ULL<<i;
}
int count4(){
 int s=0;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
  int c=pc(A[i]&A[j])-2*!!(A[i]&mask[j]);
  s+=c*(c-1)*(i==j?sz[i]*(sz[i]-1)/2:sz[i]*sz[j]);
 }
 return s/4;
}
int main(int argc,char **argv){
 N=atoi(argv[1]);k=atoi(argv[2]);int reps=atoi(argv[3]),H=atoi(argv[4]),cut=atoi(argv[5]);
 r=atoi(argv[6]);int maxa=r==3?10:5;
 map<pair<int,int>,int> saved;
 int best=INT_MAX;
 for(int rep=0;rep<reps;rep++){
  int f=N%r+(rng()%3)*r;
  if(argc>7)f=atoi(argv[7]);
  n=(N-f)/r+f;int z=0;
  for(int i=0;i<n;i++){
   adj[i]=0;A[i]=(1ULL<<N)-1;mask[i]=0;
   sz[i]=i<n-f?r:1;
   for(int j=0;j<sz[i];j++){id[z]=i;mask[i]|=1ULL<<z++;}
  }
  int score=count4(),err=0;
  for(int it=0;it<H;it++){
   int i=rng()%n,j=rng()%n;if(i==j)continue;
   bool black=adj[i]>>j&1;
   if(!black)toggle(i,j);
   int c=mono(adj[i]&adj[j],k-2);
   int d=delta(i,j);
   int change=black?d-850*c:850*c-d;
   double T=210.*exp(-it*4.0/H);
   if(change<=0||rng()<exp(-change/T)*4294967296.){
    if(black)toggle(i,j);
    score+=black?d:-d;err+=black?-c:c;
   }else if(!black)toggle(i,j);
  }
  if(err)continue;
  if(score!=count4()){cerr<<"diff "<<score<<" "<<count4()<<endl;return 2;}
  if(score>cut||large((1ULL<<n)-1,maxa+1))continue;
  int edges=0;
  for(int i=0;i<n;i++)edges+=sz[i]*pc(A[i]);
  if(saved[{score,edges}]++>0)continue;
  if(score<best){cerr<<"best "<<score<<" edges "<<edges<<" f "<<f<<" rep "<<rep<<endl;best=score;}
  cout<<score<<" "<<N-f<<" ";for(int i=0;i<N;i++)for(int j=0;j<N;j++)cout<<((adj[id[i]]>>id[j])&1);cout<<endl;
 }
}
