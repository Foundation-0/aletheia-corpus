#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int q=8,r=4,k=19;
int pc(int x){return __builtin_popcount(x);}
struct Row{int a,b,e,d;};
int penalty(const Row& x,const Row& y){
 int z=2-pc(x.e&y.e);
 int u=pc(x.a&y.a),v=pc(x.b&y.b),p=pc(x.b&y.a),t=pc(x.a&y.b);
 if(x.d==y.d)u+=v,v=0;
 auto cost=[&](int l){return max(0,l-z);};
 return cost(u)+cost(v)+cost(p)+cost(t);
}
mt19937 rng;int R(int n){return rng()%n;}
Row X[50];
vector<Row> opt;
int diff[50];
int best=99999;
int alt(int x,int n){
 int i=R(n);while(!(x>>i&1))i=R(n);
 int j=R(n);while(x>>j&1)j=R(n);
 return x^(1<<i)^(1<<j);
}
int main(int argc,char**argv){
 q=atoi(argv[1]);r=atoi(argv[2]);k=atoi(argv[3]);rng.seed(atoi(argv[4]));
 for(int a=1;a<(1<<q);a++)if(pc(a)>=2&&pc(a)<=4)
 for(int b=1;b<(1<<q);b++)if(pc(b)>=2&&pc(b)<=4)
 for(int e=0;e<(1<<r);e++)if(pc(a)+pc(b)+pc(e)==7&&pc(a&b)+pc(e)<=2)
 for(int d=1;d<=3;d++)opt.push_back({a,b,e,d});
 for(int iter=1;iter<=2000;iter++){
  for(int i=0;i<k;i++)X[i]=opt[R(opt.size())];
  int score=0;fill(diff,diff+k,0);
  for(int i=0;i<k;i++)for(int j=0;j<i;j++){
    int v=penalty(X[i],X[j]);score+=v;diff[i]+=v;diff[j]+=v;
  }
  int steps=300000;double temp=.78;
  for(int u=0;u<steps;u++){
   if(u%1000==0)temp*=.991;
   int i=R(k);
   if(R(10)<7)while(!diff[i])i=R(k);
   Row y=X[i];int mode=R(10);
   if(mode<2)y=opt[R(opt.size())];
   else if(mode==2)y.d=1+R(3);
   else if(mode==3)swap(y.a,y.b);
   else if(mode==4&&y.e&&pc(y.e)<r)y.e=alt(y.e,r);
   else if(mode==5){
    int arr[3]={y.a,y.b,y.e};int p=R(3),s=R(3);if(p==s||(!r&&(s==2||p==2)))continue;
    if(pc(arr[p])<=(p==2?0:2)||pc(arr[s])>=(s==2?min(r,2):4))continue;
    int h=R(p==2?r:q),j=R(s==2?r:q);while(!(arr[p]>>h&1))h=R(p==2?r:q);while(arr[s]>>j&1)j=R(s==2?r:q);
    arr[p]^=1<<h;arr[s]^=1<<j;y.a=arr[0];y.b=arr[1];y.e=arr[2];
   }
   else if(R(2))y.a=alt(y.a,q);else y.b=alt(y.b,q);
   if(pc(y.a&y.b)+pc(y.e)>2)continue;
   int c=0,C[50];for(int j=0;j<k;j++)if(i!=j)c+=(C[j]=penalty(y,X[j]));
   int delta=c-diff[i];
   if(delta>0&&rng()>exp(-delta/temp)*4294967296.)continue;
   for(int j=0;j<k;j++)if(i!=j)diff[j]+=C[j]-penalty(X[i],X[j]);
   X[i]=y;diff[i]=c;score+=delta;
   if(score<best){
     best=score;cerr<<q<<" "<<r<<" "<<k<<" best "<<best<<" cycle "<<iter<<" step "<<u<<endl;
     ofstream f(argv[5]);for(int h=0;h<k;h++)f<<X[h].a<<" "<<X[h].b<<" "<<X[h].e<<" "<<X[h].d<<" "<<diff[h]<<"\n";
     if(best==0)return 0;
   }
  }
  if(iter%50==0)cerr<<"iteration "<<iter<<endl;
 }
}
