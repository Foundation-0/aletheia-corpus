#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <array>
#include <vector>
#include <random>
using namespace std;
struct Pair{int u=0,v=0;};
using Inst=array<Pair,32>;
mt19937_64 rng;
int r(int n){return rng()%n;}
int n,D,mode,w,upper,target,best,countb;
bool desc(const Inst &x,int i,int sum,int lo,int hi){
 if(i==n){
  int t=max(2*hi-sum,sum-2*lo);
  if(t<target)return false;
  if(t<best)best=t,countb=0;
  if(t==best)countb++;
  return true;
 }
 int a=sum-x[i].u,b=sum+x[i].v;
 if(a>=hi-best && !desc(x,i+1,a,min(lo,a),hi))return false;
 if(b<=lo+best && !desc(x,i+1,b,lo,max(hi,b)))return false;
 return true;
}
void dump(const Inst &x,int rank){
 printf("m=%d D=%d type=%d value=%d count=%d ",n,D,mode,rank,countb);
 for(int i=0;i<n;++i)printf("(%d,%d)",x[i].u,x[i].v);
 printf("\n");fflush(stdout);
}
int calls;
int score(const Inst &x,int limit){
 calls++;
 target=limit; best=upper+1;countb=0;
 if(!desc(x,0,0,0,0))return -1;
 if(best>upper){dump(x,best);exit(0);}
 return best;
}
const vector<vector<Pair>> seeds={
 {{4,4},{5,11},{12,2},{8,8},{2,12},{11,5},{4,4},{5,11},{12,2},{8,8},{2,12},{11,5}},
 {{6,2},{3,13},{12,2},{8,8},{2,12},{11,5},{4,4},{5,11},{12,2},{8,8},{2,12},{13,3},{2,6},{12,4}},
 {{12,2},{5,11},{4,4},{11,5},{2,12},{8,8},{12,2},{5,11},{4,4},{4,12},{12,0},{1,15},{12,2},{8,8},{0,14}}
};
Pair flip(Pair x){return {x.v,x.u};}
Pair fresh(){int a=1+r(D-1);return {a,r(3)?D-a:1+r(D-a)};}
void sym(Inst &x){
 for(int i=w;i<n;++i){
  if(mode==1)x[i]=x[i-w];
  if(mode==2)x[i]=flip(x[n-1-i]);
  if(mode==3 && i<n-1)x[i]=flip(x[n-2-i]);
  if(mode==4)x[i]=flip(x[2*w-1-i]);
 }
 if(mode==2 && n%2)x[w-1]={min(x[w-1].u,D/2),min(x[w-1].u,D/2)};
 if(mode==3){
  int a=x[n-1].u;
  if(n%2==0)x[w-2]={min(x[w-2].u,D/2),min(x[w-2].u,D/2)};
  x[n-1]={a,D-a};
  x[w-1]=flip(x[n-1-w]);
  if(n%2==0)x[w-1]=flip(x[w-3]);
 }
}
void mut(Inst &x){
 int i=r(w),j=r(w); if(mode==3 && i==w-1)i=n-1; int s=(1+r(max(1,D/16)))*(r(2)?1:-1);
 Pair p=x[i];
 switch(r(22)){
 case 0:case 1:case 2:p=fresh();break;
 case 3:x[i]=flip(p);return;
 case 4:swap(x[i],x[j]);return;
 case 5:if(i>=w)return;if(i>j)swap(i,j);reverse(x.begin()+i,x.begin()+j+1);for(;i<=j;++i)x[i]=flip(x[i]);return;
 case 6:p={x[j].u,D-x[j].u};break;
 case 7:p.v=D-p.u;break;
 case 8:case 9:case 10:p.u+=s;break;
 case 11:case 12:case 13:p.v+=s;break;
 case 14:case 15:case 16:
 if(i==j)return;
 if(x[j].u-s>=0&&x[j].v+s>=0&&p.u+s>=0&&p.v-s>=0)x[j].u-=s,x[j].v+=s,p.u+=s,p.v-=s;
 break;
 default:p.u+=s;p.v-=s;
 }
 if(p.u>=0&&p.v>=0&&p.u+p.v<=D&&p.u+p.v>=D/5)x[i]=p;
}
int main(int argc,char**argv){
 int id=atoi(argv[1]), epochs=atoi(argv[2]),steps=atoi(argv[3]);rng.seed(id+12831);
 for(int q=0;q<epochs;q++){
  n=12+(q%13);
  mode=(q/13+id)%4;
  if(n%2 && mode==1)mode=2;
  w=mode==0?n:mode==1?n/2:mode==2?(n+1)/2:(n/2+1);
  D=(int[]){31,47,63,127,40,55,39,41,71,95,57,79,23}[r(13)];
  upper=D*9/8;calls=0;
  Inst elite;int ev=-1,ec=0;
  for(int round=0;round<5;++round){
   Inst x{};
   if(round>=3){x=elite;for(int b=0;b<5;++b)mut(x);}
   else if(round==2){for(int i=0;i<n;++i)x[i]=fresh();}
   else{
    vector<Pair> a=seeds[(round==0)?0:1+r(2)];
    while((int)a.size()<n)a.insert(a.begin()+r(a.size()+1),r(2)?Pair{0,16}:Pair{16,0});
    while((int)a.size()>n)a.erase(a.begin()+r(a.size()));
    for(int i=0;i<n;++i){
     int u=(a[i].u*D+8)/16,v=(a[i].v*D+8)/16;
     x[i]={u,min(D-u,v)};
    }
   }
   sym(x);int val=score(x,0),c=countb;
   for(int t=0;t<steps;t++){
    if(val>ev||(val==ev&&c<ec))elite=x,ev=val,ec=c;
    Inst y=x;
    int k=r(6)?1:2+r(3);while(k--)mut(y);sym(y);
    int heat=(steps-t)*D/(steps*(round>=3?20:12));
    int relax=0;while(heat&&r(8)<4)relax+=1+r(heat);
    int value=score(y,max(0,val-relax));
    if(value>val||(value>=0&&(relax>0||countb<=c||!r(16))))x=y,val=value,c=countb;
   }
  }
  score(elite,0);printf("q=%d calls=%d ",q,calls);dump(elite,ev);
 }
}
