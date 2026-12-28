#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U G[2][64];vector<U> C[2][8],J[2][8];
int pop(U x){return __builtin_popcountll(x);}
int pos(U x){return __builtin_ctzll(x);}
U b(int i){return U(1)<<i;}
void rec(int t,U a,U later,U p){
 int r=pop(p);C[t][r].push_back(p);
 if(r>=6)return;
 for(U x=a;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)if(!(G[t][pos(x)]&b(pos(y))))J[t][r+2].push_back(p|b(pos(x))|b(pos(y)));
 while(later){int i=pos(later);later&=later-1;rec(t,a&G[t][i],later&G[t][i],p|b(i));}
}
void init(){
 for(int i=0;i<64;i++)for(int j=0;j<64;j++)if(i!=j){
 int x=i^j;G[((x^(x>>1))^pop(x&(x>>1)&21))&1][i]|=b(j);}
 for(int i:{0,1}){rec(i,~0ULL,~0ULL,0);for(int r=2;r<=7;r++)cerr<<C[i][r].size()<<"+"<<J[i][r].size()<<" ";cerr<<endl;}
}
bool freeof(vector<U> &v,U A){for(U x:v)if(!(x&~A))return false;return true;}
bool enough(vector<U>&v,U A){for(U x:v)if(pop(x&~A)<2)return false;return true;}
bool check(U A,U B,bool red){
 if(red){
 if(!freeof(J[0][4],A&B)||!freeof(C[1][5],~(A|B)))return false;
 for(U x:C[0][4])if(pop(x&~A)+pop(x&~B)<=1)return false;
 }else{
 if(!freeof(C[0][4],A&B)||!freeof(J[1][5],~(A|B)))return false;
 for(U x:C[1][5])if(pop(x&A)+pop(x&B)<=1)return false;
 }
 return true;
}
int main(){
 init();mt19937_64 rng(722);
 for(int it=0;it<100;it++){
 vector<U> atoms={~0ULL};
 for(int i=0;i<4;i++){
 int z=i? (i==1? (it%2?1:4) : rng()%64):0;
 vector<U> a;
 for(U x:atoms)for(U y:{x&G[0][z],x&G[1][z],x&b(z)})if(y)a.push_back(y);
 if(a.size()>19)break;
 atoms=a;
 }
 vector<U> ans;
 for(int s=0;s<(1<<atoms.size());s++){
 U A=0;for(int r=s;r;r&=r-1)A|=atoms[pos(r)];
 if(pop(A)<19 || pop(A)>36 ||!enough(C[1][6],A)||!freeof(J[1][6],A))continue;
 ans.push_back(~A);
 }
 cerr<<it<<" "<<atoms.size()<<" "<<ans.size()<<endl;
 for(U a:ans)for(U t:ans)if(a<t && pop(a&t)<=32)for(bool c:{true,false})if(check(a,t,c)){cout<<hex<<a<<" "<<t<<" "<<c<<endl;return 0;}
 }
}
