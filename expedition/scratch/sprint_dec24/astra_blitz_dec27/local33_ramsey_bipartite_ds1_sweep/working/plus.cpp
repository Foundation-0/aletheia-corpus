#define main oldmain
#include "ext.cpp"
#undef main
int main(){
 init();mt19937_64 rng(373);
 for(int it=0;it<200;it++){
 vector<U> atoms={~0ULL};
 for(int i=0;i<5;i++){
 int z=i? (i==1? (it%2?1:4) : rng()%64):0;
 vector<U> a;
 for(U x:atoms)for(U y:{x&G[0][z],x&G[1][z],x&b(z)})if(y)a.push_back(y);
 if(a.size()>20)break;
 atoms=a;
 }
 for(int s=0;s<(1<<atoms.size());s++){
 U A=0;for(int r=s;r;r&=r-1)A|=atoms[pos(r)];
 if(pop(A)<28||!freeof(C[0][4],A)||!enough(C[1][6],~A)||!freeof(J[1][6],~A))continue;
 cout<<hex<<A<<endl;return 0;
 }
 }
}
