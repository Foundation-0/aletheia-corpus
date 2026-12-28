#include <bits/stdc++.h>
using namespace std;
int main(){
 mt19937 rnd(1299);
 for(int p=8;p<=16;p++){
  int count=0;
  for(int s=0;s<2000000&&count<6;s++){
   int F=rnd()%p,G=rnd()%p,H=rnd()%p,J=rnd()%p,K=rnd()%p,L=rnd()%p;
   int u[]={0,G-K,-F+G-K,G-H+J-L,J-L,G-H+J-K-L,-F+G+J-K-L,G};
   int v[]={0,-F+G+J-K,-F+G,-H+J,-H+J-L,-F+G-H+J-K,-F+G-H+J-L,J};
   int a=0,b=0,c=0;
   for(int i=0;i<8;i++){
    a|=1<<((u[i]+p*10)%p);b|=1<<((v[i]+p*10)%p);c|=1<<((u[i]-v[i]+p*10)%p);
   }
   if(__builtin_popcount(a)==8&&__builtin_popcount(b)==8&&__builtin_popcount(c)==8){
    cout<<"{"<<p<<","<<F<<","<<G<<","<<H<<","<<J<<","<<K<<","<<L<<"},\n";count++;
   }
  }
 }
}
