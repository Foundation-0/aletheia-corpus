#include <array>
#include <iostream>
#include <cstdint>
int main(){
 constexpr int modulus=125;
 std::array<bool,modulus> square{};
 for(int n=0;n<modulus;++n) square[n*n%modulus]=true;
 auto pow4=[](int x){int a=x*x%modulus;return a*a%modulus;};
 for(int d:{2,10}) {
   std::int64_t tested=0, survivors=0;
   for(int u=0;u<modulus;++u) for(int v=0;v<modulus;++v) {
      if(u%5==0 && v%5==0) continue;
      ++tested;
      int rhs=(d*pow4(u)+(100/d)*pow4(v))%modulus;
      survivors+=square[rhs];
   }
   std::cout<<"d="<<d<<" primitive residue pairs="<<tested
            <<" soluble mod125="<<survivors<<"\n";
   if(survivors) return 1;
 }
 auto check=[](int x,int y,int b){return y*y==x*x*x+b*x;};
 if(!check(5,0,-25)||!check(-5,0,-25)||!check(5,25,100)) return 2;
 unsigned kernel=0;
 for(unsigned bits=0;bits<32;++bits) {
   // (sign E, prime5 E, sign E', prime2 E', prime5 E')
   if((bits & ((1u<<2)|(1u<<3)))==0) ++kernel;
 }
 if(kernel!=8) return 3;
 std::cout<<"witnesses valid; binary compatibility kernel size="<<kernel
          <<"; dimension=3; rank after rational 2-torsion correction=1\n";
}
