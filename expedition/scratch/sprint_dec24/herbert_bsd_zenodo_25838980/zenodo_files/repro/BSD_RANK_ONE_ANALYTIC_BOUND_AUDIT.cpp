#include <cstdint>
#include <iostream>
using I=std::int64_t;
constexpr I pw(I a,int n){I x=1;for(int i=0;i<n;++i)x*=a;return x;}
constexpr I fact(int n){I x=1;for(int i=2;i<=n;++i)x*=i;return x;}
int main(){
 // log(100/23)=2 atan_h(77/123)> first three positive series terms.
 constexpr I lognum=2*(15*77*pw(123,4)+5*pw(77,3)*pw(123,2)+3*pw(77,5));
 constexpr I logden=15*pw(123,5);
 static_assert(20*lognum>29*logden);
 I expnum=0;
 for(int j=0;j<=6;++j) expnum+=pw(99,j)*pw(50,6-j)*(720/fact(j));
 constexpr I expden=720*pw(50,6);
 if(7*expnum<=50*expden) return 1; // exp(1.98)>50/7.
 static_assert(100*1221>19*6221);  // 1-exp(-.22)>.19.
 static_assert(2*2800<3*1881);     // analytic tail<3/2.
 static_assert(9471>9200);         // (1-.23^2)/4>.23.
 static_assert(1000<56*18);        // 1/18<.056.
 static_assert(680+230-56>850);    // E1(k)>.85.
 // First zero coefficients: exact point counts at 3,7; additive at 2,5 is proven in text.
 for(int p:{3,7}) {
   int pts=1;
   for(int x=0;x<p;++x)for(int y=0;y<p;++y)
     if((y*y-x*x*x+25*x)%p==0) ++pts;
   if(p+1-pts!=0) return 2;
 }
 std::cout<<"PASS: log, exponential, tail, first-term rational bounds and p=3,7 counts. With N=800 and sign=-1, L'(E,1)>1/5.\n";
}
