#include "gate.h"
#include <iostream>
int main(){
 int reads=0;
 auto box=[&](){++reads;return 7.f;};
 float poisoned=gate::choose_half(255, 100, std::numeric_limits<float>::infinity(), box);
 if(!std::isnan(poisoned)||reads) return 1;
 if(gate::choose_half(1, 100, 3.f, box)!=3.f||reads) return 2;
 if(gate::choose_half(255, 100, 9.f, box)!=7.f||reads!=1) return 3;
 std::cout << "PASS 3/3\n";
}
