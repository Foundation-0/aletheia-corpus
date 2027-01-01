#include <cstdint>
#include <iostream>
#include <vector>
// Exact finite cyclic-cover model. This is not a numerical proof of Fredholm/BSD.
int main() {
  std::uint64_t composition_checks=0, recovery_checks=0, kernel_checks=0;
  for(int m=1;m<=24;++m) for(int n=1;n<=24;++n) {
    int kernel=0;
    std::vector<int> counts(n), sum(n);
    for(int k=0;k<m*n;++k) {
      int j=k%n; // μ_mn → μ_n, z ↦ z^m
      ++counts[j];
      sum[j]+=j*j+3*j+1;
      kernel += j==0;
    }
    if(kernel!=m) return 1;
    ++kernel_checks;
    for(int j=0;j<n;++j) {
      if(counts[j]!=m || sum[j]!=m*(j*j+3*j+1)) return 2;
      ++recovery_checks; // lift and exact average recover this witness
    }
    for(int a=1;a<=12;++a)
      for(int k=0;k<a*m*n;++k) {
        if((k%(m*n))%n!=k%n) return 3;
        ++composition_checks;
      }
  }
  std::cout<<"PASS: finite cyclic-kernel checks "<<kernel_checks
           <<"; lift/average checks "<<recovery_checks
           <<"; composition checks "<<composition_checks<<"\n";
}
