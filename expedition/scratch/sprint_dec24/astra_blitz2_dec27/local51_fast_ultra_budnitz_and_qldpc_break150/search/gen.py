from twisted import *
print("""#pragma once
#define RECT_MODEL_ONLY
#include "search_cofactors.cpp"
#undef RECT_MODEL_ONLY
#include <array>
#include <string>

struct Twist {
  string swaps;                  // One entry per nonzero block of A in row order.
  vector<int> u,v;               // Coefficients of the signed shifts.
};""")
for f,p in [(six,89),(eight,193)]:
 print("const vector<Twist> T%d={"%(6 if f==six else 8))
 for q,(s,L,K,A,pi,X) in enumerate(twists(f,p)):
  if not q in ([0,1,6] if f==six else [4,16]):continue
  print('  {"'+''.join(map(str,s))+'",')
  for n,h in enumerate(L):
   a=min((max(min(x,p-x) for x in [(z*t)%p for z in h]),t) for t in range(1,p))[1]
   print('   {'+','.join(str((z*a+p//2)%p-p//2) for z in h)+('},' if n==0 else '}},'))
 print('};')
