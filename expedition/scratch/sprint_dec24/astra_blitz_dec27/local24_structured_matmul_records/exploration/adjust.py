s=open("exact.cpp").read().split('int main')[0]
s=s.replace('long long calls[8];','').replace('  calls[rem]++;','').replace('L loc[19683]={};','L loc[19683]={}, touch[19683]={};').replace('if(b)rules.push_back({(1u<<i)|(1u<<j),b});','''touch[add(forms[i],a)]|=(1u<<i)|(1u<<j);
   if(b)rules.push_back({(1u<<i)|(1u<<j),b});''')
s=s.replace('bool search(L have,int rem){','''// A terminal without any relation yet must occur in a new relation.
// With one helper left it must be the sum or difference of that
// helper and some other terminal or previously selected helper.
bool search(L have,int rem,L isolated){''')
s=s.replace('  for(int i=1;i<k;i++)','''  if(rem==1 && isolated){
   int t=forms[__builtin_ctz(isolated)];
   auto consider=[&](int x){
    if(!x||block[x])return;
    L touched=touch[x];
    for(int y:helpers)touched|=loc[add(x,y)]|loc[add(x,opp[y])];
    if((isolated&~touched)!=0)return;
    for(int i=1;i<k;i++)for(int j=0;j<i;j++)
     if(add(known[i],known[j])==x||add(known[i],opp[known[j]])==x){
       opt[c++]=x;return;
     }
   };
   for(int f:forms)if(f!=t){consider(add(t,f));consider(add(t,opp[f]));}
   for(int f:helpers){consider(add(t,f));consider(add(t,opp[f]));}
  }else for(int i=1;i<k;i++)''')
s=s.replace('   helpers.push_back(x);','''   L left=isolated&~(touch[x]|seen);
   helpers.push_back(x);''').replace('search(close(seen),rem-1)','search(close(seen),rem-1,left)').replace('bool solve(int k){return search(close(start),k);}', '''bool solve(int k){
  L isolated=full^start;
  for(auto rule:rules)isolated&=~rule.b;
  return search(close(start),k,isolated);
 }''')
s=s.replace('int norm(', 'int canonical(').replace('return norm(', 'return canonical(').replace('using namespace std;', '''using namespace std;
// A vector is stored as a base-three integer. Two short addition tables
// implement digitwise field addition without cross-coordinate carries.''')
s=s.replace('struct Linear{','''// Required forms and coordinate wires are called terminals. Each has
// a bit. Extra wires (helpers) are enumerated after closing all rules
// whose operands are already available. Each form is stored up to sign.
struct Linear{''').replace('   int x=opt[j];block[x]=true;','''   // Earlier siblings remain forbidden. If one is used later it
   // can be moved forward to the earlier branch without added cost.
   int x=opt[j];block[x]=true;''')
open('core.cpp','w').write(s)
