// Independent count at n<=10: containment of 1+c means some block restricted to entries > (min outside) contains c.
// Here tested directly from definition by subset recursion of deletions, no use of that criterion.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int main(int a,char**v){int n=atoi(v[1]);V s={0,2,3,5,1,4},t={0,2,5,1,3,4};V p(n);iota(p.begin(),p.end(),0);
 int first=atoi(v[2]); vector<int> masks;for(int m=0;m<(1<<n);m++)if(__builtin_popcount(m)==6)masks.push_back(m);
 swap(p[0],p[first]);sort(p.begin()+1,p.end());long A=0,B=0,N=0;
 do{N++;bool x=false,y=false;for(int m:masks){int k[6],r[16],c=0;for(int i=0;i<n;i++)if(m>>i&1){r[i]=c;k[c++]=i;}
   bool xs=!x,ys=!y;for(int i=0;i<6&&(xs||ys);i++){int q=p[k[i]];while(!(m>>q&1))q=p[q];if(r[q]!=s[i])xs=false;if(r[q]!=t[i])ys=false;}
   if(xs)x=true;if(ys)y=true;if(x&&y)break;}A+=!x;B+=!y;}while(next_permutation(p.begin()+1,p.end()));
 printf("%ld %ld %ld\n",N,A,B);}
