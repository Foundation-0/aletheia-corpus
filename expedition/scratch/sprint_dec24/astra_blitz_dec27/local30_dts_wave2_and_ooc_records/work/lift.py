from pathlib import Path
s=Path('quadratic.cpp').read_text()
s=s.replace('#include <bits/stdc++.h>', '''// Search by assigning a new distinct slope to each successive column.
// Inserting a point can only shorten the widest empty arc of a row.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>''')
s=s.replace('long long visits;', 'vector<vector<int>> best;')
s=s.replace(' ++visits;','').replace('c,a[16],L','c,L').replace('  a[d]=j;','')
s=s.replace(' L=m;cerr'+s.split(' L=m;cerr')[1].split(' cout.flush();')[0]+' cout.flush();',' L=m; best=sets;')
s=s.replace('int main(int argc,char**argv){','int main(){')
p=s.index(' n=atoi');q=s.index(' if(v==73)')
s=s[:p]+''' if(!(cin>>n>>v))return 2;
 if(n==11&&v==91){p=11;L=672;}
 else if(n==12&&v==91){p=13;L=746;}
 else if(n==13&&v==73){p=13;L=604;}
 else if(n==12&&v==80){p=11;L=589;}
 else return 2;
 extra=v==80;
''' +s[q:]
s=s[:s.index('  cerr<<done.size()')]+'''
 }
 if(best.empty())return 1;
 for(auto& r:best)for(int x:r)cout<<x<<(x==r.back()?'\\n':' ');
}
'''
s=s.replace(' if(v==57)base={0,4,5,17,19,25,28,35};','')
Path('deliverable/construction/lift_search.cpp').write_text(s)
