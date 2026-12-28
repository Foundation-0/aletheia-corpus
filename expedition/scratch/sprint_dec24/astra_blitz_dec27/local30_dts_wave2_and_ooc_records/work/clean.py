from pathlib import Path
import re
s=Path('bp.cpp').read_text()
o=Path('opt.cpp').read_text()
s=s.replace('#include <bits/stdc++.h>', '''// Bounded search for a family of rulers. Use replay.cpp for a short,
// integer-only reconstruction from a saved partial family.
#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
''')
s=s.replace('const int B=1024;', '''const int B=1024;
bool pressure, shuffled, useCount;
int nSamples;
''')
s=s.replace('const int nSamples=256;', '').replace('opt[30][nSamples]','opt[30][384]')
s=s.replace('round<9','round<(pressure?15:9)').replace('round==8','round==(pressure?14:8)').replace('0.19*price','(pressure?0.085:0.19)*price').replace('branch=20000','branch=pressure?8500:20000').replace('  all(4,v,s);','  if(shuffled)for(int l=s;l>1;--l)swap(v[l-1],v[rr(l)]);all(4,v,s);')
s=s[:s.index('int main(')]+o[o.index('int val('):o.index('int main(')].replace('int tries2, o[40],scores[B];','int scores[B];').replace('long long cnt;','')+'''
void releaseRow(int &c){
 if(useCount){
 int a=rr(c);if(rr(2))a=c-1;
    swap(o[a],o[--c]); update(rows[o[c]]);
    if(c&&rr(3)==0){
     a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
    }
 } else {
  int a=c-1;if(rr(3)==0)a=rr(c);swap(o[a],o[--c]); update(rows[o[c]]);
 }
}

bool chooseRow(int c,int nodes){
 if(!useCount)return select1(c,nodes);
 int p=nearest(c);swap(o[p],o[c]);
 return fillone(o[c],c,nodes,24);
}

int main(){
 string method;
 int nodes,iter,rsts;
 if(!(cin>>n>>k>>m>>method>>st>>nodes>>iter>>rsts>>term>>loosen))return 2;
 if(n<3||n>25||k<5||k>9||m< n*k*(k+1)/2||m>1000||
    term<2||term>min(n,12)||loosen<0||loosen>40||nodes<1||
    nodes>500000||iter<1||iter>10000||rsts<1||rsts>100000)return 2;
 useCount=method=="opt";shuffled=method=="shuffle";pressure=method=="advance";
 if(!useCount && !shuffled && !pressure && method!="bp")return 2;
 nSamples=pressure?384:256;
 for(int i=0;i<B;++i)scores[i]=round(1e5*log(max(.1,i-k+4.)));
''' +s[s.index(' for(int t=0;t<n*4;'):s.index('     cerr<<"success')] +'''
     return 0;
    }
    if(!c)break;
    releaseRow(c);
   }
   if(chooseRow(c,nodes)){int i=o[c];update(rows[i]=cur);++c;}
   else if(c)releaseRow(c);
  }
 }
 return 1;
}
'''
for a in ['int counts[40],tries[40];','++tries[num];','++counts[num];','pos[14],','long long cc[40],tc,tests,ncand[40];','int used[60];','++cc[t];','++tc;','ncand[R]+=len[R];','++tests;']:
 s=s.replace(a,'')
s=s.replace('gen(int i,int num,int nodes)','gen(int i,int nodes)').replace('gen(i,c,nodes)','gen(i,nodes)')
s=s.replace('int ds[12][12];','int ds[12][12];\n// Add compatible interior marks one at a time with a node budget.').replace('struct Shell{','// a,b are the two outer gaps. The mask indexes distances down from m.\nstruct Shell{').replace('void all(int','// Enumerate bounded lists of completions for the final rows.\nvoid all(int').replace('bool matchrows','// A distance masks out every remaining candidate that contains it.\nbool matchrows').replace('bool select1','// Penalize distances with high expected demand in sampled completions.\nbool select1')
Path('deliverable/construction/search.cpp').write_text(s)
