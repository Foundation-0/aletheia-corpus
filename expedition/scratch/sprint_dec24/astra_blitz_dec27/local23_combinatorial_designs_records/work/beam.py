s=open('look.cpp').read()
s=s.replace('int tries=0,bestx[10];','''int tries=0,bestx[10];
int starts[100],total[100];
inline int option(int i,int t){
 int *r=row[i],cnt=0;
 U w[10];
 int l=0;
 for(int j=0;j<=M-4*n;j+=64){
  U s=freeD.slice(j);
  for(int h=1;h<t;h++)s&=freeD.slice(j-r[h]);
  w[l++]=s;
  cnt+=__builtin_popcountll(s);
 }
 if(!cnt)return -1;
 unsigned rank=rnd(cnt);
 for(int p=0;p<l;p++){
  unsigned c=__builtin_popcountll(w[p]);
  if(rank<c){
   int x=64*p+__builtin_ctzll(_pdep_u64(U(1)<<rank,w[p]));
   for(int a=0;a<t;a++)for(int b=a+1;b<t;b++)if(r[a]+r[b]==2*x)return -1;
   return x;
  }
  rank-=c;
 }
 return -1;
}''')
s='#include <immintrin.h>\n'+s
s=s.replace('int ahead;', '''int ahead;
inline void flip(int *r,int h){for(int l=0;l<h;l++)freeD.flip(abs(r[l]-r[h]));}
void sample(int i){
 int *r=row[i];
 for(int trial=0;trial<mode/100;trial++){
  int h=4;
  for(;h<=k;h++){
   int x=option(i,h);
   if(x<0)break;
   r[h]=x;
   flip(r,h);
  }
  if(h>k)score(i);
  while(h>4)flip(r,--h);
 }
}''')
s=s.replace('dfs<4>(i,(k-3)*i);', '''++starts[i];total[i]+=least;
  if(least>45)sample(i);
  else dfs<4>(i,(k-3)*i);''')
s=s.replace('steps=lim;\n if(dfs', '''for(int i=ahead;i<n;i++){starts[i]++;total[i]+=count4(i);}
 steps=lim;
 if(dfs''')
s=s.replace("cerr<<endl;", """cerr<<" counts";
 for(int i=0;i<n;i++)cerr<<' '<<starts[i]<<'/'<<total[i]/max(starts[i],1);
 cerr<<endl;""")
s=s.replace('if(need>1)cnt','if(need>1&&i<ahead)cnt')
open('beam.cpp','w').write(s)
