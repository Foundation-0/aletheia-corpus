s=open("search.cpp").read()
s=s.replace('int mid[MAX][10][10];', '''// Number of free places ignoring midpoints and interior-interior conflicts.
inline int count4(int i){
 int *r=row[i],cnt=0;
 for(int j=0;j<=M-4*n;j+=64){
  U s=freeD.slice(j)&freeD.slice(j-r[1])&freeD.slice(j-r[2])&freeD.slice(j-r[3]);
  cnt+=__builtin_popcountll(s);
 }
 return cnt;
}
int tries=0,bestx[10];
double high;
inline void score(int i){
 tries--;
 double merit=1;
 int least=1000;
 for(int j=i+1;j<n;j++){
  int c=count4(j);
  if(c<k-3)return;
  least=min(least,c);
  merit*=c;
 }
 merit*=least;
 if(merit>high){
  high=merit;
  for(int h=4;h<=k;h++)bestx[h]=row[i][h];
 }
}
int ahead;
''')
s=s.replace('if(dfs<4>(i+1,depth+1))return true;', '''if(i<ahead){score(i);}else if(dfs<4>(i+1,depth+1))return true;''')
s=s.replace('if(steps<=end||steps<=0)return false;', 'if(steps<=end||steps<=0||(i<ahead&&tries==0))return false;')
s=s.replace('void output(){','''bool trial(){
 Bits start=freeD;
 ahead=max(0,n-mode%100);
 steps=lim*10;
 for(int i=0;i<ahead;i++){
  int p=i,least=10000;
  for(int j=i;j<n;j++){
   int c=count4(j)+int(rnd(5));
   if(c<least)p=j,least=c;
  }
  swap(row[p],row[i]);
  tries=mode/100;high=0;
  dfs<4>(i,(k-3)*i);
  if(!high||steps<=0){freeD=start;return false;}
  for(int h=4;h<=k;h++){
   row[i][h]=bestx[h];
   for(int l=0;l<h;l++)freeD.flip(abs(row[i][l]-bestx[h]));
  }
 }
 steps=lim;
 if(dfs<4>(ahead,ahead*(k-3)))return true;
 freeD=start;return false;
}
void output(){''')
s=s.replace('if(dfs<4>(0,0))','if(trial())').replace('(rep+1)%10000','(rep+1)%1000')
open("look.cpp","w").write(s)
