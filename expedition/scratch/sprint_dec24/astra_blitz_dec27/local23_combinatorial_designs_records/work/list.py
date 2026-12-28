s=open("beam.cpp").read()
s=s.replace('int cutoff[100];',open('suffix.inc').read()+'\nint cutoff[100];')
s=s.replace('if(i<ahead){score(i);}else if(dfs<4>(i+1,depth+1))return true;', 'if(i<ahead){score(i);}else g[i].add(r);')
s=s.replace('||(i<ahead&&tries==0)', '||(i<ahead?tries==0:g[i].size==NOPT)')
s=s.replace('if(dfs<4>(ahead,ahead*(k-3)))return true;', '''Pool q[MAX];
 for(int i=ahead;i<n;i++){
  g[i].clear();steps=lim;
  dfs<4>(i,i*(k-3));
  q[i]=g[i].all;
  hits[i]++;
  optionSum[i]+=g[i].size;
  if(!g[i].size){freeD=start;return false;}
 }
 dcount=k*(k+1)/2-6;
 if(join(0,(1u<<n)-(1u<<ahead),q))return true;''')
s=s.replace('cerr<<" counts";','cerr<<" choices";for(int t=ahead;t<n;t++)cerr<<" "<<hits[t]<<"/"<<optionSum[t]/max(1LL,hits[t]);cerr<<" visits";for(int t=0;t<n-ahead;t++)cerr<<" "<<visited[t];cerr<<" counts";')
s=s.replace('rep%1000000','rep%100000').replace('if((rep+1)%1000==0)','if((rep+1)%10000==0||rep==999)')
open('list.cpp','w').write(s)
