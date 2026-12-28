s=open('fast.cpp').read()
s=s.replace('  L need=full^have;', '''  L need=full^have;
  if(rem>=2){
   auto score=[&](int x){
    L u=have;
    for(int i=0;i<k;i++)u|=loc[add(x,known[i])]|loc[add(x,opp[known[i]])];
    return __builtin_popcount(close(u))*10+__builtin_popcount(touch[x]&need)*3;
   };
   vector<pair<int,int>> sel;
   for(int j=0;j<c;j++)sel.emplace_back(-score(opt[j]),opt[j]);
   sort(sel.begin(),sel.end());
   for(int j=0;j<c;j++)opt[j]=sel[j].second;
  }''').replace('  int cost=5;', '  int cost=5;').replace('for(int k=0;k<=budget;k++){','for(int k=s<2?0:budget;k<=budget;k++){').replace('if(s==2){cout<<"found "','if(true){cout<<"found "')
open('seek.cpp','w').write(s)
