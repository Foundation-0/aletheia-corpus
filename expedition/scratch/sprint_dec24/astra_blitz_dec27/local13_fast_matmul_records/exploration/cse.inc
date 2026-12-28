using Lin=vector<int>;
Map build(const Map &want){
 Map m=want;
 m.h.clear();
 V pool;for(int i=0;i<m.n;i++)pool.push_back(atom(i));
 vector<Lin> rows;
 for(F x:m.t){
  Lin a;for(int j=0;j<m.n;j++)if(int c=coef(x,j))a.push_back((j+1)*c);
  if(a.size()>1)rows.push_back(a);
 }
 while(!rows.empty()){
  int count[256][512]={};
  int best=0;
  vector<pair<int,int>> choices;
  for(auto &a:rows){
   for(int i=0;i<(int)a.size();i++)for(int j=i+1;j<(int)a.size();j++){
    int x=abs(a[i]),y=a[i]>0?a[j]:-a[j];
    int v=++count[x][y+256];
    if(v>best){choices.clear();best=v;}
    if(v==best)choices.emplace_back(x,y);
   }
  }
  auto [x,y]=choices[pick(choices.size())];
  F z=sumF(pool[x-1],signF(pool[abs(y)-1],y));
  if(!z)throw runtime_error("sum");
  pool.push_back(z);m.h.push_back(z);
  for(auto &a:rows)for(int sign:{1,-1}){
   auto p=find(a.begin(),a.end(),sign*x),q=find(a.begin(),a.end(),sign*y);
   if(p!=a.end()&&q!=a.end()){a.erase(q);a.erase(p);a.push_back(sign*int(pool.size()));}
  }
  rows.erase(remove_if(rows.begin(),rows.end(),[](const Lin &a){return a.size()<2;}),rows.end());
 }
 if(!Graph(m).prune(m))throw runtime_error("closure");
 return m;
}
