struct SwapGraph:Graph{
 struct Pair{int a,b;};
 struct Choice{F x;vector<Pair> pairs;};
 vector<Choice> choices;
 SwapGraph(const Map &m):Graph(m){
   vector<pair<F,int>> tmp;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(F x:{nodes[j],neg(nodes[j])}){
    F z=sumF(nodes[i],x);if(z&&find(z)<0)tmp.emplace_back(norm(z),128*i+j);
   }
   sort(tmp.begin(),tmp.end());
   for(int i=0,j;i<int(tmp.size());i=j){
    j=i+1;while(j<int(tmp.size())&&tmp[j].first==tmp[i].first)j++;
    if(j-i>1){
     Choice c{tmp[i].first,{}};
     for(int k=i;k<j;k++)c.pairs.push_back({tmp[k].second/128,tmp[k].second%128});
     choices.push_back(move(c));
    }
   }
 }
 Mask extend(Mask seen, Mask block, const Choice &c)const{
  bool start=false;
  Mask extra=0;
  for(auto [x,y]:c.pairs){
   Mask pair=bit(x)|bit(y);
   if((pair&seen)==pair)start=true;
   else if(pair&seen)extra|=pair;
  }
  if(!start||!(extra&~(block|seen)))return 0;
  Mask prev;
  do{
   prev=seen;
   for(auto [x,y]:c.pairs){
    Mask p=bit(x)|bit(y);if(p&seen)seen|=p&~block;
   }
   for(auto [x,y,z]:edges){
    Mask p=bit(x)|bit(y)|bit(z),rest=p&~seen;
    if(!(rest&(rest-1)))seen|=rest&~block;
   }
  }while(prev!=seen);
  return seen;
 }
 bool improve(Map &m,bool sideways){
  Mask need=bit(h)-1;
  vector<int> idx;for(int i=h;i<n;i++)idx.push_back(i);mix(idx);
  vector<pair<Mask,F>> alts;
  for(int i:idx){
    Mask bl=bit(i),s=closure(bl);
    for(const auto& c:choices){
     if((extend(s,bl,c)&need)==need)alts.emplace_back(bl,c.x);
    }
  }
  mix(alts);
  for(auto [bl,x]:alts){
    Map b=m;b.h.clear();
    for(int i=h;i<n;i++)if(!(bit(i)&bl))b.h.push_back(nodes[i]);
    b.h.push_back(x);
    if(Graph(b).prune(b)&& (b.h.size()<m.h.size()||sideways)){
      m=move(b);return true;
    }
  }
  return false;
 }
};
