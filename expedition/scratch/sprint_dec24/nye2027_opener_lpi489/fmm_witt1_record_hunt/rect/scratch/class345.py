from pathlib import Path
s=Path('varsolve.cpp').read_text().split('int main(')[0]
s=s.replace('void dump(const char *file, int q,int err){\n string path=string(file)+".json";ofstream out(path);', 'void dump(ostream&out,int q,int err){')
s+=Path('enum345.cpp').read_text().split('#undef main')[1].split('int main(')[0]
s+='''int main(){
 init("345.in");
 vector<vector<int>> groups={{25,34,33},{28,31,39},{36,42,37,45},{38,46}};
 vector<vector<S>> opts;
 for(auto &g:groups){S q;for(int i:g)q.push_back(masks[i]);opts.push_back(explore(q));}
 int counts[3]={},lo=10000,hi=0,maxt=0,maxentry=0;
 ofstream out("345.class.jsonl");
 map<int,array<int,3>> hist;
 for(int index=0;index<4032;index++){
  int u=index;
  for(int g=3;g>=0;--g){
   const auto& v=opts[g][u%opts[g].size()];u/=opts[g].size();
   for(int k=0;k<(int)v.size();k++)masks[groups[g][k]]=v[k];
  }
  int code=2;
  for(int trial=0;trial<200;trial++){
   for(int h=0;h<R;h++)for(int t=0;t<3;t++)for(int i=0;i<D[t];i++)A[var(h,t,i)]=(masks[h][t]>>i)&1;
   assert(!contract(2));int q=2,err=contract();
   while(q<8&&solve(q,false)){q*=2;assert(!contract(q));err=contract();if(!err)break;}
   if(!err){
    code=0;dump(out,q,err);maxt=max(maxt,trial);
    for(int j=1;j<=R*L;j++)maxentry=max(maxentry,abs(A[j]));break;
   }
   if(q==2){assert(!solve(q,true));code=1;dump(out,q,err);break;}
  }
  if(code==2)cerr<<"failed "<<index<<endl;
  counts[code]++;hist[rk][code]++;lo=min(rk,lo);hi=max(rk,hi);
  if(index%500==499)cerr<<index+1<<" checked"<<endl;
 }
 cout<<"exact "<<counts[0]<<" obstructed "<<counts[1]<<" undetermined "<<counts[2]<<" min_rk "<<lo<<" max_rk "<<hi<<" max_trial "<<maxt<<" max_abs "<<maxentry<<endl;
 for(auto [k,v]:hist)cout<<k<<" "<<v[0]<<" "<<v[1]<<" "<<v[2]<<endl;
}
'''
Path('class345.cpp').write_text(s)
