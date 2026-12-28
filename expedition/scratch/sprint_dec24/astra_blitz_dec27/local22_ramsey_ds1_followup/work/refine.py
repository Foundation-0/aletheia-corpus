s=open('f37.cpp').read()
z=s.index('  for(int rep=0;')
s=s[:z]+'''  vector<Var> all;
  for (auto v:vars) for (int j=0;j<v.size;j++){
   Var u;u.size=1;u.a[0]=v.a[j];u.b[0]=v.b[j];all.push_back(u);
  }
  for(int rep=0;rep<reps;rep++){
   for(auto &v:vars)score+=edit<false>(v,rng()%3);
   int bests=1000;vector<int> save;
   auto snapshot=[&](){
    save.clear();
    for(auto &u:all)save.push_back(col[u.a[0]][u.b[0]]);
   };
   auto rewindBest=[&](){
    for(int j=0;j<int(all.size());j++)score+=edit(all[j],save[j]);
   };
   for(int phase=0; phase<=12;phase++){
    if(phase){
      if(bests>12)break;
      rewindBest();
    }
    bool single=phase&&phase%3;
    auto &vv=single?all:vars;
    int steps=phase?H/3:H;
    for(int it=0;it<steps;it++){
     auto &v=vv[rng()%vv.size()];int old=col[v.a[0]][v.b[0]],c=(old+1+(rng()&1))%3;
     if(!single&&phase){
      for(int j=1;j<v.size;j++)if(col[v.a[j]][v.b[j]]!=(old+j)%3)goto skip;
     }
     {
      int d=edit(v,c);
      int stage=phase?int(75+it*130/steps):it*256/steps;
      if(d<=0||(d<40&&rng()<cuts[stage][single?d*3:d])){
       score+=d;
       if(score<bests){
        bests=score;
        if(bests<=12)snapshot();
        if(score<loc){
         loc=score;cerr<<pat<<" "<<rep<<" "<<phase<<" "<<it<<" "<<score<<endl;
         if(!score){for(int i=0;i<N;i++){for(int j=0;j<N;j++)cout<<(i==j?'-':char(48+col[i][j]));cout<<endl;}return 0;}
        }
       }
      }else edit<true>(v,old);
     }
     skip:;
    }
   }
  }
 }
 return 1;
}
'''
open('repair.cpp','w').write(s)
