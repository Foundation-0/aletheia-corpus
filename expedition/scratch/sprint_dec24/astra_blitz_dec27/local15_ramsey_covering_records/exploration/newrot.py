s=open('rot.cpp').read().replace('int fixed=n%p;', 'int fixed=atoi(argv[6]);rng.seed(rep+100000);').replace('for(int u=min(p,n-l);u>1;u--)if(p%u==0&&rng()%2==0){s=u;break;}','')
s=s.replace('int main(int argc,char**argv){','''uint64_t cuts[129][80];
int main(int argc,char**argv){
 for(int i=1;i<=128;i++){
  cuts[i][0]=1ULL<<32;
  for(int j=1;j<80;j++)cuts[i][j]=(cuts[i][j-1]*i)/128;
 }
''')
s=s[:s.index('  double T0')]+'''  int trial=val;
  vector<int> init(orb.size());
  for(int phase=0;phase<6;phase++){
   if(phase){
    if(trial>30)break;
    for(int i=0;i<(int)orb.size();i++)val+=setv(orb[i],init[i]);
   }
   int steps=phase==0?H:H/4;
   int start=phase==0?71:25+rng()%16;
   for(int it=0;it<steps;it++){
    int rate=start-(start-6)*it/steps;
    auto &o=orb[rng()%orb.size()];int old=o.val,c=(old+1+rng()%(q-1))%q;
    int d=setv(o,c);
    if(d<=0||(d<80&&rng()<cuts[rate][d]))val+=d;
    else setv(o,old);
    if(val<trial){
     trial=val;
     if(trial<=30)for(int i=0;i<(int)orb.size();i++)init[i]=orb[i].val;
    }
    if(val<best){best=val;if(val<=200)print(rep,it,val,perm,rot);}
   }
  }
 }
}
'''
open('irot.cpp','w').write(s)
