s=open('end.cpp').read()
p=s.index(' int p=rr(s);',s.index('bool frame'))
q=s.index('  if(frame(i',p)
s=s[:p]+''' int off=rr(s);
 int count=0;
 Shell bank[8];
 int best=-1;
 for(int j=0;j<s;++j){
  const auto &e=v[off]; if(++off==s)off=0;
  if(e.g&used || e.mask&mask)continue;
  int score=e.a+e.b+rr(5);
  if(score>best)bank[0]=e,best=score;
  if(++count==40)break;
 }
 if(!count)return false;
 off=rr(s);
 for(int j=-1;j<s;++j){
  const auto &e=j<0?bank[0]:v[off]; if(++off==s)off=0;
  if(e.g&used || e.mask&mask)continue;
''' +s[q:]
s=s.replace('calls=3000','calls=360').replace('const int CAP=16384','const int CAP=4096').replace('[10]', '[14]').replace('branch=10000','branch=20000')
open('fr.cpp','w').write(s)
