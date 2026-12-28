from pathlib import Path
q=Path('css.hpp')
s=q.read_text().replace('512','640').replace('256','320').replace('v[4]','v[5]').replace('v[3];','v[3]|v[4];').replace('a[8]','a[10]').replace('a[7]);','a[7])+__builtin_popcountll(a[8])+__builtin_popcountll(a[9]);').replace('j<4','j<5').replace('i<8','i<10')
q.write_text(s)
q=Path('girth.cpp')
s=q.read_text().replace('p>63','p>82').replace('512','640').replace('256','320').replace('U seen','__uint128_t seen').replace('U bit=U(1)','__uint128_t bit=__uint128_t(1)').replace('U dd','__uint128_t dd').replace('1ULL<<','__uint128_t(1)<<').replace('if(freeVars<=5)','if(freeVars<=5)').replace('for(int h=2;h<p;h++)','if(!unit)for(int h=2;h<p;h++)').replace('for (int r=0;r<6;r+=3)','if(cols==8)for (int r=0;r<6;r+=3)').replace('x.through(10,p) || x.through(12,p) ||','(d>12 && x.through(11,p)) || (d>14 && x.through(13,p)) ||').replace('passed++;','passed++; if(passed%500==0)cerr<<"testing "<<draw<<" "<<passed<<" "<<xnodes<<endl;').replace('int tested=','long long xnodes=0;int tested=').replace('if((d>8','if((d>8').replace('x.through(d-1,p))continue;','x.through(d-1,p)){xnodes+=x.nodes;continue;}')
q.write_text(s)
