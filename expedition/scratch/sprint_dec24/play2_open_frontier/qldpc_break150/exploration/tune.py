from pathlib import Path
s=Path('deliverable/src/exclude.cpp').read_text()
s=s.replace('best=9','best=999').replace('int cost=__builtin_popcount(o);','''int cost=__builtin_popcount(o)*8+__builtin_popcount(r & (o*65793u));''').replace('if(slack>=2)break;', 'if(slack>=2 && (h>=3||cost%8==0))break;')
Path('tune.cpp').write_text(s)
Path('tune2.cpp').write_text(s.replace('(q+2*p)%n','q').replace('(root+8)%10*p','root*p'))
