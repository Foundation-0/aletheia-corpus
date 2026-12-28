from pathlib import Path
s=Path('css.hpp').read_text().replace('640','1024').replace('320','512').replace('v[5]','v[8]').replace('|v[4];','|v[4]|v[5]|v[6]|v[7];').replace('j<5','j<8').replace('i<10','i<16').replace('a[10]','a[16]').replace('a[9]);','a[9])' + ''.join(f'+__builtin_popcountll(a[{j}])' for j in range(10,16))+';')
Path('wide.hpp').write_text(s)
s=Path('girth.cpp').read_text().replace('css.hpp','wide.hpp').replace('640','1024').replace('320','512')
Path('wide.cpp').write_text(s)
