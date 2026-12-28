import os
ms=sorted(f[:-5] for f in os.listdir('Eim1Cert') if f.endswith('.lean') and f!='All.lean')
open('Eim1Cert.lean','w').write(''.join(f'import Eim1Cert.{m}\n' for m in ms))
print(len(ms),ms)
