from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
d={}
for file in sorted(set(INDEX.values())):
    path=BASE/file
    d[file]={'sha256':sha(path),'cache_key':path.readlink().name,'bytes':path.stat().st_size}
    check(d[file]['sha256']==path.readlink().name,file)
    print(file,d[file],flush=True)
save('source-sha.json',d)
