"""Archive selected public starting points with their attribution in the pinned HTML."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, subprocess, time, sys
base=Path("prior_art/seeds")
for arg in sys.argv[1:]:
    d,lo,hi=map(int,arg.split('-'))
    for s in Path("prior_art/cohn.txt").read_text().splitlines():
        dims,n,t,*poly=s.split(',')
        if int(dims)!=d or not lo<=int(n)<=hi or poly: continue
        path=base/f"{d}-{n}.csv"
        if path.exists(): continue
        url=f"https://spherical-codes.org/coordinates/{d}/{n}"
        data=subprocess.run(["curl","-fsSL","--max-time","25","--retry","2",url],stdout=subprocess.PIPE).stdout
        if len(data.splitlines())!=int(n):print("skipped",url);continue
        path.write_bytes(data)
        with open(base/'sources.tsv','a') as f:
            print(datetime.now(timezone.utc).isoformat(),hashlib.sha256(data).hexdigest(),path.name,url,sep='\t',file=f)
        time.sleep(.21)
