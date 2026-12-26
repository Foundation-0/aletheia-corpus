"""Local exact follow-up. Does not write to the API shortlist."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from oracle_filter_p2 import F,sites,PASS
witnesses=[
 [1,5,111,0,4,145,169,1,0,213,3,-145,169,1,-111,0,4,91,134,-91,134,0,98],
 [2,5,63,0,6,64,117,1,0,124,2,-64,117,1,-63,0,6,36,75,-36,75,0,66]]
results=[]
for data in witnesses:
    status,details=sites(list(map(F,data)))
    if status!=PASS:raise ArithmeticError('inclusion failed')
    results.append(dict(data=data,verdict=status,details=details))
Path(__file__).with_name('LOCAL_PENTAGONS.json').write_text(json.dumps(results,indent=1)+'\n')
