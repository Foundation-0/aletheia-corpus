"""Build tables only from raw records. The verifier uses the same functions read-only."""
import os
from pathlib import Path
import sys
from xml.etree import ElementTree

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
os.chdir(ROOT)
import plot
import reduction as red
import evidence as ev


def derived():
    t=red.collect()
    data={k+'.csv':red.csvdata(r) for k,r in t.items()}
    data['SERVING_NL2.svg']=plot.svg(t['DECODE_POOLED'])
    ElementTree.fromstring(data['SERVING_NL2.svg'])
    data['DECISIONS.json']=red.serialize(red.decide(t))
    return data


if __name__=='__main__':
    for name,body in derived().items():
        Path(name).write_bytes(body)
        print(name,ev.sha(body))
