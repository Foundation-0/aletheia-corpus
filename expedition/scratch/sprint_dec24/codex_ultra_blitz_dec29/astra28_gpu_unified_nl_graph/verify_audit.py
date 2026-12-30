"""Portable Python 3.11+ audit. No torch, numpy, GPU, network or parquet access."""
import hashlib
import json
import os
from pathlib import Path
import sys
from xml.etree import ElementTree

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))

import evidence as ev
import memory
import mutations
import plot
import reduction as red

FLAGS={'isolated':['-I','-B'],'optimized':['-I','-O','-B'],'warnings':['-I','-B','-W','error']}


def table_contract():
    t=memory.Table()
    t.write('Ann',0,'Beth')
    t.write('Ann',1,'Jess')
    t.write('Beth',2,'Mark')
    t.write('Mark',1,'John')
    ev.check(t.read('Ann',[0,2,1])=='John' and not t.read('Ann',[0,1]),'chain/miss')
    t.write('Ann',0,'Liz')
    ev.check(t.read('Ann',[0])=='Liz' and t.read('Ann',[1])=='Jess' and len(t.entries)==4,'overwrite')
    for i in range(29):
        t.write('Name'+chr(65+i//26)+chr(65+i%26),1,'Alex')
    ev.check(len(t.entries)==32 and not t.read('Ann',[0]) and t.read('Ann',[1])=='Jess','FIFO')
    names=ev.prose.TRAIN+ev.prose.TEST
    ev.check(len({4*memory.pack(x)+r for x in names for r in range(3)})==288,'key range')


def build():
    table_contract()
    t=red.collect()
    m=mutations.run()
    ev.check(m['attempted']>=250 and m['killed']==m['attempted'] and not m['survivors'],'mutation coverage')
    files={k+'.csv':red.csvdata(v) for k,v in t.items()}
    files['MUTATIONS.json']=red.serialize(m)
    files['SERVING_NL.svg']=plot.svg(t['DECODE_POOLED'])
    ElementTree.fromstring(files['SERVING_NL.svg'])
    gates=red.verdict(t,None)['gates']
    del gates['G6']
    proof=dict(seal=ev.SEAL,correction=ev.CORRECTION,
               derived=ev.sha(red.serialize({k:ev.sha(v) for k,v in files.items()})),
               gates=gates,workers=len(t['WORKERS']),mutations=m['attempted'],survivors=0,
               causal=len(t['CAUSAL']),prompts=sum(r['total'] for r in t['NL_RETRIEVAL'] if r['arm']==ev.DEPLOY))
    stdout=(json.dumps(proof,separators=(',',':'),sort_keys=True)+'\n').encode()
    return t,m,files,stdout


def inventory():
    # The external agent's live transcript is not an input or product of this study.
    exclude={'SHA256SUMS','astra28_gpu_unified_nl_graph.log'}
    return sorted(str(f) for f in Path('.').rglob('*') if f.is_file()
                  and str(f) not in exclude and '__pycache__' not in f.parts)


def manifest():
    return ''.join(f'{ev.pin(f)}  {f}\n' for f in inventory()).encode()


def parity(stdout):
    return dict(sha256=ev.sha(stdout),byte_identical=True,
                runs=[dict(flags=v,path=f'r4/{k}.stdout',sha256=ev.sha(stdout),bytes=len(stdout))
                      for k,v in FLAGS.items()])


def final_files(t,m,stdout):
    import report
    for k in FLAGS:
        ev.check(Path('r4',k+'.stdout').read_bytes()==stdout,'R4 '+k)
    ev.check(ev.read('R4.json')==parity(stdout),'R4 receipt')
    verdict=red.verdict(t,True)
    verdict['correction']=ev.CORRECTION
    verdict['audit']=dict(kills=m['killed'],survivors=0,stdout_sha256=ev.sha(stdout))
    return {'VERDICTS.json':red.serialize(verdict),
            'ASTRA28_GPU_REPORT.md':report.render(t,verdict).encode()}


def compare(files):
    for name,data in files.items():
        ev.check(Path(name).read_bytes()==data,'derived file '+name)


def main():
    ev.check(sys.argv[1:] in ([],['--inner']),'arguments')
    t,m,files,stdout=build()
    compare(files)
    if not sys.argv[1:]:
        compare(final_files(t,m,stdout))
        ev.check(Path('SHA256SUMS').read_bytes()==manifest(),'file inventory or SHA256')
    sys.stdout.buffer.write(stdout)


if __name__=='__main__':
    main()
