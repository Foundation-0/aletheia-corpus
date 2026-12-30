"""Read-only stdlib audit. Full mode includes the final report, parity receipts and manifest."""
import os
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))

import evidence as ev
from evidence import check
import memory
import mutate_astra34_gpu as mutations
import reduction as red
from tables import derived

FLAGS={'isolated':['-I','-B'],'optimized':['-I','-O','-B'],'warnings':['-I','-B','-W','error']}
TOOLS=('verify_astra34_gpu','mutate_astra34_gpu')
REPORT='ASTRA34_GPU_REPORT.md'


def inventory():
    excluded={'SHA256SUMS','astra34_gpu_multiscale_eq_nl5.log','BRIEF_ASTRA34_GPU.md'}
    paths=[]
    for f in sorted(Path('.').rglob('*')):
        if str(f) in excluded or '__pycache__' in f.parts:
            continue
        check(not f.is_symlink(),'symbolic link')
        if f.is_file():
            if f.suffix in {'.md','.csv','.py','.sh'}:
                check(ev.HOME not in f.read_bytes(),'absolute host path '+str(f))
            paths.append(str(f))
    check({p for p in paths if p.startswith('weights/')}==
          {f'weights/{a}{s}.npz' for s in ev.SEEDS for a in ["router"]},'weight inventory')
    return sorted(paths)


def manifest():
    return ''.join(f'{ev.pin(f)}  {f}\n' for f in inventory()).encode()


def compare(files):
    for k,b in files.items():
        mutations.equal(Path(k).read_bytes(),b,'derived file '+k)


def table_contract():
    events=[[0,'Ann',[0],'Beth'],[1,'Beth',[1],'Jean'],[2,'Jean',[2],'Liz'],
            [3,'Ann',[0,1,2],''],[4,'Ann',[0],'Leah'],[5,'Ann',[0],'']]
    for first in [True,False]:
        expected={3:'Liz',5:'Beth' if first else 'Leah'}
        table,answers=memory.replay(events,first)
        check(answers==expected,'chain and overwrite')
        for i in range(30):
            table.write('Name'+chr(65+i//26)+chr(65+i%26),2,'Anne')
        check(len(table.entries)==32 and not table.read('Ann',[0]) and table.read('Beth',[1])=='Jean','FIFO')
    operands=ev.prose.TRAIN+ev.prose.TEST
    check(len({memory.pack(s)*4+r for s in operands for r in range(3)})==288,'packed keys')


def evidence():
    table_contract()
    data=derived()
    compare(data)
    summary=red.decide(red.csv_decisions())
    check(red.serialize(summary)==data['DECISIONS.json'],'CSV verdicts')
    m=mutations.run()
    compare({'MUTATIONS.json':red.serialize(m)})
    stdout=red.serialize(dict(seal=ev.SEAL,derived=ev.sha(red.serialize({k:ev.sha(v) for k,v in data.items()})),
                              gates=summary['gates'],correct=summary['total_correct'],
                              cuts=summary['causal_exact'],killed=m['killed'],survivors=len(m['survivors'])))
    return {'verify_astra34_gpu':stdout,'mutate_astra34_gpu':mutations.receipt(m)}


def parity(actual):
    r={}
    for tool,expected in actual.items():
        paths=[]
        for mode,flags in FLAGS.items():
            path=f'r4/{tool}.{mode}.stdout'
            check(Path(path).read_bytes()==expected,'R4 '+path)
            paths.append(dict(path=path,flags=flags,bytes=len(expected),sha256=ev.sha(expected)))
        r[tool]=dict(byte_identical=True,runs=paths)
    return r


def verdict(actual):
    receipts=parity(actual)
    check(ev.read('R4.json')==receipts,'R4 receipt')
    result=red.decide(red.csv_decisions())
    check(result==ev.read('DECISIONS.json'),'scientific decisions')
    m=ev.read('MUTATIONS.json')
    check(mutations.receipt(m)==actual['mutate_astra34_gpu'],'campaign receipt')
    cleanup=list(Path('raw').glob('*.post_mib'))
    # Full verification additionally requires a byte-exact full file inventory before returning success.
    result['gates']['G6']=(m['attempted']==m['killed']>=2000 and not m['survivors'] and
        set(receipts)==set(TOOLS) and all(r['byte_identical'] and len(r['runs'])==3 for r in receipts.values())
        and len(cleanup)>=15 and all(0<=int(f.read_text().split()[-1])<50 for f in cleanup))
    check(result['gates']['G6'],'audit conditions')
    result.update(passed=sum(result['gates'].values()),seal=ev.SEAL,mutations=m['killed'],
                  survivors=len(m['survivors']),R4={k:ev.sha(v) for k,v in actual.items()})
    return result


if __name__=='__main__':
    check(sys.argv[1:] in ([],['--evidence']),'arguments')
    actual=evidence()
    if not sys.argv[1:]:
        import report
        v=verdict(actual)
        compare({'VERDICTS.json':red.serialize(v),REPORT:report.render(v).encode()})
        compare({'SHA256SUMS':manifest()})
    sys.stdout.buffer.write(actual['verify_astra34_gpu'])
