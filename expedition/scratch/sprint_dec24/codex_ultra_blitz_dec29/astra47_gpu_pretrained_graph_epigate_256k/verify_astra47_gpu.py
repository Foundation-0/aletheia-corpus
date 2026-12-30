#!/usr/bin/env python3
import sys,os
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation47 import *
def main():
    manifest(Path('SHA256SUMS').read_text().splitlines(),release_files())
    checks()
    t=collect(stages,strict=True)
    validate_results(t)
    for k,v in t.items():validate_csv(Path(k+'.csv').read_bytes(),v,k)
    if Path('R4.json').exists():r4_check(obj('R4.json'))
    muts=obj('MUTATIONS.json')
    check(len(muts['killed'])==len(set(muts['killed']))>=150 and not muts['survivors'],'negative controls')
    from figure47 import render
    equivalent(Path('PRETRAINED_GRAPH_EPIGATE_256K.svg').read_text(),render(),'SVG')
    if Path('ASTRA47_GPU_REPORT.md').exists():
        from paper47 import report
        equivalent(Path('ASTRA47_GPU_REPORT.md').read_text(),report(),'report tables')
    early=Path('build/interrupted.live_check.run.json')
    if early.exists():
        failure=obj(early)
        check(failure['guard']=='1' and failure['offline']=='1' and failure['cleanup_bytes']==724004352 and failure.get('state')!='ok','incomplete attempt')
        check(obj('raw/hybrid_grid.run.json')['end']<failure['start']<failure['end']<obj('raw/live_check.run.json')['start'],'failed worker order')
        check(int(Path('build/interrupted.observed_mib').read_text())<=5,'fresh idle reading')
    print('ASTRA-47 verified | sealed splits and lock | 2 models | 9216 shared | 1440 streams | 240 cuts | 0 discrete differences')
if __name__=='__main__':main()
