#!/usr/bin/env python3
"""Offline, CPU-only verification. Does not import the encoder or load CUDA."""
from pathlib import Path
import os,sys
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation52 import *
def main():
    manifest(Path('SHA256SUMS').read_text().splitlines(),release_files())
    checks()
    t=collect()
    muts=obj('MUTATIONS.json');mutation_check(muts)
    if Path('R4_PARITY.json').exists() or os.getenv('ASTRA52_BOOTSTRAP')!='1':
        receipt=obj('R4_PARITY.json')
        r4_check(receipt)
        t['GATES']=gate_table(t,muts['count'],len(receipt['scripts'][SCRIPTS[0]]))
        import paper52,figure52
        equivalent(Path(figure52.NAME).read_text(),figure52.render(t),'SVG')
        equivalent(Path('ASTRA52_GPU_REPORT.md').read_text(),paper52.report(t),'paper')
    else:
        check(not Path('GATES.csv').exists(),'bootstrap on released data')
        t['GATES']=[]
    validate_results(t)
    for name,rows in t.items():
        if rows:validate_csv(Path(name+'.csv').read_bytes(),rows,name)
    equivalent(set(k+'.csv' for k,v in t.items() if v),{p.name for p in Path('.').glob('*.csv')},'canonical tables')
    check(not any(k in sys.modules for k in ['torch','numpy','pynvml','transformers','tokenizers']),'verification dependencies')
    print(expected_output(SCRIPTS[0]),end='')
if __name__=='__main__':main()
