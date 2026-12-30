#!/usr/bin/env python3
"""Offline CPU-only ASTRA-48 release check. No authorization to run workers."""
import sys,os
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from validation48 import *
def main():
    manifest(Path('SHA256SUMS').read_text().splitlines(),release_files())
    checks()
    t=collect()
    validate_results(t)
    for k,v in t.items():validate_csv(Path(k+'.csv').read_bytes(),v,k)
    equivalent(set(k+'.csv' for k in t),{p.name for p in Path('.').glob('*.csv')},'canonical tables')
    if Path('R4.json').exists() or os.getenv('ASTRA48_FIRST_RECORD')!='1':r4_check(obj('R4.json'))
    muts=obj('MUTATIONS.json')
    check(len(muts['killed'])==len(set(muts['killed']))==muts['count']>=250 and not muts['survivors'],'negative controls')
    import figure48,paper48
    equivalent(Path(figure48.NAME).read_text(),figure48.render(t),'SVG')
    equivalent(Path('ASTRA48_GPU_REPORT.md').read_text(),paper48.report(t),'report')
    print('ASTRA-48 verified | 4 frozen models | 12 fits | 3240 paired branches | 240 cuts | %d killed mutations | scientific targets in GATES.csv'%muts['count'])
if __name__=='__main__':main()
