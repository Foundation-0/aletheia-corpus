"""Inspect only the locally indexed import headers reachable from selected roots."""
from pathlib import Path
import re
import hashlib
from collections import Counter

here = Path(__file__).resolve().parent
d7=here.parents[1]/'door7_cross_repo_convergence'
abc=Path.home()/'Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src'
gln={}
for row in (d7/'indexes/gln_union.tsv').read_text().splitlines()[1:]:
    k,h,f=row.split('\t')
    if k.endswith('.lean'):
        gln[k[:-5].replace('/','.')]=(d7/f,h)

def load(name,mode):
    if mode=='gln':
        if name not in gln:
            return None
        path,h=gln[name]
        data=path.read_bytes()
        if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()!=h:
            raise ValueError(name)
        return data[:16384].decode(errors='ignore')
    for p in [here,here/'.build',abc]:
        f=p/(name.replace('.','/')+'.lean')
        if f.is_file():
            with f.open('rb') as fp:
                return fp.read(16384).decode(errors='ignore')
    return None

def walk(root,mode):
    todo=[root]
    seen=set()
    absent=set()
    while todo:
        name=todo.pop()
        if name in seen or name in absent or name.split('.')[0] in (
                'Lean','Init','Std','Mathlib','Batteries','Qq','Aesop','Lake'):
            continue
        s=load(name,mode)
        if s is None:
            absent.add(name)
            continue
        seen.add(name)
        # Strip comments before scanning the initial imports.
        s=re.sub(r'(?s)/-.*?-/|--[^\n]*','',s)
        for line in s.splitlines():
            match=re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',line)
            if match:
                todo.append(match[1])
    price=[s for s in seen if 'SupportingFunctionalsPrice' in s]
    if price:
        raise ValueError((root,price))
    print(root,'local headers',len(seen),'unresolved',len(absent),'price modules',len(price))
    print(' ',dict(sorted(Counter(n.split('.')[0] for n in seen).items())))
    if absent:
        print(' unresolved sample',sorted(absent)[:6])
    if mode=='local':
        print(' relevant modules',sorted(n for n in seen if n in {
            'New.WittVanishing.Main','New.WittVanishing.Range','AbcImproved.Range',
            'New.Lift.FullNorm.Main','New.Lift.FullNorm.Rules','AbcImproved.Vanishing',
            'SharpProjective','New.Lift.DigitPoint.Basic','CatZeroCone','BookSupport','BookPath','BookMetric'}))
        if absent:
            raise ValueError(sorted(absent)[:10])
    return seen

for name in ['AbcConjecture.NumberFields.Effective.Main','AbcConjecture.NumberFields.Effective.TowerBound',
             'GaussianModel.AbcAndZeta.WittVanishing.VanishingRange','GaussianModel.AbcAndZeta.Lift.FullNorm.Rules']:
    walk(name,'gln')
for name in ['Book','UniversalCurvatureRigidity','Sub74ProjectiveAbc','SharpAudit','Digit']:
    closure=walk(name,'local')
    if ('New.WittVanishing.Range' in closure) and ('AbcImproved.Range' in closure):
        raise ValueError('Witt import collision')

# Inspect the statements reproduced by Door 7. Each block must match exactly.
defs=load('AbcConjecture.NumberFields.Foundations.Statement','gln')
tower=load('AbcConjecture.NumberFields.Statement.Explicit','gln')
bridge=(here/'.build'/'EffectiveBridge.lean').read_text()
for block in [defs[defs.index('def natRadical'):defs.index('variable {F')].strip(),
              tower[tower.index('def tower'):tower.index('def UniformTower')].strip()]:
    if block not in bridge:
        raise ValueError('statement drift')
if (here/'.build'/'Standalone.lean').read_bytes() != (here.parents[1]/'door2_closed_doors/Standalone.lean').read_bytes():
    raise ValueError('Door 2 source drift')
print('Exact source match for the rational NatAt, AbcQEff, tower, AbcQTower and Door 2 Standalone')
