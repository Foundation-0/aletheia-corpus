"""Correction restricted to misindexed whole-word replacements in the sealed split."""
import copy
import hashlib
import re

import prose

AFFECTED={(24043,4096,'overwrite'):139,(24089,4096,'one'):209,(24089,8192,'two'):53}


def corrected(seed,t,d,suite,pool):
    rows=list(prose.generate(seed,t,d,suite,pool))
    i=AFFECTED.get((seed,t,suite))
    if i is not None:
        raw,a=rows[i-1]
        old,b=rows[i]
        start=a['offset']
        prose.check(raw[start:start+5]==b'Briar' and a['target']=='Bria','repair scope')
        end=raw.index(b'.',start)
        m=re.search(rb'\bBria\b',raw[start:end])
        prose.check(m is not None,'destination')
        j=start+m.start()
        x=raw[:j]+b['target'].encode()+raw[j+4:]
        prose.check(x!=old and len(x)==t and b['gold']!=a['gold'],'edit')
        for k in [i-1,i]:
            rows[k][1]['offset']=j
        b['pin']=hashlib.sha256(x).hexdigest()
        rows[i]=(x,b)
    return rows


def merge(n,patch):
    seed=n['seed']
    required={f'{t}/{s}/{i}' for (k,t,s),i in AFFECTED.items() if k==seed}
    prose.check(set(patch)==required,'complete corrections')
    for cell in n['cells']:
        t,s=cell['t'],cell['suite']
        i=AFFECTED.get((seed,t,s))
        if i is not None:
            replacement=patch[f'{t}/{s}/{i}']
            existing=cell['rows'][i]
            prose.check(existing['gold']==replacement['gold'] and existing['target']==replacement['target']
                        and existing['rng']==replacement['rng'],'unchanged task')
            cell['rows'][i-1]['offset']=replacement['offset']
            cell['rows'][i]=replacement
