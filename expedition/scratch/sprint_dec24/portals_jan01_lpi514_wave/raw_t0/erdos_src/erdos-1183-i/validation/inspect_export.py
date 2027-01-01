#!/usr/bin/env python3
"""Inspect names, axioms and theorem records in a version 3.1 leanexport stream.

This is an inventory. Run external.py separately for type checking.
Optionally create a negative control in a NEW file, replacing one theorem's
type by False and leaving its proof term unchanged.
"""
import argparse, collections, hashlib, json
from pathlib import Path

AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}
TARGETS = ('Erdos1183.erdos_1183.parts.i', 'Erdos1183.explicit_order',
           'Erdos1183.one_rank_colouring')
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file',type=Path)
    ap.add_argument('--need',action='append',help='theorem name, repeat to specify several')
    ap.add_argument('--invalid-copy',type=Path,help='new output file for the negative test')
    ap.add_argument('--alter',default='Erdos1183.Explicit.zero')
    opts=ap.parse_args()
    need=set(opts.need or TARGETS)
    names={0:()}
    axioms=set()
    thms={}
    false_const=None
    false_expr=None
    digest=hashlib.sha256()
    total=collections.Counter()
    nested=collections.Counter()
    correction=None
    with opts.file.open('rb') as stream:
        for n,line in enumerate(stream,1):
            digest.update(line)
            if n==1:
                print('Metadata',json.loads(line)['meta'])
                continue
            if line.startswith(b'{"in":'):
                row=json.loads(line)
                tag=row.get('str') or row['num']
                name=names[tag['pre']]+(tag['str'] if 'str' in tag else str(tag['i']),)
                if row['in'] in names:
                    raise ValueError('reused name index')
                names[row['in']]=name
                if name==('False',):
                    false_const=row['in']
            elif false_expr is None and line.startswith(b'{"const":'):
                row=json.loads(line)
                if row['const']['name']==false_const and not row['const']['us']:
                    false_expr=row['ie']
            elif line.startswith((b'{"thm":',b'{"axiom":',b'{"def":',b'{"opaque":',
                                  b'{"inductive":',b'{"quot":')):
                row=json.loads(line)
                k=next(iter(row))
                total[k]+=1
                if k=='inductive':
                    for group in ('types','ctors','recs'):
                        nested[group]+=len(row[k][group])
                if k in ('thm','axiom'):
                    dec=row[k]
                    name='.'.join(names[dec['name']])
                    if k=='axiom':
                        if name in axioms or names[dec['name']] != tuple(name.split('.')):
                            raise ValueError('ambiguous axiom name')
                        axioms.add(name)
                    elif name in need:
                        if name in thms or names[dec['name']] != tuple(name.split('.')):
                            raise ValueError('ambiguous theorem name')
                        thms[name]=[n,dec['type'],dec['value']]
                    if k=='thm' and opts.invalid_copy and name==opts.alter:
                        if correction or false_expr is None or dec['type']==false_expr:
                            raise ValueError('cannot construct the negative control')
                        dec['type']=false_expr
                        correction=(n,json.dumps(row,separators=(',',':')).encode()+b'\n')
    print('File',opts.file.name,'lines',n,'SHA256',digest.hexdigest())
    print('Declaration records',dict(sorted(total.items())))
    print('Non-axiom declaration records',sum(total.values())-total['axiom'])
    print('Inside inductive groups',dict(sorted(nested.items())))
    print('Constants with inductive groups expanded',sum(total.values())-total['inductive']+sum(nested.values()))
    print('Axioms',sorted(axioms))
    if axioms!=AXIOMS:
        raise ValueError('unexpected axiom set')
    if set(thms)!=need:
        raise ValueError('missing theorem(s) '+str(need-set(thms)))
    for name,(idx,ty,pf) in sorted(thms.items()):
        print('Theorem',name,'at line',idx,'type',ty,'proof',pf)
    if opts.invalid_copy:
        if not correction:
            raise ValueError('target for negative test absent')
        with opts.file.open('rb') as src, opts.invalid_copy.open('xb') as dst:
            for i,line in enumerate(src,1):
                dst.write(correction[1] if i==correction[0] else line)
        print('Negative control created by changing the type of',opts.alter,'to False')
if __name__=='__main__':
    main()

