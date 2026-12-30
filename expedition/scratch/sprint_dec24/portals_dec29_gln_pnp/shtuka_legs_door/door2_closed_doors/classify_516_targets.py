#!/usr/bin/env python3
"""Deterministic lexical census locked to the two published MIT inputs.
When the Lean inventory is present, demand type and range cross-checks too.
"""
import re, json, collections, hashlib, pathlib
HERE = pathlib.Path(__file__).resolve().parent
RAW = HERE.parent.parent / 'raw'
CH = RAW / 'mit_gln_challenge.lean'
CFG = RAW / 'mit_gln_comparator.json'
LAYERS = ['Foundations','Combinatorics','World','Theta','Curves','Hecke','Shtuka','Results']
def check(ok, message):
    if not ok:
        raise ValueError(message)
def save(name, value):
    (HERE/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
def layer(n):
    """Reviewed editorial tags, never proof-dependency claims. First match wins."""
    for label, pat in (
        ('Results', r'^Results\.'),
        ('Shtuka', r'^(ShtukaTheory|Cover|Maass\.Legs)\.'),
        ('Combinatorics', r'^GaussianFoundations\.(Flag\.|PartialRankEmbedding\.|SameRanks\.|Crossings\.|TestsBoundedBy\.|instFirstChargedBitModelsExist|Super\.|Boxes\.)'),
        ('Theta', r'^GaussianFoundations\.(Integers\.|Constants\.|IsProfile\.|Agreement\.|SlidingFunctions\.)'),
        ('Curves', r'^(EtaleCohomologyTheory|UnitarySimilitudeShimura|ReciprocityAllWeights\.EtaleCohomologyOfVarieties|MainClauses\.(AnabelianReciprocity|ArithmeticGeometry\.Chow)|GaussianVarieties|GaussianFoundations\.(Curve|Graphs|Fibres|Rules|Motives|instRegularDivisors|Class\.Ample))\b'),
        ('Hecke',r'^(ArthurParameters|RamanujanSelberg|AutomorphicRepresentationsGL|SymplecticTransfer|SymmetricPowerDeduction|BaseChangeAndInduction|LocalCorrespondence|ArchimedeanLanglandsParameter|LocalHarmonicAnalysis|GeneralLinearForms|QuaternionForms|FiniteCoverTheory|GaussianFoundations\.Ideles|MainClauses\.ArithmeticGeometry\.Joint|SectionsAndComplements\.Close\.FunctorialLifts)\.'),
        ('World',r'^(GaussianFoundations|Maass)\.')):
        if re.search(pat,n):
            return label
    return 'Foundations'
def scan(lines):
    # This source has no multiline comments or previous sorry in strings.
    decl=re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:(?:noncomputable|private|protected|local|scoped|unsafe)\s+)*(theorem|lemma|instance|def|abbrev|structure|class|inductive|opaque|axiom)\s+(?:\(priority\s*:=\s*[^)]+\)\s+)?([^\s:({\[<]+)")
    ns=[]; module='Challenge'; start=0; meta=None; block=0
    for i,line in enumerate(lines,1):
        line=line.split('--',1)[0].rstrip()
        if line.startswith('new_file'):
            check(not ns,(i,ns))
            block=i
            if len(line.split())==2: module=line.split()[1]
        if line.startswith('namespace '): ns.extend(line.split()[1].split('.'))
        if line.startswith('end '):
            parts=line.split()[1].split('.')
            if ns[-len(parts):]==parts: del ns[-len(parts):]
        m=decl.match(line)
        if m:
            start=i
            kind,short=m.groups()
            name=short[7:] if short.startswith('_root_.') else '.'.join([*ns,short])
            meta=(name,kind,module,block)
        if not re.search(r'\bsorry\b',line): continue
        check(meta is not None and line.endswith('sorry'),i)
        name,kind,mod,b=meta
        raw='\n'.join(lines[start-1:i])
        sig=re.sub(r'\s*:=\s*(?:have := ‹[^›]+›;\s*)*sorry\s*$', '', raw)
        check(raw!=sig and kind in {'theorem','lemma','instance'},raw)
        yield dict(name=name,namespace=name.rpartition('.')[0],module=mod,new_file_line=b,kind=kind,
                   line_start=start,line_end=i,signature=sig,declaration=raw,layer=layer(name))
        meta=None
def main():
    for p,h in [(CH,'7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d'),(CFG,'ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e')]:
        check(hashlib.sha256(p.read_bytes()).hexdigest()==h,str(p))
    cfg=json.loads(CFG.read_bytes()); names=cfg['theorem_names']
    lines=CH.read_text(encoding='utf8').splitlines()
    check(len(set(names))==len(names)==3858,'comparator names')
    rows=list(scan(lines)); byname={r['name']:r for r in rows}
    check(len(rows)==len(byname)==516==len(re.findall(r'\bsorry\b','\n'.join(lines))),'sites')
    check(byname.keys()<=set(names),sorted(byname.keys()-set(names)))
    typesfile=HERE/'evidence/types.ndjson'
    types={}; graph={}
    if typesfile.exists():
        types={t['name']:t['signature'] for t in map(json.loads,typesfile.read_bytes().splitlines())}
        graph={t['name']:t for t in map(json.loads,(HERE/'evidence/lean_graph.ndjson').read_bytes().splitlines())}
        check(set(names)==set(types)<=set(graph),('missing',sorted(set(names)-set(types))[:10]))
    index=[]
    for i,n in enumerate(names,1):
        item=byname.get(n)
        role='explicit_sorry' if item else ('generated_proof' if re.search(r'\._proof_\d+$',n) else 'other_instance')
        e=dict(name=n,comparator_index=i,role=role)
        if types:
            t=graph[n]
            e.update(lean_kind=t['kind'],range=t['range'],elaborated_type=types[n])
        if item:
            item.update(comparator_index=i,solution_module=cfg['solution_module'])
            if types:
                check(t['range'][:2]==[item['line_start'],item['line_end']],(n,t['range'],item))
                item.update(elaborated_type=types[n],direct_local_type_dependencies=sorted(set(t['type']) & graph.keys()))
        index.append(e)
    counts=collections.Counter(e['role'] for e in index)
    check(counts=={'explicit_sorry':516,'generated_proof':3337,'other_instance':5},counts)
    save('targets_516_catalog.json',rows)
    save('comparator_3858.json',index)
    summary=['| Layer | theorem | lemma | instance | Total |','|---|---:|---:|---:|---:|']
    for label in LAYERS+['Total']:
        c=collections.Counter(r['kind'] for r in rows if label in ('Total',r['layer']))
        summary.append(f"| {label} | {c['theorem']} | {c['lemma']} | {c['instance']} | {sum(c.values())} |")
    md='\n'.join(summary)+'\n'
    (HERE/'layers.md').write_text(md,encoding='utf8')
    print(md,end='');print(dict(counts),'Lean types:',len(types))
    for e in index:
        if e['role']=='other_instance': print(e['name'],e.get('range'))
if __name__=='__main__': main()
