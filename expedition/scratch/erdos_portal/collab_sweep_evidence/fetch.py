import json, pathlib, subprocess, base64, concurrent.futures as cf, urllib.parse
ROOT=pathlib.Path(__file__).parent
def fetch(repo, path, ref=None):
    here=ROOT/repo
    if ref is None: ref=json.loads((here/'census.json').read_text())['head']
    dest=here/'sources'/ref/path
    if dest.exists(): return dest
    p=subprocess.run(['gh','api',f'repos/{repo}/contents/{urllib.parse.quote(path,safe="/")}?ref={ref}'],capture_output=True,text=True)
    if p.returncode: print('FAIL',repo,path,p.stderr,flush=True); return
    d=json.loads(p.stdout); b=base64.b64decode(d['content']); assert len(b)==d['size']
    dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(b); print(repo,path,len(b),flush=True)
    return dest
if __name__=='__main__':
    tasks=[]
    m='1337isnot1337/solved-conjectures'
    for old,ref in [('66011b0f6f3f049f730395861fbfef963a824fca','394c5374087e9a33b3a3d2524955c0327978faab'),('7f34ab3005dd1502c2e6bf6feb5ce3d77ba9789c','d3ce54c4e1a2f31da73fc7bdc20e3f1030133dbe')]:
        p=subprocess.run(['gh','api',f'repos/{m}/compare/{old}...{ref}?per_page=100','--paginate','--slurp'],capture_output=True,text=True,check=True)
        pages=json.loads(p.stdout); (ROOT/m/f'compare_{ref}.json').write_text(json.dumps(pages,indent=2))
        paths=[x['filename'] for x in pages[0].get('files',[]) if x['status']!='removed']
        print('compare',ref,pages[0]['ahead_by'],len(paths),flush=True)
        for path in paths:
            if path.startswith(('results/','research/')) and path.endswith('.md'): tasks.append((m,path,ref))
    wanted={
      '0thernes-research-archive':['CLAIMS.md','LIMITATIONS.md','RESULTS.md','registry/SOLVED_AND_ATLAS_BRIDGE.md','registry/PUBLIC_CANDIDATE_TRIAGE.md'],
      'erdos142-universal-cut-split-sa3':['README.md','interval/Affine.tex','interval/IntervalBridge.tex','CLAIMS.md','paper/main.tex'],
      'erdos142-z4-4-exact128-hadamard':['README.md','paper/main.tex','CLAIMS.md','STATEMENT_FIDELITY.md'],
      'erdos142-cyclic-rigidity-degree5':['README.md','paper/main.tex','CLAIMS.md'],
      'erdos-142-behrend-4c-record-v3':['README.md','paper/main.tex','erratum/cutoff.tex','proxy/proxy.tex'],
      'erdos-142-ten-frontiers':['README.md','capacity32/paper.tex','capacity27_record/paper.tex','capacity27_record/STATEMENT_FIDELITY.md'],
      'erdos-142-frontier-dossier':['paper/CORRECTIONS-2026-12-17.md','docs/FOUR_C_20261217.md','LIMITATIONS.md','ERRATA.md'],
      'erdos142-erdos160-upper-direct4ap':['README.md','paper/main.tex'],
      'erdos142-mrst-all-prime':['README.md','paper/main.tex'],
      'fixed':[]
    }
    for name,paths in wanted.items():
        for p in paths: tasks.append(('0thernes/'+name,p,None))
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        for f in cf.as_completed([ex.submit(fetch,*args) for args in tasks]):
            try: f.result()
            except Exception as e: print('FAIL',repr(e),flush=True)
