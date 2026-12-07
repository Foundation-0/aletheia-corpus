import sys, multiprocessing as mp, concurrent.futures, re
from pathlib import Path

ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/formal_papers_work/formal-papers')
sys.path.insert(0, str(ROOT / 'scripts'))
import check_source_options as cso
import lean_source

SORRY_RE = re.compile(r'\b(?:sorry|admit)\b')
BYPASS_RE = re.compile(r'(?:implemented_by|extern|skipKernelTC|ofReduceBool|trustCompiler|native_decide)\b')

def check_one(p_str):
    p = Path(p_str)
    txt = p.read_text(encoding='utf-8')
    probs = cso.forbidden_tokens(txt, check_headers=True, in_papers=False)
    blank = lean_source.strip_comments_and_strings(txt)
    sorry_hit = bool(SORRY_RE.search(blank))
    bypass_hit = bool(BYPASS_RE.search(blank))
    rel = str(p.relative_to(ROOT))
    if probs or sorry_hit or bypass_hit:
        return (rel, {k: sorted(v) for k, v in probs.items()}, sorry_hit, bypass_hit)
    return None

if __name__ == '__main__':
    files = [str(p) for p in sorted((ROOT / 'PaperLib').rglob('*.lean')) if not cso._is_meta_infra(p)]
    print(f"Scanning {len(files)} files with fork...", flush=True)
    hits = []
    ctx = mp.get_context('fork')
    with concurrent.futures.ProcessPoolExecutor(max_workers=8, mp_context=ctx) as ex:
        for res in ex.map(check_one, files, chunksize=500):
            if res is not None:
                hits.append(res)
    print(f"DONE. Total hits: {len(hits)}")
    for rel, probs, sh, bh in hits[:50]:
        print(f"  {rel}: probs={probs} sorry={sh} bypass={bh}")
