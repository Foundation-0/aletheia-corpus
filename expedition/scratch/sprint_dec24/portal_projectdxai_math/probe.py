import json, pathlib, collections, re
ROOT = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math')
man = json.loads((ROOT / 'FILE_MANIFEST.json').read_text())
lean = [r for r in man['files'] if r['ext'] == '.lean']
print('=== LEAN FILES WITH IMPORTS ===')
for r in lean:
    if r['imports']:
        print(r['path'], 'imports=', r['imports'], 'decls=', r['declarations'], 'thms=', r['theorems'])
print('=== SORRY/AXIOM HITS ===')
c = collections.Counter()
for r in lean:
    for ln, tok, s in r['sorry_hits']:
        c[tok] += 1
        if c[tok] <= 3:
            print(tok, r['path'], ln, s[:140])
print('counts', c)
print('=== LEAN FILES NOT IN lakefile roots ===')
lake = (ROOT / 'repo_math/lakefile.toml').read_text()
roots = set(re.findall(r'"([^"]+)"', lake.split('roots = [')[1].split(']')[0]))
print('lakefile roots', len(roots))
files = set(r['path'].replace('lean_bundle/', '').replace('.lean', '') for r in lean)
print('lean files', len(files))
print('not in roots', sorted(files - roots)[:60])
print('roots not files', sorted(roots - files)[:60])
print('=== TEX SAMPLE ===')
tex = (ROOT / 'repo_math/papers/01_resultants_subset_sum_and_ec_syzygies/main.tex').read_text()
print(tex[:3000])
