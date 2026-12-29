import pathlib, re, json
ROOT = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math')
# 1. Check relative markdown links in README.md and proof-guide.md
for md in ['README.md', 'proof-guide.md', 'lean_bundle/README.md', 'certificates/README.md']:
    p = ROOT / md
    text = p.read_text()
    links = re.findall(r'\]\(([^)]+)\)', text)
    broken = []
    for l in links:
        if l.startswith(('http://', 'https://', '#', 'mailto:')):
            continue
        target = l.split('#')[0].split('?')[0]
        if not (p.parent / target).exists():
            broken.append(l)
    print(md, 'links', len(links), 'broken', len(broken), broken[:15])
# 2. Check LICENSE paths
lic = (ROOT / 'LICENSE').read_text()
print('LICENSE paths:', [x for x in re.findall(r'`([^`]+)`', lic) if '/' in x], 'exists:', [(x, (ROOT / x).exists()) for x in re.findall(r'`([^`]+)`', lic) if '/' in x])
# 3. Check papers dirs vs README table rows
papers = sorted(d.name for d in (ROOT / 'papers').iterdir() if d.is_dir())
print('papers dirs', len(papers), 'first', papers[0], 'last', papers[-1])
readme = (ROOT / 'README.md').read_text()
table_lines = [l for l in readme.splitlines() if l.startswith('| **') and 'arXiv' in l or (l.startswith('| **') and 'hexagon:2612' in l)]
print('README release table rows', len(table_lines))
# 4. Check lakefile roots vs nested package
lake = (ROOT / 'lakefile.toml').read_text()
print('lakefile mentions offdiagonal?', 'offdiagonal' in lake.lower())
print('CITATION mentions 2612.10743?', '2612.10743' in (ROOT / 'CITATION.cff').read_text())
print('proof-guide mentions 2612.10743 or Paper XL?', '2612.10743' in (ROOT / 'proof-guide.md').read_text(), 'Paper XL' in (ROOT / 'proof-guide.md').read_text())
# 5. Nested package lean declarations count
nested = list((ROOT / 'lean_bundle/offdiagonal_quotient_matroid_filtrations').rglob('*.lean'))
print('nested lean files', len(nested), 'lines', sum(len(f.read_text().splitlines()) for f in nested))
# 6. Check zero-import modules count / lines
zero = [f for f in (ROOT / 'lean_bundle').rglob('*.lean') if 'offdiagonal_quotient_matroid_filtrations' not in str(f)]
print('zero-import lean files', len(zero), 'lines', sum(len(f.read_text().splitlines()) for f in zero))
