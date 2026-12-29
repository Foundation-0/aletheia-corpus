import json
ROOT = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/'
man = json.load(open(ROOT + 'FILE_MANIFEST.json'))
decls = json.load(open(ROOT + 'LEAN_DECLARATIONS.json'))
zero = [r for r in man['files'] if r['ext'] == '.lean' and 'offdiagonal_quotient_matroid_filtrations' not in r['path']]
nest = [r for r in man['files'] if r['ext'] == '.lean' and 'offdiagonal_quotient_matroid_filtrations' in r['path']]
for name, group in [('zero-import', zero), ('nested Paper XL', nest)]:
    print(name, 'files', len(group), 'lines', sum(r['lines'] for r in group),
          'decls', sum(len(decls[r['path']]) for r in group),
          'theorems', sum(r['theorems'] for r in group),
          'imports', sum(r['imports'] for r in group),
          'print_axioms', sum(r['print_axioms_lines'] for r in group))
