from pathlib import Path
import json
import runpy
source = Path(__file__).resolve().parent.parent / 'corpus_recursion_4m'
previous = runpy.run_path(str(source / 'verify_4m_recursion_unlocks.py'))
cases = previous['part_d_caustic']()['cases']
if cases != json.loads((source / 'CORPUS_RECURSION_4M_CERT.json').read_text())['parts']['D_triangle_caustic']['cases']:
    raise ValueError('different arithmetic')
print('identical legacy rows', len(cases), 'gcd degrees', [c['gcd_degree'] for c in cases])
