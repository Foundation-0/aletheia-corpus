from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from census import save

tool = Path('../../tools/portal_ingest_interpose.py').resolve()
queries=[tuple(line.split('\t',1)) for line in Path('operators.tsv').read_text().splitlines() if line.strip()]
def run(row):
    slug, operators=row
    proc=subprocess.run(['python3','-I','-B',str(tool),'--title',slug,'--text',operators,'--json'],
                        capture_output=True,text=True,check=True)
    result=json.loads(proc.stdout)
    save(f'interposition/{slug}.json',result)
    return [slug,result['rag_available'],result['pillars_hit'],result['rag_hits']]
with ThreadPoolExecutor(max_workers=4) as pool:
    save('interposition/summary.json',list(pool.map(run,queries)))
