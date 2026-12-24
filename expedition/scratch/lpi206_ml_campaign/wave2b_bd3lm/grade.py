import sys,json,re,statistics
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sandbox import run_fn
D=Path(__file__).resolve().parent
def read(name):
    return json.loads((D/name).read_text())
def main():
    tasks=read('data.json')['tasks']
    results={}
    for file in sorted(D.glob('gen_*.jsonl')):
        rows=[json.loads(l) for l in file.read_text().splitlines()]
        grades=[]
        bigrams=[]
        for row in rows:
            case=tasks[row['i']]
            if 'name' in case:
                grade=run_fn(row['text'],case)
            else:
                grade=dict(ok=row['text'].strip()==case['target'],target=case['target'])
            pairs=list(zip(row['visible'],row['visible'][1:]))
            bigrams.extend(pairs)
            grades.append(grade)
        results[file.stem.removeprefix('gen_')]=dict(count=len(rows),python=sum(g['ok'] for g in grades[:5]),facts=sum(g['ok'] for g in grades[5:]),grades=grades,seconds=sum(r['seconds'] for r in rows),nfe=sum(r['nfe'] for r in rows),d2=len(set(bigrams))/max(1,len(bigrams)),pad=sum(r['pad'] for r in rows),mask=sum(r['mask'] for r in rows),slots=sum(r['slots'] for r in rows),commit_attempts=sum(sum(sum(b) for b in r['schedules']) for r in rows))
    print(json.dumps(results,indent=2,allow_nan=False))
if __name__=='__main__':
    main()
