"""Descriptive cross-study and batch comparisons, separate from the registered decisions."""
import csv
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import check,pin,sha,DEPLOY

# SHA-256 over each archived column with one LF per row, preserving order.
FIELDS=['prompt_sha','greedy_window','span_window']
EXPECTED=['5e920fc5423c3177c3309ac6422cf5dd4c4ed904de4cf01dcf04eb85e42c05dc',
          '5b011fee895331fef6edad743f11aa26971fdb9e2240a977f6d0f562a83436eb',
          '7ed51cb0b7a605fc3def88c506f3c9ce51cd194f0d71630822f5a23bd9c26cc2']


def fingerprints(rows,arm='window'):
    return [sha(''.join(r[k.replace('window',arm)]+'\n' for r in rows).encode()) for k in FIELDS]


def history(tables):
    current=fingerprints(tables['PREDICTIONS'])
    check(current[0]==EXPECTED[0],'ordered prompt hashes')
    for k,actual,expected in zip(FIELDS, current, EXPECTED):
        tables['REPLICATION'].append(dict(field=k,current=actual,archived=expected,identical=int(actual==expected)))
    src=Path('reference/ASTRA31_DIFFERENCES.csv')
    check(pin(src)=='ac1eba78e77d1a270fd22748b4af969ee7dc579c28078128ef570c7188fcee57','prior differences')
    with src.open(newline='') as f:
        prior=list(csv.DictReader(f))
    check(len(prior)==11 and all(r['field']=='greedy' and r['batch']=='128' and
          all(r[k]=='0' for k in ('online_action','bulk_action','online_copy','bulk_copy')) for r in prior),'prior fields')
    for row in tables.get('SERVING_DIFFERENCES',[]):
        row['also_in_prior']=int(any(all(str(row[k])==r[k] for k in
            ('seed','batch','row','prompt','field','step','online','bulk')) for r in prior))


def size_effect(d,tables):
    # Adjacent tested sizes use nested prompt sets. The first unequal byte
    # has exactly the same feedback history up to that position.
    tests=sorted((c['batch'],bytes.fromhex(c['stream']),bytes.fromhex(c['bulk']))
                 for c in d['cells'] if c['arm']==DEPLOY and not c.get('oom'))
    for (b,x,u),(c,y,v) in zip(tests,tests[1:]):
        diff=copies=actions=bulk_agree=0
        for i in range(b):
            start=i*96
            for j in range(start,start+32):
                if x[j]!=y[j]:
                    diff+=1
                    copies+=int(x[j+32]!=y[j+32])
                    actions+=int(x[j+64]!=y[j+64])
                    bulk_agree+=int(u[j]==v[j])
                    break
        tables['BATCH_STABILITY'].append(dict(seed=d['seed'],smaller=b,larger=c,shared=b,
              divergent_rows=diff,first_copy_diff=copies,first_action_diff=actions,first_bulk_agree=bulk_agree))


if __name__=='__main__':
    # Optional import check when both source archives are available.
    for name,arm,digest in [
        ('astra30_gpu_contextual_nl_graph','equilibrium','8bcf72aef2a3d7011ae00aca8d9de552774aaf3767b25ba7364d69098929e202'),
        ('astra31_gpu_clause_bidir_nl3','window','2a0b400829fb8ece8deb435d929fb18cf0e76fedfbf54dfb57131a8f8da16748')]:
        f=Path('..',name,'PREDICTIONS.csv')
        check(pin(f)==digest,'archived predictions')
        with f.open(newline='') as src:
            check(fingerprints(list(csv.DictReader(src)),arm)==EXPECTED,'archived fields')
        print(arm,digest)
