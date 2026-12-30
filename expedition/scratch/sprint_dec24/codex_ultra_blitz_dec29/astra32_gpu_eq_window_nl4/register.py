"""One-shot CPU-only preregistration. The study directory must not contain worker records."""
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from prepare import REF,prepare,sha
import prose

dst=Path('PREREGISTRATION.json')
seal=Path('PREREGISTRATION.sha256')
if dst.exists() or seal.exists() or list(Path('raw').iterdir()):
    raise FileExistsError('study already started')
pre=subprocess.check_output([sys.executable,'-I','-B','test_words.py'])
if pre!=(REF/'PRETEST.txt').read_bytes():
    raise ValueError('not the original 7680 prompts')
Path('PRETEST.txt').write_bytes(pre)
last=Path('../astra31_gpu_clause_bidir_nl3')
if sha(last/dst)!='1a04f5737c3f23d702d3a34c2c94a3052539d037500878b6fc6190a48e65dc0a' or pre!=(last/'PRETEST.txt').read_bytes():
    raise ValueError('second archive')
p=json.loads((last/dst).read_text())
p['prior_sha256']=sha(last/dst)
p['training_pins']={}
for seed in p['seeds']:
    data=b''.join(x.encode().ljust(256) for x,_ in prose.training_rows(seed))
    pin=hashlib.sha256(data).hexdigest()
    records=[json.loads((base/f'raw/J{seed}.json').read_bytes()) for base in [REF,last]]
    if not all(rec['corpus']==pin for rec in records):
        raise ValueError('training bytes')
    p['training_pins'][str(seed)]={'corpus':pin,'draws':records[1]['heads']['window']['draws'],
                                   'window':records[1]['heads']['window']['final']}
if sha(Path.home()/'Projects/expedition/scripts/host_resource_guard.py')!=p['guard_sha256']:
    raise ValueError('guard')

p['study']='ASTRA-32-GPU'
p['reference_sha256']=sha(REF/dst)
p['cores']=prepare(p['seeds'])
p['joint']='Six identical final read-only FP32 core arrays verified against both prior archives. No optimizer on these arrays. Fresh independent W fits only for G1.'
for name in ['test_router.py','run_benchmark.py','retrieval.py','evaluate.py','online.py','decode.py','training.py','test_words.py','PRETEST.txt','memory.py','prepare.py','register.py','router.py','joint.py','inference.py','guard.sh','queue.sh']:
    p['inherited'][name]=sha(Path(name))
if sha(Path('prose.py'))!=p['data_program_sha256']:
    raise ValueError('generator')
p['train_order']={str(seed):random.Random(seed).sample(['A','C','C-selckpt'],3) for seed in p['seeds']}
p['selective']='Independent random.Random(seed).sample([A,C,C-selckpt],3) order per seed. '+p['selective'].split('. ',1)[1]
p['router']={
    'modes':['nl4','window','matched','isolated','combined','bare'],
    'counts':dict(nl4=22825,window=16729,matched=22825,isolated=22825,combined=22825,bare=22825),
    'formulas':{'nl4 and matched controls':'256*24 + 121*128 + 129*6 + 10*32 + 33*3 = 22825',
                'window':'256*24 + 2*24 + 73*128 + 129*6 + 10*32 + 33*3 = 16729'},
    'features':'Last 24 whole ASCII words in final 96 bytes including punctuation (. ! ? LF), after previous boundary. Pool first seven letters with weights 3,1,1,1,1,1,1. Equilibrium = final normalized core state minus causal inclusive 8 byte mean with zero past. Only bare and combined controls see centered static embeddings. Combined splits projection into 12 bare and 12 equilibrium channels, then joint normalization. Zero new core bytes. No entity or relation lists, template regexes, or labels available to inference.',
    'architecture':'Only nl4 deployed. Shared biasless 256 to 24, then unit L2 normalization per word, eps 1e-12. Zero padded offsets -2..2, no recurrence in router. SiLU MLP 120 to 128 to 6. Matched radius one and isolated radius zero mask outer slots and all neighbors respectively. Window denotes original radius one 16729 parameter equilibrium comparator with affine LayerNorm, 72 to 128 to 6. Classes other, subject, object and three relations. For two entities the larger subject minus object score gets subject. Reject ties. One subject required. 9 to 32 to 3 SiLU event MLP on five tag counts and one-hot punctuation selects none, write, query. Reject invalid arity or operands longer than seven. Reverse nested relation order at query for 1 to 3 hops.',
    'fit':'Six separate last-iterate FP32 fits, same 4096 original examples per seed each with 4 clauses, 1024 updates of 128 clauses with replacement. C frozen. Seed+9000 initialization and seed+301 device draws. AdamW betas .9/.999 eps 1e-8, .01 decay including projection. Cosine from .006 to .0003 inclusive. Independent .10 inverted dropout of each whole neighbor per slot and example during training only. Legacy window reproduces constant .003 and no dropout. Word CE excluding padding + action CE on true counts and punctuation + .25 times batch mean write-masked softplus of negative true subject-object logit margin gap. All fits precede held-out runs. Each router <=25000 and <1.15 percent of C. Primary <=24000.'}
p['decode']=p['decode'].replace('NL3','NL4')
p['gates'].update({
'G2':'Each of ten pooled cells nl4 >=692/768, >=576 more hits than each of A and C, scrambled <=76/768. All 240 cuts exact for dense and augmented C (zero max absolute difference and equal SHA256 through cut).',
'G5':'NL4 minus isolated >=77 hits in each two, three and passive cell. Strictly beat bare in all ten cells and combined overall. Equal or better than original three-word equilibrium window overall OR strictly better pooled across four two and three cells. Report matched radius one separately. At each overwrite length first correct <=115 and stale >=653 out of 768.',
'G6':'Pure stdlib zero binary float audit. At least 2000 targeted semantic and integrity mutations all killed. Both tools byte identical under -I -B, -I -O -B and -I -B -W error. Include SHA256SUMS and SERVING_NL4.svg.'})
for k,h in p['inherited'].items():
    if sha(Path(k))!=h:
        raise ValueError(k)
dst.write_text(json.dumps(p,indent=2)+'\n')
digest=sha(dst)
seal.write_text(digest+'  PREREGISTRATION.json\n')
for f in [dst,seal]:
    f.chmod(0o444)
print(digest)
