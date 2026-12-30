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
p=json.loads((REF/dst).read_text())
p['study']='ASTRA-31-GPU'
p['reference_sha256']=sha(REF/dst)
p['cores']=prepare(p['seeds'])
p['joint']='Six identical final read-only FP32 core arrays verified against both prior archives. No optimizer on these arrays. Fresh independent W fits only for G1.'
for name in ['training.py','test_words.py','PRETEST.txt','memory.py','prepare.py','register.py','router.py','joint.py','inference.py','guard.sh','queue.sh']:
    p['inherited'][name]=sha(Path(name))
if sha(Path('prose.py'))!=p['data_program_sha256']:
    raise ValueError('generator')
p['train_order']={str(seed):random.Random(seed).sample(['A','C','C-selckpt'],3) for seed in p['seeds']}
p['selective']='Independent random.Random(seed).sample([A,C,C-selckpt],3) order per seed. '+p['selective'].split('. ',1)[1]
p['router']={
    'modes':['bidir','window','isolated','combined','bare'],
    'counts':dict(bidir=21353,window=16729,isolated=16729,combined=29545,bare=21353),
    'formulas':{'bidir':'256*32 + 2*32 + 2*3*32*(32+32) + 65*6 + 10*32 + 33*3 = 21353',
                'combined':'21353 + 256*32 = 29545','bare':'21353',
                'window and isolated':'256*24 + 2*24 + 73*128 + 129*6 + 10*32 + 33*3 = 16729'},
    'features':'Only final normalized core state minus the inclusive causal t-7..t mean (zero past) in bidir, window and isolated. Bare uses centered input embeddings only. Combined concatenates centered embeddings then detrended states. Last 24 whole ASCII words within the last 96 bytes including boundary . ! ? LF, after previous boundary. Weighted sum over first 7 letters with weights 3,1,1,1,1,1,1 then biasless linear projection to 32 then affine LayerNorm. No lexical matching. No core parameters added. Only bidir deployed.',
    'architecture':'1-layer bidirectional GRU, 32 hidden channels per direction, no biases, zero initial states and right zero padding. 64->6 affine word head. Local controls reproduce the previous 24-channel projection and LN, 72->128->6 SiLU MLP over +/-1 word or both neighbors zeroed in isolated. Classes other, subject, object and three relations. Among exactly two entities the larger subject minus object logit gets subject. Reject ties. Sole query source must be subject. 9->32->3 SiLU MLP on five resulting counts and one-hot punctuation chooses none, write, query. Reject invalid arity, operands longer than seven. Reverse relation order for nested queries, 1..3 hops. Same graph policy for all.',
    'fit':'C frozen, eval, detached. Original 4096 padded 256-byte short training examples per seed, each four shuffled clauses (active, reversed, query, negative). Five separate FP32 fits, same draws, AdamW lr 0.003, betas 0.9/0.999, eps 1e-8, weight decay .01 except projection .01*256/input_width, 1024 updates x 128 clauses with replacement. Mean CE on real word labels plus mean action CE on gold counts and punctuation plus 0.25 times batch-mean write-masked softplus of negative true subject-object logit margin gap. Seed+9000 init, seed+301 device generator. Last only. Fit all heads before held-out evaluation. Per head <=32768 parameters and <1.5 percent of core.'}
p['decode']=p['decode'].replace('NL2','NL3')+' Check actions and copied bytes on 16 x 160 steps per seed. Verify all measured 32-step augmented streams against bulk clause inference on the same prefixes with generated feedback, including predicted events, patches and greedy bytes. Compare initial copy span to retrieval. No oracle routing or reset inside timing.'
p['telemetry']+=' Require >=8 GiB MemAvailable, pre and post GPU <50 MiB, live GPU memory <6.5 GiB. Worker outputs persisted before resource cleanup.'
p['gates']={
'G1':'All three seeds strictly lower ns/step and allocated peak bytes and higher tokens/J for selective vs A. Equal 128 losses and final FP32 parameter SHA256 vs C on every seed.',
'G2':'In every one of the ten pooled cells bidir >=692/768, >=576 additional hits vs each of A and C, shuffled <=76/768. All 240 cuts exact for dense and augmented C (0 max abs and equal SHA256 through cut).',
'G3':'Every seed 64x8192 augmented Wiki NLL < A and absolute delta from C <=0.005 nats/byte. Zero false override bytes in 1572864 positions. At 4096 exact mod-32 trajectories 768/768 augmented and 0/768 A.',
'G4':'All 12 seed x batch 8,32,64,128 comparisons strictly higher tok/s and tok/J and lower peak bytes than A, and zero online vs bulk mismatches including B=1. B=1 performance descriptive.',
'G5':'Bidir minus isolated >=10 pp (>=77 hits) in each two, three and passive cell. Strictly beat window in all four two and three cells. Strictly beat bare in all ten cells and bidir minus combined >= -0.5 pp overall (>= -38 hits of 7680). At each overwrite length first correct <=15% (<=115) and stale >=85% (>=653) of all 768.',
'G6':'Pure stdlib audit with integer or Decimal arithmetic, >=1500 targeted semantic and integrity mutations all killed, both tools byte-identical under -I -B, -I -O -B and -I -B -W error. Include SHA256SUMS and SERVING_NL3.svg.'}
for k,h in p['inherited'].items():
    if sha(Path(k))!=h:
        raise ValueError(k)
dst.write_text(json.dumps(p,indent=2)+'\n')
digest=sha(dst)
seal.write_text(digest+'  PREREGISTRATION.json\n')
for f in [dst,seal]:
    f.chmod(0o444)
print(digest)
