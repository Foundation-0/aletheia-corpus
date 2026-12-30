"""One-shot CPU-only preregistration in a new workspace."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from prepare import REF,prepare
import prose

dst=Path('PREREGISTRATION.json')
if dst.exists() or Path('PREREGISTRATION.sha256').exists() or list(Path('raw').iterdir()):
    raise FileExistsError('study already started')
pre=subprocess.check_output([sys.executable,'-I','-B','test_words.py'])
Path('PRETEST.txt').write_bytes(pre)
p=json.loads((REF/dst).read_text())
for k in ['joint','joint_steps','nl','decode','router','phase','gates','audit','telemetry']:
    p.pop(k)
p['study']='ASTRA-30-GPU'
p['batches']=[1,8,32,64,128]
p['params'].pop('R')
p['cores']=prepare(p['seeds'])
p['joint']='Use only the exact final FP32 A,C arrays from the ASTRA-28 640-step joint training. No core optimization or new parameters. Fresh independent W fits only for G1.'
for name in ['training.py','test_words.py','PRETEST.txt','memory.py','prepare.py','register.py']:
    p['inherited'][name]=hashlib.sha256(Path(name).read_bytes()).hexdigest()
p['data_program_sha256']=hashlib.sha256(Path('prose.py').read_bytes()).hexdigest()
p['nl']=dict(vocabulary=[prose.TRAIN,prose.TEST],writes=prose.WRITES,reverse=prose.REVERSED,
    questions=prose.QUESTIONS,suites=prose.SUITES,relations=prose.REL,pairs_per_seed=128,
    corpus_sha256=pre.decode().split()[-1],
    layout='48 fresh router training names and 48 original held-out names, all absent as ASCII words case-insensitively in Wiki train. Sixteen edges, same-source foil, Wiki test filler. As in ASTRA-28 the first required commit (stale on overwrite) precedes query by d. Other edges shuffled. Passive pairs alternate 1 reversed hop and 2 hops with one or both reversed. Subject owns the relation, object holds the role. Only the decisive destination changes as an equal-length whole word.',
    score='Seven greedy bytes with feedback, exact over target length as in ASTRA-28. Also report whole copied spans, both-correct pairs, stale and full parses. Shuffle occupied values with fixed points allowed using seed*1000000 + T*100 + suite_index*1000 + row + boundary_index. First-write, shuffle and all feature/context fits on identical cases.',
    causality='First 8 prompts in each seed/cell. Append a suffix. Change every byte strictly after cut (query, initial commit, interior, query repeated twice). Compare all FP32 logits up through cut for dense and patched C with SHA256 and max absolute difference.')
p['router']={
    'modes':['combined','isolated','bare','equilibrium'],
    'features':'Centered byte embeddings and final normalized core state minus causal mean at t-7..t with zero padding. Fixed first-letter weight 3 and remaining weights 1 over first seven letters. Shared biasless linear projection to 24, layer norm. No lexical matching. At . ! ? LF, last 96 bytes including delimiter. Complete ASCII words only. Zero-padded +/-1 word window or both neighbors zero for isolated.',
    'architecture':'72-128-6 SiLU MLP with exclusive other, subject, object and three relation logits. Among two entity predictions maximize joint subject/object logit with one of each, abstain on tie. No ordering prior. Sole query source must be subject. Event 9-32-3 SiLU MLP on five role counts plus punctuation one-hot, argmax none/write/query. Reject invalid arity. Reverse nested of-chain, max three hops. Up to seven bytes per operand.',
    'fit':'Frozen C in eval mode. Four independent identical-budget fits on 4096 padded 256-byte short examples per seed (two directions, query, negative). Gold role and event cross-entropy, optional pair ranking on gold entities. AdamW 0.003, wd_q=.01*256/input_width, other decay .01, 1024 updates sampling 128 clauses per step. Seed+9000 initialization and seed+301 draws. Last only. Fit all heads before any retrieval. Combined alone deployed. Cap 32768 FP32 and <1.5% per head.'}
p['phase']='For each seed, all 256 mod-32 start and odd stride pairs. Autoregress from first two bytes through index 4096. Early stop if every row wrong. No alphabetic operand on any still-exact trajectory.'
p['decode']='Joint A,C,C+G-NL2 in left rotation by seed index plus batch index. Interleave actual 8192 test prompts across all five suites. Prefill through 8191 outside timing. 32 greedy cached steps including query byte, full on-device routing and graph updates. Require eager, warm and measured replay agreement. Reset outside timing. At least 1 s of synchronized active replay per arm. Peak live allocation from capture through measurement, OOM is a nonwin. Report per-seed paired incremental latency versus C and pooled rates by sums.'
p['telemetry']='Guard workers sequentially, log GPU idle before and after, require torch allocated bytes zero. NVML device power samples (~5ms poll plus measured endpoints), trapezoid on monotonic ns, no idle subtraction. Report whole-worker and active span energy separately. Use integer ns and twice mW*ns areas for exact verdicts.'
p['gates']={
'G1':'Each seed at 8192 strictly lower time, peak bytes and joules per token for C-selckpt vs Flash A. All 128 losses equal and final SHA256 equal to C.',
'G2':'Each of ten cells combined >=692/768, >=576 additional hits vs each of A and C, shuffled <=76/768. All 240 cuts exact for both streams.',
'G3':'Every seed at T=8192 augmented NLL < A and absolute delta from C <=0.005 nats/byte. All 768 phase trajectories exact.',
'G4':'Every seed at B=8,32,64,128 augmented strictly higher throughput and tok/J and lower peak than Flash A. Report B=1 separately.',
'G5':'All ten cells for all ablations. Sharp defined prospectively as >=10 percentage points combined minus isolated in each two, three and passive cell. No feature ordering requirement. At each overwrite distance combined >=90%, first <=15% and stale first >=85% of all prompts.',
'G6':'Stdlib CPU replay and verdicts, zero bare asserts, integer or exact decimal comparisons, >=500 targeted kills no survivors, both tools identical across -I -B, -I -O -B and -I -B -W error. Seal all outputs including weights, no absolute home paths in authored code, report or CSV, post GPU <50 MiB.'}
p['audit']='No selecting or rerunning completed measurements. Record failures, allow implementation fixes without changing design. Exclude only SHA256SUMS itself and the incoming brief and live log from project seals. The audit checks internal consistency, not independent proof of execution.'
for k,h in p['inherited'].items():
    if hashlib.sha256(Path(k).read_bytes()).hexdigest()!=h:
        raise ValueError(k)
dst.write_text(json.dumps(p,indent=2)+'\n')
digest=hashlib.sha256(dst.read_bytes()).hexdigest()
Path('PREREGISTRATION.sha256').write_text(digest+'  PREREGISTRATION.json\n')
for f in [dst,Path('PREREGISTRATION.sha256')]:
    f.chmod(0o444)
print(digest)
