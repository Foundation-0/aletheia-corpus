"""Prerequisite checks and one-shot seal after development, before any final workers."""
import hashlib,json,subprocess,sys,gzip
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import lengths,prose

old=Path('../astra32_gpu_eq_window_nl4')
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def check(ok,msg):
    if not ok:
        raise ValueError(msg)
def read(path):
    return json.loads(Path(path).read_bytes())
def main():
    dst=Path('PREREGISTRATION.json')
    seal=Path('PREREGISTRATION.sha256')
    check(not dst.exists() and not seal.exists() and not list(Path('raw').iterdir()),'already started')
    check(sha(old/dst)=='d9908db4025340380d6cc7d6673b337b51688bae71b37d49dc458796a059f273','archive')
    p=read(old/dst)
    p['prior_sha256']=sha(old/dst)
    p['study']='ASTRA-34-GPU'
    for name,core in p['cores'].items():
        check(sha(old/'weights'/f'{name}.npz')==core['file'],'core pin')
    for seed in p['seeds']:
        p['training_pins'][str(seed)]['nl4']=read(old/f'raw/J{seed}.json')['heads']['nl4']['final']
    for name in ['prose.py','kernel_scan.py','training.py','models.py','stimuli.py','memory.py','test_words.py']:
        check(sha(name)==sha(old/name),'frozen implementation')
    pre=subprocess.check_output([sys.executable,'-I','-B','test_words.py'])
    check(pre==(old/'PRETEST.txt').read_bytes(),'primary preflight')
    Path('PRETEST.txt').write_bytes(pre)
    p['distances'].append([2048,1952])
    p['primary']=[4096,8192]
    p['additional_grid']=[2048,4096]
    pool=prose.pool(gzip.decompress(Path('test.utf8.gz').read_bytes()))
    supplement=hashlib.sha256()
    for seed in p['seeds']:
        for suite in prose.SUITES:
            for x,r in lengths.generate(seed,2048,1952,suite,pool):
                supplement.update(x)
    p['short_sha256']=supplement.hexdigest()
    runs=read('diag/dev.json')['runs']
    scores={k:[sum(r['flags'][k].count('1111') for r in runs),
               sum(f.count('1') for r in runs for f in r['flags'][k])] for k in ['dil','conv','unit','contrast']}
    family=max(scores,key=scores.get)
    check(family=='contrast','development outcome')
    p['development']=scores
    p['router'].update(family=family,modes=['nl5','nl4','window','matched','isolated','combined','bare','local'],
        counts=dict(nl5=19689,nl4=22825,window=16729,matched=19689,isolated=19689,combined=19689,bare=19689,local=19689),
        formulas={'nl5':'256*24+121*40+201*40+41*6+10*32+33*3','nl4':'256*24+121*128+129*6+419','window':'256*24+48+73*128+129*6+419'},
        architecture='Shared biasless 256 to 24 L2 projection. Two centered five-tap word convolutions. SiLU(120 to 40) with padding positions zeroed, then residual SiLU(200 to 40) using differences against the center, linear 40 to 6 tags. Mask second neighbors for local RF5, further mask first layer to RF3 (matched) and RF1 (isolated). Compare NL4 and original window. '+('Classes'+p['router']['architecture'].split('Classes')[1]))
    p['router']['fit']=p['router']['fit'].replace('Six separate','Eight separate')
    p['decode']=p['decode'].replace('NL4','NL5')+' Disable BF16 reduced-precision reductions and tile 128x1 cached QKV into two 64-row maps in every arm for serving. TF32 already off. Track raw online/bulk max logit deltas outside timing.'
    p['telemetry']=p['telemetry'].replace('>=8 GiB','>=10 GiB')
    p['gates']['G2']=p['gates']['G2'].replace('nl4','nl5')+' Require both dense baselines at zero. Preserve historical grid and show the 2048/4096 grid separately under identical criteria.'
    p['gates']['G4']+=' Also require no cross-batch greedy, copy or action differences on shared NL5 prompts.'
    p['gates']['G5']=p['gates']['G5'].replace('NL4','NL5')+' Also require strict overall gains over NL4 and matched RF3. Report RF5 masking separately.'
    p['gates']['G6']=p['gates']['G6'].replace('NL4','NL5')
    p['audit']+=' Preregister after diagnostics and disjoint development, before W, J, E, N or D. No tuning after final test.'
    names=['kernel_scan.py','stimuli.py','models.py','training.py','test_words.py','PRETEST.txt','memory.py','register.py','router.py','joint.py','inference.py','guard.sh','queue.sh','test_router.py','run_benchmark.py','retrieval.py','evaluate.py','online.py','decode.py','precision.py','lengths.py','prose.py','diagnose.py','diagnostic.sh','devset.py','develop.py','DEVELOPMENT.md','DEVELOPMENT.sha256','reference/ASTRA32_DIFFERENCES.csv']
    p['inherited']={k:sha(k) for k in names}
    p['diagnostic_inputs']={str(k):sha(k) for k in sorted(Path('diag').glob('*.json'))}
    check(len(p['diagnostic_inputs'])==11,'diagnostic coverage')
    check(sha(Path.home()/'.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py')==p['guard_sha256'],'guard')
    dst.write_text(json.dumps(p,indent=2)+'\n')
    seal.write_text(sha(dst)+'  PREREGISTRATION.json\n')
    dst.chmod(0o444)
    seal.chmod(0o444)
    print(sha(dst),scores)

if __name__=='__main__':
    main()
