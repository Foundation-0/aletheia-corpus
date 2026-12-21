import ast,json,hashlib,statistics
from pathlib import Path
D=Path(__file__).resolve().parent
def require(c,msg):
    if not c:
        raise RuntimeError(msg)
def read(name):
    return json.loads((D/name).read_text())
def rows(name):
    return [json.loads(r) for r in (D/name).read_text().splitlines()]
def main():
    prompt=D.parent/'PROMPT_W21_WAVE2B_QWEN3_BD3LM.md'
    require(hashlib.sha256(prompt.read_bytes()).hexdigest()==(D/'prereg.sha256').read_text().split()[0],'prereg')
    arms=('PCWSC-VB','H128-PCWSC-VB','RandProt-Q4')
    sizes=[read(f'size_{a}.json') for a in arms]
    require(len({r['bytes'] for r in sizes})==1 and len({r['payload'] for r in sizes})==1,'bytes')
    kl=[read(f'kl_{a}.json') for a in arms]
    keys=lambda rs:[(r['suite'],r['i'],r['rate'],r['positions']) for r in rs]
    require(len(kl[0])==66 and all(keys(r)==keys(kl[0]) for r in kl),'held-out pair masks')
    require(all(len(r['kl'])==len(r['positions']) for arm in kl for r in arm),'KL counts')
    layer=read('layers.json')
    require([r['layer'] for r in layer['rows']]==list(range(28)),'layers')
    require(layer['vb']==sorted(range(28),key=lambda i:(-layer['rows'][i]['kl'],i))[:10],'ranking')
    tags=('FP32_expanded_stock','PCWSC-VB_packed_pact','RandProt-Q4_packed_pact','PCWSC-VB_packed_random','PCWSC-VB_expanded_pact')
    gens=[rows(f'gen_{tag}.jsonl') for tag in tags]
    require(all([r['i'] for r in g]==list(range(10)) for g in gens),'10 prompts')
    require(all(a['ids']==b['ids'] and a['traces']==b['traces'] for a,b in zip(gens[1],gens[4],strict=True)),'generation parity')
    require(all(a['schedules']==b['schedules'] and a['nfe']==b['nfe'] for a,b in zip(gens[1],gens[3],strict=True)),'random quota parity')
    require((D/'grades.json').read_bytes()==(D/'grades_r4_optimized.json').read_bytes()==(D/'grades_r4_warning.json').read_bytes(),'R4')
    require(all(not isinstance(n,ast.Assert) for p in D.glob('*.py') for n in ast.walk(ast.parse(p.read_text()))),'bare assert')
    report=D.parent/'REPORT_W21_WAVE2B_QWEN3_BD3LM.md'
    require(chr(8212) not in report.read_text(),'em dash')
    require(not any(p.suffix in ('.safetensors','.pt','.pth','.bin','.gguf','.ckpt') for p in D.rglob('*') if p.is_file()),'weights')
    require(not (Path.home()/'hf-releases/diffusion/qwen3-0.6B-bd3lm-pact-q4-mlabs').exists(),'release staged')
    print(json.dumps(dict(pair_masks=66,layer_rows=28,generation_rows=50,parity=10,quota_replay=10,byte_budget=sizes[0]['bytes'],r4='PASS',weights=0,report_em_dashes=0,staged=False)))
if __name__=='__main__':
    main()
