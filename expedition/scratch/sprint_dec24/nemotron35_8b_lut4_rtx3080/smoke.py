"""Fresh local release import and exact replay of native and diagnostic results."""
from common import *
from protocol import inputs,dataset,set_causal
from bench import greedy
import importlib.util

def run(s,arm):
    spec=importlib.util.spec_from_file_location('staged_nemotron_lut4',ROOT/'nemotron_lut4.py')
    loaded=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=loaded
    spec.loader.exec_module(loaded)
    m=loaded.load_packed(ROOT,'cuda:0')
    p=read(ROOT/'eval_protocol.json')
    tok=m._get_decision_tokenizer()
    ids,plan=dataset(tok)
    check(p==plan,'tokenizer/protocol')
    answers=[]
    for c,row in zip(p['cases'],read(HERE/'lut4-decisions.json')['rows'],strict=True):
        got=m.system_one(**c['request'])
        check(got['answers']==row['answer'] and got['usage']['output_tokens']==0,'native replay')
        answers.append(got)
    x,y=inputs(ids,'masked')
    logits=m(input_ids=x[:1].cuda()).logits
    check(logits.shape==(1,49,131072) and torch.isfinite(logits).all().item(),'vocabulary forward')
    check(all(not layer.self_attn.is_causal for layer in m.model.layers),'native mask')
    set_causal(m,True)
    output=greedy(m,p['benchmark_ids'],128)()
    ref=read(HERE/'lut4-timing.json')['runs'][0]
    check(all(output[k]==ref[k] for k in ('token_ids','first_token')),'cached replay')
    record=dict(native_answers=answers,vocabulary_shape=list(logits.shape),vocabulary_sha256=hashlib.sha256(tbytes(logits)).hexdigest(),
         cached_steps_exact=128,loader_sha256=sha(ROOT/'nemotron_lut4.py'),device='cuda:0',
         native_answers_exact=len(answers),finite=True)
    print(record['vocabulary_sha256'],len(answers))
    save(HERE/'smoke.json',record)
