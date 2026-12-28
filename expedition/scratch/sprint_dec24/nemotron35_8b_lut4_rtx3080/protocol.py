from common import *
import pyarrow.parquet as pq
DATA_REV='b08601e04326c79dfdd32d625aee71d232d685c3'
BENCH='Write a detailed 600-word story about a lighthouse keeper who discovers an old map in a bottle. Include dialogue and a surprising ending.'
CASES=[
    ('The service is down.','Which team should handle this ticket?',{'billing':'Payments and invoices','operations':'Service outages'},1),
    ('A box contains 17 red and 25 blue marbles.','How many marbles are there?',{'32':'32','42':'42','52':'52'},1),
    ('3x + 7 = 28','Find x.',{'7':'7','9':'9','5':'5'},0),
    ('All blips are zogs. No zogs are trams.','Can a blip be a tram?',None,0),
    ('Mira arrived before Jun. Ben arrived after Jun but before Ali.','Who was second?',{'Mira':'Mira','Ali':'Ali','Jun':'Jun','Ben':'Ben'},2),
    ('The ballot records 140 votes in favour and 35 against.','Was a majority in favour?',None,1),
    ('No customers can open the site.','Rate the service impact.',['Low impact','Degraded service','Unavailable'],2),
    ('The bill includes a duplicate charge. The website loads normally.','Which team should take this request?',{'billing':'Invoice disputes','operations':'Outages'},0),
]
def cases():
    result=[]
    for state,question,options,gold in CASES:
        q=dict(type='noul' if options is None else 'score' if isinstance(options,list) else 'choice',instructions=question)
        if options is not None: q['criteria']=options
        result.append(dict(request=dict(state=state,questions={'answer':q}),expected_index=gold))
    return result

def dataset(tokenizer):
    file=next((HUB/'datasets--Salesforce--wikitext/snapshots'/DATA_REV/'wikitext-2-raw-v1').glob('test-*.parquet'))
    raw='\n\n'.join(pq.ParquetFile(file).read(columns=['text'])['text'].to_pylist())
    ids=tokenizer.encode(raw,add_special_tokens=False,verbose=False)
    digest=lambda x:hashlib.sha256(json.dumps(x).encode()).hexdigest()
    check(len(ids)==301616,'split')
    bench=[1]+tokenizer.encode(BENCH,add_special_tokens=False)
    meta=dict(dataset='Salesforce/wikitext',subset='wikitext-2-raw-v1',revision=DATA_REV,split='test',
        parquet_sha256=sha(file),tokens=len(ids),ids_json_sha256=digest(ids),first_512_sha256=digest(ids[:512]),
        windows=(len(ids)+511)//512,join='Two newlines between every row. No special tokens. Python json.dumps of integer lists for hashes.',
        window='Disjoint windows of 512 targets, including the last partial window. Fresh BOS 1, no cross-window state.')
    p=dict(dataset=meta,source=REPO,revision=REV,tokenizer_sha256=sha(SRC/'tokenizer.json'),cases=cases(),
       native='state_sees_own_question, unit temperature, one bidirectional read per question. Argmax on ordered options including false then true and ascending score levels.',
       masked='One untemplated bidirectional vocabulary probe per window. BOS, the first 47 tokens and mask 100 predict the withheld 48th token. No suffix.',
       causal_probe='Diagnostic only. Force causal SDPA in all 34 layers. Shift by one, right pad inputs, discard padding targets. Exact full vocabulary, no sampling.',
       scoring='FP32 log_softmax, pooled NLL and forward KL from BF16 in nats, FP64 sums. Median over per-token KL. Top-1 argmax, exact unordered top-five set, shared fraction and teacher argmax in candidate five. Ties favour lowest IDs.',
       teacher='Save final BF16 states, reproject with unchanged BF16 head in the same chunks. Verify full logits by SHA-256 before accepting comparisons.',
       baseline='Unrotated symmetric signed RTN, group size 64, FP16 scale max(abs(w))/7, nearest even, codes -7 to 7. Same retained tensors.',
       bench=BENCH,benchmark_ids=bench,decode='Causal diagnostic only. Greedy dynamic cache, warmup then 128 timed steps after prefill and first token. Finite check and argmax each step. TTFT excludes tokenisation and loading.',
       native_timing='One prepared first case, warmup then repeated complete decision reads including score selection, without tokenisation. Zero generated tokens.')
    return torch.tensor(ids,dtype=torch.long),p

def inputs(ids,mode):
    pad=F.pad(ids,(0,(-len(ids))%512)).reshape(-1,512)
    if mode=='masked':
        x=F.pad(pad[:,:47],(1,1),value=1)
        x[:,-1]=100
        return x,pad[:,47].contiguous()
    return F.pad(pad[:,:-1],(1,0),value=1),ids

def set_causal(m,flag):
    m.model.config.is_causal=flag
    for layer in m.model.layers:
        layer.self_attn.is_causal=flag
