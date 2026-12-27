from common import *
import evaluate as ev
import transformers
def run(s,mode):
    p=read('protocol.json')
    ref=ev.reference()
    score,logits=ev.corpus(ref,p)
    check(score==read('bf16-base.json')['corpus'],'BF16 reproduction')
    cfg=transformers.Gemma4Config.from_pretrained(BASE,local_files_only=True)
    cfg.text_config._attn_implementation='sdpa'
    cfg.audio_config._attn_implementation='eager'
    with torch.device('meta'):
        wrapper=transformers.Gemma4ForConditionalGeneration(cfg)
    wrapper.model.language_model=ref.model
    wrapper.lm_head=ref.lm_head
    wrapper.eval()
    ids=torch.tensor([p['chat_ids'][:-1]],device='cuda')
    y=wrapper.model(input_ids=ids,use_cache=False).last_hidden_state[0]
    cap=cfg.text_config.final_logit_softcapping
    actual=torch.cat([ev.checked(torch.tanh(wrapper.lm_head(x)/cap)*cap).cpu() for x in y.split(16)])
    check(torch.equal(actual,logits),'wrapper text parity')
    ids=torch.tensor([p['prompt_ids'][0]],device='cuda')
    a=wrapper(input_ids=ids,use_cache=False,logits_to_keep=1).logits
    b=ref(input_ids=ids,use_cache=False,logits_to_keep=1).logits
    check(torch.equal(a,b),'wrapper logits')
    nll=ev.F.cross_entropy(logits.double(),torch.tensor(p['chat_ids'][1:]),reduction='none')
    tok=transformers.AutoTokenizer.from_pretrained(BASE,local_files_only=True)
    top=[(int(i),tok.decode([p['chat_ids'][i+1]]),float(nll[i])) for i in nll.topk(8).indices]
    print(score,top)
    logits,_=ev.step(ref,p['prompt_ids'][2])
    b,q=[read(n+'-base.json')['examples']['P3']['token_ids'][0] for n in ('bf16','ih4')]
    check(int(logits.argmax())==b,'BF16 P3')
    margin=float(logits[b].float()-logits[q].float())
    print('P3 BF16 indentation',b,q,margin)
    save('upstream.json',dict(p3_bf16_minus_ih4_margin=margin,text_path='Gemma4ForConditionalGeneration with identical BF16 decoder and streamed placement',
            exact_chat_logits_same_head_chunks=True,exact_p1_first_logits=True,highest_nll_shifted_targets=top))
