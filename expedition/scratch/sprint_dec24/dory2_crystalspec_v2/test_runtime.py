"""Small CPU exercises of real cached state and the release's generation helpers."""
import sys
from pathlib import Path
import torch
release = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path.home()/'hf-releases/dory2-4b-crystalspec-v2'
sys.path.insert(0,str(release))
import modeling_dory2 as m


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


@torch.inference_mode()
def test():
    torch.manual_seed(7)
    torch.set_num_threads(2)
    tiny = m.Dory2Config(vocab_size=128, hidden_size=128, intermediate_size=256,
                         num_hidden_layers=5, layer_types=['mlp','linear_attention','full_attention','mlp','mlp'],
                         n_input_layers=1,n_recurrent_layers=3,n_output_layers=1,
                         num_attention_heads=4,num_key_value_heads=2,head_dim=32,
                         linear_num_key_heads=2,linear_key_head_dim=32,
                         linear_num_value_heads=4,linear_value_head_dim=32,
                         loop_conditioning_hidden_size=32,loop_adapter_rank=8,
                         recurrent_kv_cache_mode='last_loop')
    model = m.Dory2ForCausalLM(tiny).eval().bfloat16()
    prompt = torch.tensor([[15,29,11,3,14]])
    for dtype in ('q4_0','int4','q3','unknown'):
        for attempt in (lambda:m.Dory2Cache(kv_cache_dtype=dtype),
                        lambda:model(prompt,use_cache=True,kv_cache_dtype=dtype)):
            try:
                attempt()
            except ValueError:
                continue
            raise RuntimeError('KV guard failed')
    for mode in ('last_loop','per_loop'):
        for dtype in ('bfloat16','float16','q8_0'):
            with m.Dory2Cache(mode,dtype) as cache:
                model._step(prompt,cache,4)
                before = cache.kv_bytes()
                with cache.fork() as trial:
                    model._step(prompt[:,:1],trial,4)
                    require(trial.tokens == 6 and cache.tokens==5 and cache.kv_bytes()==before,'fork corruption')
                require(len(cache)==(4 if mode=='per_loop' else 1),'slot count')
                require(cache.key_cache[1+1].dtype == (torch.int8 if dtype=='q8_0' else getattr(torch,dtype)), 'dtype')
            require(cache.tokens==cache.kv_bytes()==cache.gdp_state_bytes()==0, 'clear')
    out = prompt
    with m.Dory2Cache() as cache:
        ids = prompt
        for _ in range(12):
            ids = m._greedy(model._step(ids,cache,4))[:,None]
            out = torch.cat([out,ids],1)
    for sam in (False,True):
        spec,stats = model.generate_self_spec(prompt,12,sam=sam,return_stats=True,eos_token_id=None)
        require(torch.equal(spec,out) and stats['proposed']==11, 'greedy mismatch')
    direct = model.generate_direct_margin(prompt,12,tau=float('inf'),eos_token_id=None)
    require(torch.equal(out,direct),'rollback')
    _,stats = model.generate_direct_margin(prompt,12,tau=0,return_stats=True,eos_token_id=None)
    require(stats['k2_exits']==11, 'early exit')
    declared = model.generate(prompt,max_new_tokens=4,do_sample=False,num_loops=4,eos_token_id=None,
                              pad_token_id=0,attention_mask=torch.ones_like(prompt))
    require(torch.equal(declared,out[:,:9]),'HF generate mismatch')
    require(m._greedy(torch.tensor([[1.,2.,2.]]).expand(64,-1)).eq(1).all().item(), 'ties')
    print('CPU cache, greedy, rollback, 64 ties and HF generate PASS')


if __name__=='__main__':
    test()
