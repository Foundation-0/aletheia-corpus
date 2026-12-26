import torch,runpy
from transformers import Qwen2Config, Qwen2ForCausalLM
from types import SimpleNamespace
b=SimpleNamespace(**runpy.run_path('gpu_bench_soca_continual.py'))
torch.set_num_threads(2)
cfg=Qwen2Config(vocab_size=128, hidden_size=32, intermediate_size=64, num_hidden_layers=2,num_attention_heads=4,num_key_value_heads=2, use_cache=False)
m=Qwen2ForCausalLM(cfg).to(torch.bfloat16)
b._enable_act_ckpt(m)
m.requires_grad_(False)
spec=b.get_layer_module_specs(m,'B')
batch=torch.randint(0,128,(4,32))
ewc=b.EWCKroneckerDiag()
for i in range(3):
    ads,count=b.attach_adapters(m,spec,[8,8],16.,{})
    b.fit_task(m,batch,[[[0,1],[2,3]]]*2,'cpu',True,.001,ewc,5.,ads,count)
    assert all(p.grad is None for p in m.parameters())
    ds=b.merge_and_detach_adapters(m,spec,ads)
    assert all(d.isfinite().all() for d in ds.values())
    assert any(d.abs().sum()>0 for d in ds.values())
    fo,ci=b.collect_ewc_kronecker_fisher(m,spec,[batch],'cpu',True)
    ewc.accumulate(fo,ci)
    gs=b.collect_tap_grams(m,spec,[batch],'cpu',True)
    print(len(fo),len(gs),b.evaluate(m,[batch],'cpu',4,True))
