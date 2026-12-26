"""Check Transformers precision dispatch with a small mixed checkpoint."""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import torch as t
from safetensors.torch import save_file
from transformers import AutoModelForCausalLM

v = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path.home()/'hf-releases/dory2-4b-crystalspec-v2'
sys.path.insert(0,str(v))
import modeling_dory2 as m


def run():
    cfg = m.Dory2Config(vocab_size=128,hidden_size=128,intermediate_size=256,num_hidden_layers=3,
        layer_types=['mlp','linear_attention','full_attention'],n_input_layers=1,n_recurrent_layers=1,
        n_output_layers=1,num_attention_heads=4,num_key_value_heads=2,head_dim=32,linear_num_key_heads=2,
        linear_key_head_dim=32,linear_num_value_heads=4,linear_value_head_dim=32,loop_adapter_rank=8,
        loop_conditioning_hidden_size=32,recurrent_kv_cache_mode='last_loop',
        crystalspec_quant_config=dict(embed_w8=True,lm_head_w8=True,w4_modules=['model.layers.0.mixer.up_proj'],
                                     w8_modules=['model.layers.0.mixer.down_proj']))
    cfg.auto_map = dict(AutoConfig='configuration_dory2.Dory2Config',AutoModelForCausalLM='modeling_dory2.Dory2ForCausalLM')
    model = m.Dory2ForCausalLM(cfg)
    with TemporaryDirectory(dir='/tmp') as tmp:
        for file in ['modeling_dory2.py','configuration_dory2.py']:
            shutil.copy2(v/file,tmp)
        cfg.save_pretrained(tmp)
        sd = {k:x.bfloat16() if x.dtype==t.float32 and not k.endswith(('A_log','dt_bias')) else x
              for k,x in model.state_dict().items()}
        save_file(sd,Path(tmp)/'model.safetensors')
        loaded = AutoModelForCausalLM.from_pretrained(tmp,trust_remote_code=True,local_files_only=True,dtype=t.bfloat16)
        for k,x in loaded.state_dict().items():
            if x.dtype!=sd[k].dtype or not t.equal(sd[k],x):
                raise RuntimeError((k,x.dtype,sd[k].dtype))
        with t.no_grad():
            print('Tiny AutoModel mixed dtype PASS',loaded.generate_self_spec(t.tensor([[3,4]]),2))


if __name__=='__main__':
    run()
