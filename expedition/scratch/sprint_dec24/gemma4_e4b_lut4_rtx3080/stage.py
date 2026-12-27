import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import *
from safetensors import safe_open
from levels import normal_levels

def prepare(receipt):
    win=receipt['decision']['winner']
    if not win:
        print("No eligible release.")
        return
    check(tmp.resolve()==tmp and set(root.iterdir())=={tmp},'staging path')
    weights=receipt['weights'][win]
    folder=tmp/win
    for a in ('A','B','raw'):
        check(sha(tmp/a/'model.safetensors')==receipt['weights'][a]['sha256'],'post-run integrity')
    check(sha(folder/'config.json')==weights['config_sha256'],'configuration')
    check(sha('gemma4_lut4.py')==receipt['loader_sha256'],'loader')
    check(max(receipt['numerical_checks'][win]['ordered'].values())<.01,'numerical gate')
    sizes={}
    total=0
    tensors={}
    with safe_open(folder/'model.safetensors',framework='np') as ck:
        for k in ck.keys():
            t=ck.get_slice(k)
            dt,shape=t.get_dtype(),t.get_shape()
            elements=math.prod(shape)
            tensors[k]=dict(dtype=dt,shape=shape)
            if k.endswith('qindices_u4'): total+=2*elements
            elif k.endswith('qweight_i8') or dt=='BF16': total+=elements
            sizes[dt]=sizes.get(dt,0)+elements*(1 if dt in ['U8','I8'] else 2)
        check(tuple(ck.get_tensor('lut4.levels').tolist())==normal_levels(),'codebook')
    check(sum(sizes.values())==weights['payload_bytes'],'payload')
    check(len([k for k in tensors if k.endswith('qindices_u4')])+len(weights['recipe']['w8'])==343,'inventory')
    manifest=dict(source='google/gemma-4-E4B-it',revision=weights['recipe']['base_revision'],
        source_sha256=receipt['source_sha256']['model.safetensors'],model_sha256=weights['sha256'],model_bytes=weights['file_bytes'],
        loader_sha256=receipt['loader_sha256'],config_sha256=weights['config_sha256'],payload_by_dtype=sizes,
        recipe=weights['recipe'],text_parameters=total,bits_per_parameter=8*weights['file_bytes']/total,
        scope='Active text parameters only. Tied head counted once. Excludes audio, vision, dormant shared attention K/V and k_norm.',
        layout='Two codes per byte, low nibble first. FP16 group scales, group width 64. LUT values times scales rounded to FP16. Transform signs are 2*torch.randint(0,2,(K,),generator=torch.Generator().manual_seed(seed))-1. Six unnormalised butterfly stages followed by division by eight. Protected projections use symmetric signed W8 with max-abs/127 per group. Both embedding tables retain the row W8 encoding from IH-4.',
        codebook=normal_levels(),selection=read('protocol_v3.json')['protection'],tensors=tensors)
    save('quant_manifest.json',manifest)
    for name in ['LICENSE','NOTICE_UPSTREAM_LICENSE.txt','tokenizer_config.json','generation_config.json']:
        shutil.copyfile(v2/name,root/name)
    (root/'NOTICE').write_text(
        'Gemma 4 E4B IT, SphereMap v3 LUT4\n\n'
        'Derived from Google\'s google/gemma-4-E4B-it under the Apache License 2.0.\n'
        f'https://huggingface.co/google/gemma-4-E4B-it/tree/{manifest["revision"]}\n'
        'See LICENSE for the licence text.\n\n'
        'This text-only derivative omits the vision and audio components and unused\n'
        'attention tensors. It uses four-bit lookup tables and selected eight-bit\n'
        'projections. The eight-bit embedding tables come from SphereMap v2 IH-4.\n'
        'NOTICE_UPSTREAM_LICENSE.txt preserves the notice from that distribution.\n'
        'Use gemma4_lut4.load_packed to load this checkpoint.\n')
    # Escape literal vocabulary punctuation without changing any tokenizer value.
    (root/'tokenizer.json').write_text((v2/'tokenizer.json').read_text().replace(chr(8212),r'\u2014'))
    check(read(root/'tokenizer.json')==read(v2/'tokenizer.json'),'tokenizer values')
    (root/'chat_template.jinja').write_text((v2/'chat_template.jinja').read_text().replace('state '+chr(8212)+' O(1)','state. O(1)'))
    shutil.copyfile(folder/'config.json',root/'config.json')
    for name in ['gemma4_lut4.py','quant_manifest.json','eval_nvml_receipt.json']:
        shutil.copyfile(name,root/name)
    os.link(folder/'model.safetensors',root/'model.safetensors')
    (root/'model.safetensors').chmod(0o644)
    print('Ready for staged smoke',win,total,manifest['bits_per_parameter'])
if __name__=='__main__': prepare(collect())
