from pathlib import Path
p=Path('scratch/lpi206_ml_campaign/scripts/probe_w17a_value27_brake_peel9.py')
s=p.read_text()
s=s.replace('        x = y+torch.cat([net.mlp(b) for b in y.split(1536)])\n        if i == peak:', '        if i == net.L-1:\n            final_y = y[end].clone()\n        x = y+torch.cat([net.mlp(b) for b in y.split(1536)])\n        if i == peak:')
s=s.replace('return h,cache,pos[end],x[end]', 'return h,cache,pos[end],x[end],final_y')
s=s.replace('h,cache,length,native_final = native_cache(net,rows,peak)', 'h,cache,length,native_final,native_y = native_cache(net,rows,peak)')
needle='        ix,src,tgt,_ = swaps = p.swaps(w14.S)\n'
insert='''        # The reference mean is over the 142 original D/W prompts; report each panel separately.
        ni = torch.from_numpy(np.r_[lookup['D'],lookup['W']])
        y0 = native_y[ni]
        net.layer(net.L-1)
        z0 = net.norm(y0,net.get(net.prefix+'post_attention_layernorm.weight').float())
        g0,v0 = F.silu(net.linear(z0,'gate','')),net.linear(z0,'up','')
        down0 = net.get(net.prefix+'mlp.down_proj.weight').float()
        word0,digit0 = torch.tensor(data['word']),torch.tensor(data['answer'])
        static0 = F.linear((net.head[word0].mean(0)-net.head[digit0].mean(0))[None],down0.T)[0].abs()
        top64 = torch.argsort(static0,descending=True,stable=True)[:64]
        gz = (g0*v0).clone()
        gz[:,top64] = 0
        clean_states = dict(native=native_final[ni],zero_mlp=y0,
                            zero_static64=y0+F.linear(gz,down0),
                            mean_value=y0+F.linear(g0*v0.mean(0,keepdim=True),down0))
        clean_accuracy = {}
        for key,state in clean_states.items():
            top,_ = w14.patch_scores(net,state,data['answer']+audit['word'])
            clean_accuracy[key] = {}
            for j,kind in enumerate(('D','W')):
                codes = np.array(data['answer'] if kind == 'D' else data['word'])
                for panel_name,panel in w14.PANELS.items():
                    clean_accuracy[key][kind+'_'+panel_name] = dict(n=len(panel),correct=int((top[j*len(p.Y)+panel]==codes[p.Y[panel]]).sum()))
'''
if needle not in s: raise RuntimeError('insertion point missing')
s=s.replace(needle,insert+needle)
s=s.replace("return dict(path=data['path'],hashes=data['hashes'],peak=peak,n_swaps=len(ix),controls=summaries,E1=detail,", "return dict(path=data['path'],hashes=data['hashes'],peak=peak,n_swaps=len(ix),controls=summaries,E1=detail,clean_accuracy=clean_accuracy,")
s=s.replace("result=dict(script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),w14_sha256=EXPECTED,models={},limitations=['clean mean-value and zero-ablation experiments are not implemented'])", "result=dict(script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),w14_sha256=EXPECTED,models={})")
p.write_text(s)
s=p.read_text()
needle="            summaries[label]=row\n"
insert="""            if name in 'BI':
                prior = json.loads((ROOT/'w14a_results.json').read_text())['models'][name]['E1']['tests'][label]['h23']['1.0']['full']
                require(row['full']['top'] == prior['top'],('W14 replay',name,label))
                if label == 'D_ADD_to_W_SUB':
                    old = json.loads((ROOT/'w16a_results.json').read_text())['models'][name]['controls']
                    for here,there in [('full','full'),('value_27','freeze_value_27_full')]:
                        require(row[here]['top'] == old[there]['top'],('W16 replay',name,here))
"""
if needle not in s: raise RuntimeError('insertion point missing')
s=s.replace(needle,insert+needle)
p.write_text(s)
