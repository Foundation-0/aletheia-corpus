from engine47 import *
@torch.no_grad()
def run(stage,board,label):
    m=stage.split('0')[0];enc=Encoder(m,label)
    for seed in SEEDS:
        z=load_heads(m,seed)
        for part in ['id','ood']:
            root=f'raw/{m}{seed}.{part}'
            rows=list(samples(seed,part))
            ss=[r[-1] for r in rows]
            x,px,ws,lens=enc.features(ss,m=='smol')
            dump(root+'.json',dict(inputs=sha(json.dumps(rows).encode()),lens=lens))
            if m=='smol':
                net=Pointer().cuda().eval()
                net.load_state_dict(z['ptr'])
                net(px).cpu().numpy().astype('<f4').tofile(root+'.ptr')
                check(all(len(row)==len(re.findall('[a-zA-Z]+',s)) for row,s in zip(ws,ss)),'word mapping')
            log=[predict_all(z[j],x[j//2]).cpu().numpy() for j in range(4)]
            np.stack(log).astype('<f4').tofile(root+'.logits')
            print(seed,part,len(rows),max(lens))
            del x,px
        del z
    enc.finish()
