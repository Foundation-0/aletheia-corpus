"""Static short decode experiment for Qwen. Replay compared to eager static logits."""
import time,torch

def bench(m,p,ev,s,tel):
    from transformers import StaticCache
    prompt=p['benchmark_ids']
    length=len(prompt)
    slots=torch.arange(length+128,device='cuda')
    cache=StaticCache(config=m.config,max_cache_len=len(slots))
    ids=torch.tensor([prompt],device='cuda')
    def forward(x,pos):
        mask=(slots[None,:]<=pos.view(-1,1))[None,None]
        h=m.model(input_ids=x,position_ids=pos,use_cache=True,cache=cache,
            attention_mask={'full_attention':mask,'linear_attention':None}).last_hidden_state
        return m.lm_head(h[:,-1,:])[0]
    first=int(ev.checked(forward(ids,slots[:length][None])).argmax())
    x=ids[:,-1:].clone()
    pos=slots[length:length+1].view(1,1).clone()
    snapshots=[]
    for layer in cache.layers:
        for name in ('conv_states','recurrent_states','keys','values','cumulative_length'):
            items=getattr(layer,name,None)
            if isinstance(items,dict): items=list(items.values())
            if torch.is_tensor(items): items=[items]
            for z in items or []:
                if torch.is_tensor(z): snapshots.append((z,z.clone()))
    def restore():
        for dst,src in snapshots: dst.copy_(src)
    expected=[]
    t=first
    for i in range(128):
        logits=ev.checked(forward(x.fill_(t),pos.fill_(i+length)))
        expected.append(logits.cpu())
        t=int(logits.argmax())
    restore()
    st=torch.cuda.Stream()
    st.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(st):
        forward(x.fill_(first),pos.fill_(length))
    torch.cuda.current_stream().wait_stream(st)
    restore()
    graph=torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph,stream=st):
        y=forward(x,pos)
    restore()
    def replay(t,i):
        x.fill_(t)
        pos.fill_(i+length)
        graph.replay()
        return int(ev.checked(y).argmax())
    t=first
    for i,ref in enumerate(expected):
        t=replay(t,i)
        if not torch.equal(y.cpu(),ref): raise RuntimeError(f'Qwen graph mismatch {i}')
    restore()
    del expected
    torch.cuda.empty_cache()
    t=first
    tokens=[]
    torch.cuda.synchronize()
    start=time.monotonic()
    for i in range(128):
        t=replay(t,i)
        tokens.append(t)
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    tr=tuple(s.samples)
    tr=tr[max(i for i,x in enumerate(tr) if x.t<=start):next(i for i,x in enumerate(tr) if x.t>=end)+1]
    rep=tel.energy(tr,start,end,len(tokens),s.source)
    rep.update(window='128 static graph after first output',start=start,end=end,trace=tr,ids=tokens,tok_s=128/(end-start),peak_mib=max(x.memory_mib for x in tr),exact_logits=128)
    print('static graph',rep['tok_s'],rep['peak_mib'],rep['nvml_avg_power_w'])
    return rep
