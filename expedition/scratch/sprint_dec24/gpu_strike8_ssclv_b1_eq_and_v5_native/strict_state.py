from pathlib import Path
p=Path("deliverable/src/ssclv.py")
s=Path("temporary/first.py").read_text()
s=s.replace("with chunked(net, ops, cache, width, hist):", "with chunked(net, ops, cache, width, hist, mode=='scalar'):")
s=s.replace('def chunked(net, ops, cache, width, hist):','def chunked(net, ops, cache, width, hist, scalar):')
s=s.replace('    runtime.PackedLinear.forward = packed','''    # Keep the exact scalar execution shapes for reductions and nonlinearities.
    norm_type=type(net.norm_f)
    norm=norm_type.forward
    update_type=type(net.state_update)
    update=update_type.forward
    def row_norm(layer,x):
        if x.ndim==3 and x.shape[1]==width:
            return torch.cat([norm(layer,t) for t in x.split(1,dim=1)],1)
        return norm(layer,x)

    def row_update(layer,*xs):
        return torch.cat([update(layer,*items) for items in zip(*(x.split(1,1) for x in xs))],1)

    def row_delta(layer,x,*,slot,**kw):
        # Project all positions together. Run the original cache code on one row
        # at a time, then batch the output projection across all rows.
        names=("z_proj","v_proj","k_proj","q_proj","b_proj","a_proj")
        mapped=[getattr(layer,k) for k in names]
        projections=[proj(x) for proj in mapped]
        result=[]
        try:
            layer.out_proj.forward=lambda t:t
            for i,t in enumerate(x.split(1,dim=1)):
                for proj,values in zip(mapped,projections):
                    proj.forward=lambda unused,value=values[:,i:i+1]:value
                z=saved(layer,t,slot=slot,**kw)
                result.append(z)
                hist[0,slot][i+1].copy_(cache.conv_states[slot])
                hist[1,slot][i+1].copy_(cache.recurrent_states[slot])
        finally:
            for proj in [*mapped,layer.out_proj]:
                del proj.forward
        return layer.out_proj(torch.cat(result,1))

    runtime.PackedLinear.forward = packed''')
s=s.replace('''    delta_type.forward = delta
    ops.causal_conv1d_step = ring
    ops.gdp_recurrence = sequential''','''    if scalar:
        norm_type.forward=row_norm
        update_type.forward=row_update
        delta_type.forward=row_delta
    else:
        delta_type.forward = delta
        ops.causal_conv1d_step = ring
        ops.gdp_recurrence = sequential''')
s=s.replace('        delta_type.forward = saved','        delta_type.forward = saved\n        norm_type.forward=norm\n        update_type.forward=update')
s=s.replace('            def restore():\n                pos.copy_(start)','''            def restore():
                pos.copy_(start)
                if mode=="scalar":
                    ids=start+torch.arange(width,device="cuda")
                    for store in (cache.key_cache,cache.value_cache):
                        for k,t in store.items():
                            if not early(k):
                                t.index_fill_(2,ids,0)''')
s=s.replace('                pos.copy_(start + cursor)','''                pos.copy_(start + cursor)
                if mode=="scalar":
                    future=(cache.axis>=pos).view(1,1,-1,1)
                    for store in (cache.key_cache,cache.value_cache):
                        for t in store.values():
                            t.masked_fill_(future,0)''')
p.write_text(s)
