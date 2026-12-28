from pathlib import Path
f=Path("src/bridge.py")
x=f.read_text()
def cut(a,b,s=""):
    global x
    i=x.index(a)
    x=x[:i]+s+x[x.index(b,i):]
x=x.replace("Dory model","backbone").replace("DORY_ROOT","HYBRID_ROOT").replace("import dory_lut4_v4 as runtime","import importlib\nruntime = importlib.import_module(os.environ['HYBRID_RUNTIME'])").replace("dory","hybrid")
cut('    return torch.cat(states','def fit', '''    base, state = states[0].cuda(), states[3].cuda()
    c = net.loop_conditions(4)[3]
    u = state + base
    z = seam.entry(u, base, c)
    for layer in net.layers[14:38]:
        if layer.layer_type != "mlp":
            z = layer(z, cond=c, loop_idx=3, num_loops=4)
    short = original(state, net.state_update(state, z, u), c, 3)
    return torch.cat([*states, short.cpu()], dim=0).float(), h[0].cpu()


''')
cut("    fits = {}", "def predict",'''    v = basis[:256].contiguous()
    left = vt.T @ ((d / (d.square() + lam))[:, None] * (projected @ v.T))
    return tuple(z.float().contiguous().cuda() for z in (a,b,left,v)), lam.item()


''')
x=x.replace('weights[0](z) if len(weights) == 1 else ', '').replace('states[3].cuda().bfloat16()', 'states[5 if key=="short" else 3].cuda().bfloat16()')
x=x.replace('def live(s, m, fit, thresholds','def live(s, m, fits, thresholds').replace('    # One fixed-capacity','    fit = fits["256"]\n    # One fixed-capacity')
x=x.replace('        def round_k(state, base, k):','''        # Reuse pass three's projected writes with pass four's own accumulator.
        ops = sys.modules[type(net).__module__]
        recur = ops.gdp_recurrence
        writes = {}
        def round_k(state, base, k, short=False, record=False):''')
x=x.replace('                x = layer(\n                    x,','''                if short and layer.layer_type == "mlp":
                    continue
                def tapped(*args, **kw):
                    slot = layer.layer_idx + 156
                    if slot not in writes:
                        writes[slot] = [torch.empty_like(a) for a in args]
                    for buf, a in zip(writes[slot], args):
                        buf.copy_(a)
                    return recur(*args, **kw)
                if record:
                    ops.gdp_recurrence = tapped
                x = layer(
                    x,''').replace('            return net.loop_seam.exit','                ops.gdp_recurrence = recur\n            return net.loop_seam.exit')
x=x.replace("def first():","def first(record=False):").replace("round_k(h2, x, 2)","round_k(h2, x, 2, record=record)").replace("x, h2, h = first()","x, h2, h = first(True)")
cut("        def skip():","        def snapshots",'''        def advance():
            copy_kv()
            for slot, args in writes.items():
                ring = cache.conv_states[slot]
                ring.copy_(torch.cat([ring[...,1:],cache.conv_states[slot-52][...,-1:]],-1))
                old = cache.recurrent_states[slot]
                _, updated = recur(*args, initial_state=old, output_final_state=True)
                old.copy_(updated)

        def transfer():
            advance()
            tok.copy_(logits.argmax().reshape(1, 1))
            pos.add_(1)

        def keep():
            for t,b in suffix:
                t.copy_(b)
            short = round_k(h3,base,3,True)
            commit(head(predict(fits["short"],short)))

''')
x=x.replace('full, early, late, bridge, trial, yes, no','full, early, late, trial, yes, no, keep_graph, transfer_graph').replace('fourth, skip, speculate, accept, reject','fourth, speculate, accept, reject, keep, transfer')
cut('            if name == "margin":','        runs = report', '''            trial.replay()
            take = score.item() > thresholds["margin"]
            (routes[name] if take else no).replay()
            return take

        check(len(writes)*2==len(last), "projected writes")
        routes = {"skip":yes, "keep":keep_graph, "transfer":transfer_graph}
        names = ["fixed", *routes]
        print(report["cache"], flush=True)
''')
cut('                if name in ("kv"', '                    else:\n                        late.replay()', '''                if name not in names:
                    early.replay()
                    take = i % 2 == 0
                    if take:
                        def selected():
                            for attr, tag in (("conv_states","ring"),("recurrent_states","delta"),("key_cache","kv"),("value_cache","kv")):
                                if tag in name or "all" in name:
                                    for key,t in getattr(cache,attr).items():
                                        if key>=156:
                                            yield t
                        saved = [(t,t.clone()) for t in selected()]
                        if name.startswith("short"):
                            short = round_k(h3,base,3,True)
                        elif name.startswith("transfer"):
                            advance()
                        elif name=="copy-kv":
                            copy_kv()
                        changed = [(t,t.clone()) for t,_ in saved]
                        for t,v in saved:
                            t.copy_(v)
                        round_k(h3, base, 3)
                        for t,v in changed:
                            t.copy_(v)
                        h = predict(fits["short"],short) if name=="short-read" else predict(fit,h3)
                        commit(head(h))
''')
# short-read must restore every slot before repair
x=x.replace('or "all" in name:', 'or "all" in name or name=="short-read":').replace('for t,v in changed:\n                            t.copy_(v)','for t,v in changed:\n                            if name!="short-read": t.copy_(v)')
x=x.replace('("kv", "dynamic", "both")','("copy-kv","freeze-ring-delta","short-ring","short-delta","short-kv","short-all","short-read","transfer-all")')
cut('    train = torch.cat(', '    report["validation"]', '''    train = torch.cat([capture(m.model, y)[0][3:6] for y in val[:2048].split(512)], 1).double()
    fits = {}
    for key,i in (("256",0),("short",2)):
        fits[key], report["lambda_"+key] = fit(train[i],train[1])
''')
x=x.replace('live(s, m, fits["256"],','live(s, m, fits,')
f.write_text(x)
