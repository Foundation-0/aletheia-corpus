p="deliverable/src/ssclv.py"
s=open(p).read()
s=s.replace('            def verify():\n                with chunked(net, ops, cache, width, hist, mode == "scalar"):','            def verify(scalar=mode=="scalar"):\n                with chunked(net, ops, cache, width, hist, scalar):')
s=s.replace('            if calibration:\n','''            if mode=="scalar" and name=="p3g3":
                # Compare the restored state to a fresh reference after every
                # commit. The shadow run never supplies data to timed decoding.
                def tensors():
                    for field in ("conv_states","recurrent_states","key_cache","value_cache"):
                        for k,t in sorted(getattr(cache,field).items()):
                            yield field+"."+str(k),t
                def audit(verifier):
                    reset(prompts[0])
                    used=0
                    cuts=[]
                    while used+width<=128:
                        pre.replay()
                        for _ in range(gamma):
                            draft.replay()
                        bonus.replay()
                        rollback.replay()
                        verifier.replay()
                        p,v=proposed.tolist(),verified.tolist()
                        size=next((i+1 for i in range(gamma) if p[i]!=v[i]),width)
                        cursor.fill_(size)
                        commit_graph.replay()
                        used+=size
                        cuts.append((size,fingerprint_prefix(cache,32+used)))
                    for _ in range(128-used):
                        full.replay()
                    actual={k:t.clone() for k,t in tensors()}
                    reset(prompts[0])
                    parity=[]
                    total=0
                    for size,sha in cuts:
                        for _ in range(size):
                            full.replay()
                        total+=size
                        parity.append(sha==fingerprint_prefix(cache,32+total))
                    for _ in range(128-used):
                        full.replay()
                    diff={}
                    for k,t in tensors():
                        z=actual[k]
                        if not torch.equal(t.view(torch.uint8),z.view(torch.uint8)):
                            diff[k]=[int((t!=z).sum()),(t.float()-z.float()).abs().max().item()]
                    s.tokens+=256
                    return dict(parity=parity,diff=diff)
                vector=graph(lambda:verify(False))
                report["audit"]={"vector":audit(vector),"scalar":audit(late)}
                print("state differences",[(k,len(v["diff"]),sum(v["parity"])) for k,v in report["audit"].items()],flush=True)
                del vector
                save(path,report)

            if calibration:
''')
open(p,'w').write(s)
