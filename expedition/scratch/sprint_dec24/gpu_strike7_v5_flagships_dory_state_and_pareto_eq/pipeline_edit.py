from pathlib import Path
p=Path('deliverable/src/loops.py')
x=p.read_text().replace('device_gate','pipelined').replace('keep_graph=pipelined','')
i=x.index('        if arm=="B":\n            gate=')
j=x.index('        dest=torch.empty(N',i)
x=x[:i]+'''        if arm=="B":
            gate=graph(begin)
            yes=graph(lambda:finish(0))
            no=graph(lambda:finish(2))
        if pipelined:
            # Keep both sets of captured addresses alive up to the last replay.
            slots=[]
            for slot in range(2):
                if slot:
                    inputs=tuple(a.clone() for a in inputs)
                    stage=stage.clone()
                    score=score.clone()
                    gate=graph(begin)
                    yes=graph(lambda:finish(0))
                    no=graph(lambda:finish(2))
                host=torch.empty((),pin_memory=True)
                event=torch.cuda.Event()
                slots.append((gate,yes,no,score,host,event,inputs,stage))

            def start(i):
                gate,_,_,device,host,event,_,_=slots[i%2]
                x.copy_(pairs[i][0])
                gate.replay()
                host.copy_(device,non_blocking=True)
                event.record(stream)

            def drain(i):
                _,yes,no,_,host,event,_,_=slots[i%2]
                event.synchronize()
                take=host.item()<THRESHOLD**2
                (yes if take else no).replay()
                pairs[i][1].copy_(out)
                return 2 if take else 4
'''+x[j:]
x=x.replace('                    for i,(item,y) in enumerate(pairs):','''                    if pipelined and name=="adaptive":
                        start(0)
                        for i in range(1,N):
                            start(i)
                            passes.append(drain(i-1))
                        passes.append(drain(N-1))
                        return
                    for item,y in pairs:''')
i=x.index('                        elif pipelined:')
j=x.index('                        else:',i)
x=x[:i]+x[j:]
x=x.replace('                if pipelined and name=="adaptive":\n                    passes=trace.tolist()\n','')
p.write_text(x)
p=Path('deliverable/src/replay.py')
x=p.read_text().replace('def device():','def pipeline():').replace('rows+=device()','rows+=pipeline()').replace('device-', 'pipeline-').replace('Device dispatch','Two independent queries in flight')
p.write_text(x)
