from pathlib import Path
p=Path('deliverable/src/loops.py')
x=p.read_text().replace('def benchmark(s,m,test,arm,report):','def benchmark(s,m,test,arm,report,device_gate=False):')
x=x.replace('graph=torch.cuda.CUDAGraph()','graph=torch.cuda.CUDAGraph(keep_graph=device_gate)')
x=x.replace('        dest=torch.empty(N,','''        if device_gate:
            import ctypes as ct
            import os
            lib=ct.CDLL(os.environ["NATIVE_LIB"])
            ext=lib.extend
            ext.argtypes=[ct.c_void_p]*4+[ct.c_float,ct.c_void_p]
            choice=torch.empty((),dtype=torch.int32,device="cuda")
            trace=torch.empty(N,dtype=torch.int32,device="cuda")
            rc=ext(gate.raw_cuda_graph(),yes.raw_cuda_graph(),no.raw_cuda_graph(),score.data_ptr(),THRESHOLD**2,choice.data_ptr())
            check(rc==0,("conditional node",rc))
            full.instantiate()
            gate.instantiate()
            for _ in range(5):
                full.replay()
                gate.replay()
        dest=torch.empty(N,''')
x=x.replace('for item,y in pairs:', 'for i,(item,y) in enumerate(pairs):').replace('                        else:\n                            gate.replay()', '''                        elif device_gate:
                            gate.replay()
                            trace[i].copy_(choice)
                        else:
                            gate.replay()''')
x=x.replace('                row.update(name=name','''                if device_gate and name=="adaptive":
                    passes=trace.tolist()
                row.update(name=name''')
p.write_text(x)
