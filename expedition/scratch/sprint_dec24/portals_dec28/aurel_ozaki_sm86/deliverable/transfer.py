"""Add selected output-channel residuals to the four-bit reference decoder."""
import ctypes as c
import gc
import json
from pathlib import Path
import sys
import torch
from safetensors import safe_open

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bench import Meter, check
reference = Path(sys.argv[1])
sys.path.insert(0,str(reference/'src'))
import decoder as dec
from common import Args
from quant import Codec

dec.R = reference/'results'
root = Path(sys.argv[2])
correct = c.CDLL('./build/tail.so').correct
correct.argtypes = [c.c_void_p]*4+[c.c_int]*4+[c.c_void_p]


def select(w,q,mode):
    diff = w.float()-q
    score = (diff if mode=='tail' else w.float()).square().sum(1)
    ids = score.topk(len(w)//50).indices.sort().values
    return diff[ids].half(),ids.int()


def emit(**data):
    print(json.dumps(data,allow_nan=False),flush=True)


class Net(dec.Decoder):
    def __init__(self,arm):
        super().__init__(root,'adaptive' if arm in ('tail','norm') else arm)
        self.arm = arm
        self.extra = 0
        self.rows = {}
        if arm in ('tail','norm'):
            with safe_open(root/'model.safetensors',framework='pt',device='cpu') as f:
                for key,packet in self.w.items():
                    if key.endswith('_proj.weight'):
                        w = f.get_tensor(key).cuda().half()
                        pair = select(w,self.codec.unpack(*packet),arm)
                        self.extra += sum(map(dec.size,pair))
                        self.rows[key] = pair

    def proj(self,x,key):
        label = key+'.weight'
        if self.arm=='fp16':
            if key=='model.layers.12.mlp.down_proj' and not hasattr(self,'fixture'):
                self.fixture = x[0,:256].float().clone(),self.w[label].float()
            return super().proj(x,key)
        data,meta = self.w[label]
        n,k = data.shape[0],x.shape[-1]
        src = x.reshape(-1,k).contiguous()
        out = torch.empty((len(src),n),device='cuda')
        stream = torch.cuda.current_stream().cuda_stream
        for i in range(0,len(src),16):
            args = Args(*(v.data_ptr() for v in
                        (data,meta,src[i:],self.codec.sign(k),self.codec.tab,self.work,out[i:])),n,k)
            check(self.launch(args,min(16,len(src)-i),self.mode,stream))
        if label in self.rows:
            e,ids = self.rows[label]
            check(correct(src.data_ptr(),e.data_ptr(),ids.data_ptr(),out.data_ptr(),
                          len(src),n,k,len(ids),stream))
        if key+'.bias' in self.w:
            out.add_(self.w[key+'.bias'])
        return out.half().view(*x.shape[:-1],n)


def errors(kind,x,w):
    for mode in ('adaptive','nf4'):
        codec = Codec(mode)
        q = codec.unpack(*codec.pack(w.half()))
        top = w.abs().amax(1).topk(len(w)//50).indices
        for arm in ([mode,'norm','tail'] if mode=='adaptive' else [mode]):
            z = q.clone()
            if arm!=mode:
                e,idx = select(w.half(),z,arm)
                z[idx.long()] += e.float()
            t = x.double() @ w.double().T
            y = x.double() @ z.double().T
            emit(kind=kind,arm=arm,weight_l2=((z-w).norm()/w.norm()).item(),
                 output_l2=((y-t).norm()/t.norm()).item(),
                 top_l2=((y-t)[:,top].norm()/t[:,top].norm()).item())


def graph(net,ids,meter):
    # Fixed first token after a 127-token prefill. Replay the same cached position.
    cache = torch.zeros((28,2,1,2,192,128),device='cuda',dtype=torch.half)
    net.hidden(ids[:127][None],cache)
    token,pos = ids[127:128].view(1,1),ids.new_tensor([127])
    def step():
        return net.head(net.hidden(token,cache,pos)).argmax(-1)
    s = torch.cuda.Stream()
    s.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(s):
        for _ in range(3):
            y = step()
        g = torch.cuda.CUDAGraph()
        with torch.cuda.graph(g,stream=s):
            out = step()
        g.replay()
        torch.testing.assert_close(y,out)
        def repeat(n):
            for _ in range(n):
                g.replay()
        for trial in range(3):
            r = meter.time(repeat,0.8)
            emit(arm=net.arm,trial=trial,tok_j=r['count']/r['energy_j'],**r)
    torch.cuda.current_stream().wait_stream(s)


@torch.no_grad()
def main():
    torch.cuda.set_per_process_memory_fraction(.48)
    torch.set_float32_matmul_precision('highest')
    torch.manual_seed(7654)
    meter = Meter()
    ids = dec.corpus(root)
    for arm in ('fp16','adaptive','tail','norm','nf4'):
        net = Net(arm)
        h = dec.contexts(net,ids)
        if arm=='fp16':
            base = h
            fixture = net.fixture
        emit(arm=arm,extra=net.extra,**dec.quality(net,ids,base,h))
        if arm!='fp16':
            graph(net,ids,meter)
        del net,h
        gc.collect()
        torch.cuda.empty_cache()
    errors('real',*fixture)
    x = torch.randn_like(fixture[0])
    w = torch.randn_like(fixture[1])
    spikes = torch.rand_like(w)<0.002
    for kind in ('null','heavy'):
        a = w.clone()
        if kind=='heavy':
            a[spikes] *= 80
        a = (a*(0.02/a.square().mean().sqrt())).half().float()
        errors(kind,x,a)


if __name__=='__main__':
    main()
