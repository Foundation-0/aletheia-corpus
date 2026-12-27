"""Small CPU tests of the packing convention, scale rounding, and projection signs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import torch
from torch.nn import functional as F
import dory_lut4 as lut
from levels import normal_levels
from common import check

def main():
    torch.manual_seed(20261226)
    check(lut.GAUSSIAN==normal_levels(),'optimal levels')
    h=torch.ones(1,1)
    for _ in range(6):
        h=torch.kron(h,torch.tensor([[1.,1.],[1.,-1.]]))
    h=h/8
    check(torch.equal(h@h,torch.eye(64)),'involution')
    x=torch.randn(1,2,256)
    for dtype in (torch.bfloat16,torch.float32,torch.float16):
        for bits in (4,8):
            d=lut.diagonal(256,20261227,'cpu') if bits==4 else None
            scale=torch.rand(16,4).half()
            levels=torch.tensor(lut.GAUSSIAN,dtype=torch.float16)
            if bits==4:
                indices=torch.arange(4096).view(16,256)%16
                data=(indices[:,::2]|(indices[:,1::2]<<4)).byte()
                raw=levels[indices].float()
            else:
                data=torch.randint(-127,128,(16,256),dtype=torch.int8)
                raw=data.float()
            w=(raw*scale.float().repeat_interleave(64,1)).half().float()
            if bits==4:
                w=(w.reshape(-1,64)@h).view_as(w)*d
            module=lut.PackedLinear(data,scale,d,levels,dtype)
            torch.testing.assert_close(module.rows(0,len(data),dtype),w.to(dtype),rtol=0,atol=0)
            torch.testing.assert_close(module(x.to(dtype)),F.linear(x.to(dtype),w.to(dtype)),rtol=0,atol=0)
            if bits==8:
                embed=lut.PackedEmbedding(data,scale,d,levels,dtype)
                ids=torch.tensor([[0,5,5,8,15]])
                torch.testing.assert_close(embed(ids),w[ids].to(dtype),atol=0,rtol=0)
            print(dtype,bits,'CPU exact')
if __name__=='__main__': main()
