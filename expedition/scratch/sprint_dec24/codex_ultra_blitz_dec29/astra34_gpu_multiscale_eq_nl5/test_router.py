"""CPU tests of pooling, clause truncation, context isolation and role constraints."""
import os
os.environ['CUDA_VISIBLE_DEVICES']=''
import sys
from pathlib import Path
import unittest
import json

sys.path.insert(0,str(Path(__file__).resolve().parent))

import numpy as np
import torch
from inference import layout
from router import Router,MODES,detrend

torch.set_num_threads(1)


class Checks(unittest.TestCase):
    def test_scope(self):
        def words(text):
            x=np.frombuffer(text,'u1').reshape(1,-1)
            a,b,start,width=layout(x)
            return [[text[i:i+n] for i,n in zip(ii,nn) if n] for ii,nn in zip(start,width)]
        self.assertEqual(words(b'A Bob!XY\nFoo?Bar.Baz'),[[b'A',b'Bob'],[b'XY'],[b'Foo'],[b'Bar']])
        letters=[bytes([i]) for i in range(65,91)]
        self.assertEqual(words(b' '.join(letters)+b'!'),[letters[-24:]])
        self.assertEqual(words(b'Bob '+b' '*90+b'Z.'),[[b'Bob',b'Z']])
        self.assertEqual(words(b'Bob '+b' '*91+b'Z.'),[[b'Z']])
        self.assertEqual(words(b'...\n'),[[],[],[],[]])

    def test_counts(self):
        p=json.loads(Path('PREREGISTRATION.json').read_bytes())
        for mode in MODES:
            r=Router(mode)
            self.assertEqual(sum(x.numel() for x in r.parameters()),p['router']['counts'][mode])

    def test_detrend(self):
        x=torch.arange(40,dtype=torch.float32).view(1,10,4)
        ref=torch.stack([x[0,t]-x[0,max(t-7,0):t+1].sum(0)/8 for t in range(10)])
        torch.testing.assert_close(detrend(x)[0],ref,rtol=0,atol=0)

    def test_context(self):
        torch.manual_seed(32)
        z=torch.randn(2,9,24)
        z[1]=z[0]
        z[1,4]*=-1
        for mode in MODES:
            r=Router(mode).eval()
            y=r.tag(z)
            other=r.tag(z.flip(0))
            changed=(y[0]!=other[0]).any(-1).nonzero().flatten().tolist()
            self.assertEqual(changed,list(range(4-r.radius,5+r.radius)))
            padded=torch.nn.functional.pad(z,(0,0,3,4))
            torch.testing.assert_close(r.tag(padded)[:,3:12],y)
            v=torch.randn(3,256)
            if mode not in ('bare','combined'):
                torch.testing.assert_close(r.project(None,v),r.project(torch.full_like(v,torch.nan),v))
            if mode!='window':
                torch.testing.assert_close(r.norm(z).norm(dim=-1),torch.ones(2,9))
        r=Router('nl5')
        c=r.context(z)
        torch.testing.assert_close(c[...,48:72],z)

    def test_roles(self):
        r=Router('nl5')
        z=torch.zeros(3,3,6)
        z[:,:,1]=2
        z[0,0,2]=1
        z[1,1,2]=1
        tags,_=r.decide(z,torch.tensor([[4,5,0]]*3),torch.tensor([46]*3))
        self.assertEqual(tags.tolist(),[[2,1,0],[1,2,0],[0,0,0]])


if __name__=='__main__':
    unittest.main()
