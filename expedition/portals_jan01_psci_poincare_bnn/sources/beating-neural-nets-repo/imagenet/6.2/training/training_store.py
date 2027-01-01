"""Read matched cache partitions without concatenating on-disk data sets."""
import hashlib
import json
import os
from pathlib import Path
import numpy as np
import torch
from dataio import index
from packed_npy import PackedNpy
from extract import feature_id,paths,subset
from choice.packing import unpack

BASE=['shape','color','region']
EXTRA=['parts','cov','match']
settings={'streams':BASE}
reduction_path=None
reducers={}


def configure(layout=None,reduction=None):
    global settings,reduction_path
    settings=json.loads(Path(layout).read_text()) if layout else {'streams':BASE}
    reduction_path=reduction
    reducers.clear()


class PackedRows:
    def __init__(self,part,rank):
        rows=np.array_split(subset(part),2)[rank]
        self.labels=index()['y'][rows].astype(np.int64)
        self.n=len(rows)
        rowhash=hashlib.sha256(rows.tobytes()).hexdigest()
        entries={}
        if settings.get('cache')=='fusion':
            import fusion_cache
            recipe=json.loads(Path(settings['recipe']).read_text())
            recipe['streams']=settings['streams']
            sig=fusion_cache.signature(recipe)
            for name in settings['streams']:
                rec=fusion_cache.record(recipe,name,rows,sig)
                f,m=fusion_cache.paths(part,rank,name)
                assert json.loads(m.read_text())==rec,(name,part,rank)
                data=PackedNpy(f)
                width=fusion_cache.row_bytes(name,rec['bits'])
                assert data.shape==(self.n,width)
                entries[name]=(data,0,width,6 if rec['bits']==6 else 'adaptive',rec['dim'])
        else:
            groups=[(BASE,paths(part,rank),6,feature_id)]
            if set(EXTRA).intersection(settings['streams']):
                from parts_cache import names,part_meta
                groups.append((EXTRA,names(part,rank),4,part_meta))
            for kinds,files,bits,identifier in groups:
                if not set(kinds).intersection(settings['streams']):
                    continue
                f,m=files
                rec=json.loads(m.read_text())
                assert rec['n']==self.n and rec['rows_sha256']==rowhash and rec['files']==identifier()
                data=PackedNpy(f)
                offset=0
                for k,d in zip(kinds,rec['dims']):
                    width=d*bits//8
                    entries[k]=(data,offset,offset+width,bits,d)
                    offset+=width
                assert data.shape==(self.n,offset)
        self.entries=[entries[name] for name in settings['streams']]
        self.positions=None
        role=os.environ.get('IM20_STACK_SPLIT')
        if role and part in ['fit','dev','extra']:
            assert role in ['basis','holdout']
            gen=np.random.default_rng(np.random.SeedSequence([0,rank,['fit','dev','extra'].index(part),731]))
            mask=gen.random(self.n)<.24
            self.positions=np.flatnonzero(mask if role=='holdout' else ~mask)
            self.labels=self.labels[self.positions]
            self.n=len(self.positions)
        self.dims=[entry[-1] for entry in self.entries]
        self.out_dim=sum(self.dims)
        if settings.get('ranks'):
            from choice.channels import WIDTHS
            self.out_dim=sum(WIDTHS[name][0]*settings['ranks'][name] for name in settings['streams'])
        if reduction_path:
            with np.load(reduction_path) as z:
                plan=json.loads(str(z['plan']))
            assert [v['name'] for v in plan]==settings['streams']
            self.out_dim=sum(v['k']*(v['rank'] or sum(v['widths'])) for v in plan)

    def __len__(self):
        return self.n

    def tensor(self,lo,hi,device):
        feats=[]
        rows=slice(lo,hi) if self.positions is None else self.positions[lo:hi]
        for data,start,end,bits,d in self.entries:
            block=torch.from_numpy(data.read(rows,start,end)).to(device)
            if bits=='adaptive':
                from choice.adaptive_cache import unpack as adaptive_unpack
                feats.append(adaptive_unpack(block,d))
            elif bits==6:
                feats.append(unpack(block))
            else:
                from choice.fourbit import convert
                feats.append(convert(block,1))
        if settings.get('ranks'):
            from choice.channels import ChannelMap
            if device not in reducers:
                path=os.environ.get('IM20_AXES_PATH',settings['axes'])
                reducers[device]=ChannelMap(path,settings['streams'],settings['ranks'],device)
            return reducers[device].apply(feats)
        if reduction_path:
            if device not in reducers:
                from choice.reduction import Reduction
                reducers[device]=Reduction(reduction_path,device,training=True)
            return reducers[device](feats)
        return torch.cat(feats,1)


def save_diagonal_blocks(G,file,dims):
    from choice.reduction import layout_for
    result={}
    offset=0
    for stream,d in zip(settings['streams'],dims):
        k,widths=layout_for(stream,d)
        if k>1:
            perm=[]
            pos=offset
            for w in widths:
                perm.append(torch.arange(pos,pos+k*w,device=G.device).reshape(k,w))
                pos+=k*w
            ix=torch.cat(perm,1)
            # G stores full diagonal tiles and the lower off-diagonal tiles.
            a,b=ix[:,:,None],ix[:,None,:]
            blocks=G[torch.maximum(a,b),torch.minimum(a,b)]
            result[stream]=blocks.cpu().numpy()
        offset+=d
    np.savez(file,**result)
