"""Reuse the two descriptor pyramids for individual and joint view decisions."""
import torch
if __package__:
    from .packing import quantize as six
    from .adaptive_cache import quantize as four
else:
    from packing import quantize as six
    from adaptive_cache import quantize as four


def vectors(encoder,pics,channels,enabled,capture=None,joint=False,spare=None):
    names=encoder.streams
    blend=encoder.recipe['view_weights']
    fused={}
    by_view=[]
    spare_values=None
    for ix,(pic,w) in enumerate(zip(pics,blend)):
        if ix==0 and capture is not None:
            if __package__: from .localize import features_and_maps
            else: from localize import features_and_maps
            v,maps=features_and_maps(encoder.op,pic,names)
            capture.extend(maps)
        elif encoder.op:
            if spare is not None and spare_values is None and pic.shape==spare.shape:
                both=encoder.op.features(torch.cat([pic,spare],0),names)
                v={k:t[:len(pic)] for k,t in both.items()}
                spare_values={k:t[len(pic):] for k,t in both.items()}
            else:
                v=encoder.op.features(pic,names)
        else:
            v=dict(zip(['shape','color','region'],encoder.base.features(pic,cache=True)))
        by_view.append(v)
        for name in names:
            if name in fused:
                fused[name].add_(v[name].float(),alpha=w)
            else:
                fused[name]=w*v[name].float()
    if joint:
        chosen=[s for flag,s in zip(enabled,[fused,*by_view]) if flag]
        if spare is not None:
            if spare_values is None: spare_values=encoder.op.features(spare,names)
            chosen.append(spare_values)
        parts=[]
        for name in names:
            v=torch.cat([s[name].half() for s in chosen]).contiguous()
            parts.append(six(v) if encoder.recipe['bits'][name]==6 else four(v))
        return channels.apply(parts) if channels is not None else torch.cat(parts,1)
    out=[]
    for flag,stream in zip(enabled,[fused,*by_view]):
        if flag:
            parts=[]
            for name in names:
                x=stream[name].half().contiguous()
                parts.append(six(x) if encoder.recipe['bits'][name]==6 else four(x))
            out.append(channels.apply(parts) if channels is not None else torch.cat(parts,1))
        else:
            out.append(None)
    return out
