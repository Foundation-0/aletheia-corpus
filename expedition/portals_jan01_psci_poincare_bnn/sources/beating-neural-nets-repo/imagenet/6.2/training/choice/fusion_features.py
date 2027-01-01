"""A fixed weighted image kernel over full-frame and localized multiscale views."""
import torch
from pathlib import Path
if __package__:
    from .encoding import Encoder
    from .fast_geometry import SpatialGeometry
    from .views import photo_views,scaled_shape
    from .pixels import SHAPES
    from .packing import quantize as six
    from .adaptive_cache import quantize as four
    from .opponent import OpponentEncoder
else:
    from encoding import Encoder
    from fast_geometry import SpatialGeometry
    from views import photo_views,scaled_shape
    from pixels import SHAPES
    from packing import quantize as six
    from adaptive_cache import quantize as four
    from opponent import OpponentEncoder


def render(rgb,recipe):
    result=[]
    bucket=None
    for view,res in zip(recipe['views'],recipe['resolutions']):
        b,pic=photo_views(rgb,[view],res)
        if bucket is None: bucket=b
        assert b==bucket
        result.append(pic[0])
    return bucket,tuple(result)


class FusionEncoder:
    def __init__(self,path,recipe,device='cuda'):
        self.recipe=recipe
        self.streams=recipe['streams']
        self.base=Encoder(path,device)
        shapes={scaled_shape(b,r) for b in range(len(SHAPES)) for r in recipe['resolutions']}
        self.base.cache=SpatialGeometry(device,shapes)
        self.op=OpponentEncoder(self.base,path,device) if set(self.streams)&{'opponent','opregion'} else None

    def values(self,pics):
        fused={}
        for pic,w in zip(pics,self.recipe['view_weights']):
            if self.op:
                v=self.op.features(pic,self.streams)
            else:
                v=dict(zip(['shape','color','region'],self.base.features(pic,cache=True)))
            for name in self.streams:
                if name in fused:
                    fused[name].add_(v[name].float(),alpha=w)
                else:
                    fused[name]=v[name].float()*w
        return [fused[name].half().contiguous() for name in self.streams]

    def vector(self,pics):
        values=self.values(pics)
        xs=[(six(x) if self.recipe['bits'][name]==6 else four(x)) for name,x in zip(self.streams,values)]
        return torch.cat(xs,1)
