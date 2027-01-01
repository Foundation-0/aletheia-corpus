"""An additional photograph view sharing the fitted visual vocabulary and classifier."""
import torch
if __package__:
    from .pixels import SHAPES
    from .views import scaled_shape
    from .fast_geometry import SpatialGeometry
    from .packing import quantize as six
    from .adaptive_cache import quantize as four
else:
    from pixels import SHAPES
    from views import scaled_shape
    from fast_geometry import SpatialGeometry
    from packing import quantize as six
    from adaptive_cache import quantize as four


def geometry(encoder,resolutions,device):
    shapes={scaled_shape(b,r) for b in range(len(SHAPES)) for r in resolutions}
    encoder.base.cache=SpatialGeometry(device,shapes)


def vector(encoder,pic,channels):
    names=encoder.streams
    if encoder.op: raw=encoder.op.features(pic,names)
    else: raw=dict(zip(['shape','color','region'],encoder.base.features(pic,cache=True)))
    parts=[(six(raw[n].contiguous()) if encoder.recipe['bits'][n]==6 else four(raw[n].contiguous())) for n in names]
    return channels.apply(parts) if channels is not None else torch.cat(parts,1)
