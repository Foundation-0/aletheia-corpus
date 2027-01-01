"""Aspect-preserving views and histogram-based foreground crop selection."""
import numpy as np
from PIL import Image
if __package__:
    from .pixels import SHAPES,_BOUNDARIES
else:
    from pixels import SHAPES,_BOUNDARIES

def salient_position(im,scale):
    # Histogram backprojection against the image border, plus local edge contrast.
    v=np.asarray(im.resize((32,32),Image.Resampling.BILINEAR)).astype(np.int32)
    code=((v[:,:,0]//32)*64 + (v[:,:,1]//32)*8 + v[:,:,2]//32)
    rim=np.ones((32,32),bool)
    rim[4:-4,4:-4]=False
    all_hist=np.bincount(code.ravel(),minlength=512)
    bg_hist=np.bincount(code[rim],minlength=512)
    contrast=np.log1p(all_hist[code]/(1.5+bg_hist[code]))
    edge=np.abs(v[2:,1:-1]-v[:-2,1:-1]).mean(2)+np.abs(v[1:-1,2:]-v[1:-1,:-2]).mean(2)
    contrast[1:-1,1:-1]+=.35*np.log1p(edge/15)
    gy,gx=np.mgrid[:32,:32]
    contrast*=1.-.22*((gx-15.5)**2+(gy-15.5)**2)/256
    ii=np.pad(contrast,((1,0),(1,0))).cumsum(0).cumsum(1)
    side=max(1,min(31,round(32*scale)))
    sums=ii[side:,side:]-ii[:-side,side:]-ii[side:,:-side]+ii[:-side,:-side]
    y,x=np.unravel_index(np.argmax(sums),sums.shape)
    return x/(32-side),y/(32-side)


def scaled_shape(bucket,factor):
    h,w=SHAPES[bucket]
    return max(16,round(h*factor/16)*16),max(16,round(w*factor/16)*16)


def photo_views(rgb,views,factor=1.0):
    h,w=rgb.shape[:2]
    bucket=int(np.searchsorted(_BOUNDARIES,w/h))
    hh,ww=scaled_shape(bucket,factor)
    im=Image.fromarray(rgb)
    all_views=[]
    for scale,px,py in views:
        view=im
        if scale<1:
            if px<0:
                px,py=salient_position(im,scale)
            cw,ch=max(1,round(w*scale)),max(1,round(h*scale))
            left,top=round((w-cw)*px),round((h-ch)*py)
            view=im.crop((left,top,left+cw,top+ch))
        view=view.resize((ww,hh),Image.Resampling.BILINEAR,reducing_gap=2)
        all_views.append(np.asarray(view))
    return bucket,np.stack(all_views)


