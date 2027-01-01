"""Evaluate fixed global filters for both scales in a single batch."""
import torch
import torch.nn.functional as F
if __package__:
    from .spatial import Descriptor
else:
    from spatial import Descriptor


class BatchedDescriptor(Descriptor):
    def values(self,pics,weights):
        # Filtering always uses the same 96-by-96 canvas. All subsequent
        # histogram and Gabor operations can share a single launch per filter.
        resized=[F.interpolate(x.permute(0,3,1,2).float()/255.,size=(96,96),mode='bilinear',
                  align_corners=False,antialias=True).permute(0,2,3,1)*255. for x in pics]
        per=list(self.view(torch.cat(resized,0)).split([len(x) for x in pics],0))
        fused=sum(w*v.float() for v,w in zip(per,weights)).half()
        return [fused,*per]
