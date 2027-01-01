"""Mirror-invariant spatial histograms of color, edges, texture and Gabor energy."""
import numpy as np
import torch
import torch.nn.functional as F
if __package__:
    from .adaptive_cache import quantize
else:
    from adaptive_cache import quantize

DIM=6272


def reflect_pool(x,side,perm=None):
    pooled=F.adaptive_avg_pool2d(x,(side,side))
    reflected=pooled.flip(3)
    if perm is not None: reflected=reflected[:,perm]
    a=pooled[:,:,:,:side//2]
    b=reflected[:,:,:,:side//2]
    t=torch.cat([(a+b)*.5,(a-b).abs()*.5],3).flatten(1)
    t=t.clamp_min(0).sqrt()
    return (t*(t.square().mean(1,keepdim=True)+1.e-6).rsqrt()).half()


class Descriptor:
    def __init__(self,device):
        gy,gx=np.mgrid[-5:6,-5:6].astype('f4')
        filters=[]
        for j in range(8):
            theta=np.pi*j/8
            xx=gx*np.cos(theta)+gy*np.sin(theta)
            yy=gy*np.cos(theta)-gx*np.sin(theta)
            env=np.exp(-.5*(xx*xx/4.2+yy*yy/6.5))
            for harmonic in [np.cos,np.sin]:
                a=env*harmonic(2*np.pi*xx/5.)
                a-=a.mean()
                filters.append(a/np.sqrt((a*a).sum()))
        self.filters=torch.from_numpy(np.stack(filters)[:,None]).to(device,dtype=torch.float16)
        self.gflip=torch.tensor((-np.arange(8))%8,device=device)
        self.hflip=torch.tensor((8-np.arange(16))%16,device=device)
        self.angle=torch.arange(16,device=device,dtype=torch.float32)[None,:,None,None]
        self.hue=torch.arange(12,device=device,dtype=torch.float32)[None,:,None,None]
        self.gray=torch.linspace(0,1,4,device=device)[None,:,None,None]
        self.codes=torch.arange(10,device=device)[None,:,None,None]

    def view(self,pic):
        im=F.interpolate(pic.permute(0,3,1,2).float()/255.,size=(96,96),mode='bilinear',align_corners=False,antialias=True)
        r,g,b=im[:,0:1],im[:,1:2],im[:,2:3]
        lum=.299*r+.587*g+.114*b
        contrast=F.avg_pool2d(lum,9,1,4,count_include_pad=False)
        centered=lum-contrast
        local=F.avg_pool2d(centered.square(),9,1,4,count_include_pad=False)
        z=centered*(local+.0016).rsqrt()
        v=[]
        for side in [96,56,32]:
            smooth=z if side==96 else F.interpolate(z,size=(side,side),mode='bilinear',align_corners=False,antialias=True)
            resp=F.conv2d(F.pad(smooth.half(),(5,5,5,5),mode='reflect'),self.filters)
            energy=(resp.float().view(len(im),8,2,side,side).square().sum(2)+1.e-6).sqrt()
            energy=energy*(energy.mean(1,keepdim=True)+.5).rsqrt()
            for q in (8,4): v.append(reflect_pool(energy,q,self.gflip))
        p=F.pad(lum,(1,1,1,1),mode='replicate')
        dx=p[:,:,1:-1,2:]-p[:,:,1:-1,:-2]
        dy=p[:,:,2:,1:-1]-p[:,:,:-2,1:-1]
        mag=(dx.square()+dy.square()+.000001).sqrt()*(local+.0025).rsqrt()
        ori=(torch.atan2(dy,dx)*(8./np.pi))%16
        diff=(ori-self.angle).abs()
        hh=(1-torch.minimum(diff,16-diff)).clamp_min(0)*mag
        for q in (8,4): v.append(reflect_pool(hh,q,self.hflip))
        u=r-.5*(g+b)
        t=.8660254*(g-b)
        hue=(torch.atan2(t,u)*(6./np.pi))%12
        dif=(hue-self.hue).abs()
        saturation=((u.square()+t.square()).sqrt()/.27).clamp(0,1)
        chrom=(1-torch.minimum(dif,12-dif)).clamp_min(0)*saturation
        light=((lum-.16)/.68).clamp(0,1)
        neutral=(1-3*(lum-self.gray).abs()).clamp_min(0)*(1-saturation)
        color=torch.cat([chrom*(1-light),chrom*light,neutral],1)
        for q in (8,4): v.append(reflect_pool(color,q))
        # Rotation-invariant uniform LBP, with bin nine for non-uniform patterns.
        p=F.pad(lum,(2,2,2,2),mode='replicate')
        around=[(0,2),(1,3),(2,4),(3,3),(4,2),(3,1),(2,0),(1,1)]
        rings=torch.cat([p[:,:,i:i+96,j:j+96]>=lum for i,j in around],1)
        total=rings.sum(1,keepdim=True)
        trans=(rings!=rings.roll(1,1)).sum(1,keepdim=True)
        code=torch.where(trans<=2,total,9)
        lbp=(code==self.codes).float()
        for q in (6,4): v.append(reflect_pool(lbp,q))
        v.append(reflect_pool(torch.cat([lum,1-lum,centered.clamp_min(0),(-centered).clamp_min(0)],1),8))
        raw=torch.cat(v,1)
        assert raw.shape[1]==6216
        return F.pad(raw,(0,DIM-raw.shape[1]))

    def values(self,pics,weights):
        per=[self.view(x) for x in pics]
        fused=sum(w*v.float() for v,w in zip(per,weights)).half()
        return [fused,*per]

    def inputs(self,pics,weights):
        return [quantize(v.contiguous()) for v in self.values(pics,weights)]


def global_embedding(g,p):
    P=p['gaxis'].half()*p['gscale']
    z=((g-p['gmean']).half()@P).float()
    return z*(z.square().sum(1,keepdim=True)+1.e-9).rsqrt()
