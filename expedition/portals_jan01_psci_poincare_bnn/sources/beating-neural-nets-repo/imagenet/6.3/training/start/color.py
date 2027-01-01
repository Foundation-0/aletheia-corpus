"""Additional controlled observations on the same pilot."""
from pilotobs import *
import events
def marks(c,p,mode,whole=None):
    r,g,b=c.unbind(-1)
    light=(r+g+b)/3.
    x=2*(r-g)
    y=1.5*(.5*(r+g)-b)
    if 'norm' in mode or 'root' in mode:
        # Local intensity normalization with a floor on dark areas.
        scale=(120/(light+24)).clamp_max(3.)
        if 'root' in mode:scale=scale.sqrt()
        x=x*scale;y=y*scale
        light=20*(light+9).sqrt()
    u=t.stack([light,x,y],-1)
    m=u.mean(2)
    a,b,e,f=u.unbind(2)
    dif=t.cat([a+b-e-f,a-b+e-f,a-b-e+f],2)/48
    contrast=(m-m.mean(1,True))/50.
    if 'chroma' in mode:
        sat=(m[:,:,1:].square().sum(2,True)+4).sqrt()
        contrast=t.cat([sat/50,m[:,:,1:]/(sat+10)],2)
    if 'rot' in mode:
        # Normal and tangential to the local chroma vector.
        d=m[:,:,1:]
        rad=d/(d.square().sum(2,True)+100).sqrt()
        h=dif.view(*d.shape[:2],3,3)
        diff=h[:,:,:,1:]
        ab=(diff*rad[:,:,None]).sum(3)
        side=(diff*rad.flip(2)[:,:,None]*d.new_tensor([1.,-1.])).sum(3)
        dif=t.cat([h[:,:,:,0],ab,side],2)
    if 'global' in mode:contrast=m.mean(1,True).expand_as(m)/50
    return t.cat([m/50.,dif,contrast,(p*4).expand(len(c),-1,-1)],2)

def selection(mode):
    ids=list(range(46))
    if 'rgb' in mode:ids+=list(range(46,49))
    if 'rel' in mode:ids+=list(range(58,61))
    if 'more' in mode:ids+=list(range(49,55))
    if 'axis' in mode:ids+=list(range(61,64))
    return ids
if __name__=='__main__':
    events.attach=marks
    events.selection=selection
    t.linalg.eigh(t.eye(4,device='cuda:0'))
    group=sys.argv[1:3]
    k=320
    both(process,group,k,12288)
    r=np.load('pilot_haarrgb320.npz')
    for mode in ','.join(group).split(','):
        if mode=='pass':continue
        y=np.load('pilot_'+mode+str(k)+'.npz')
        assert np.array_equal(y['row'],r['row']) and np.array_equal(y['row'],dev)
        for key in ['plain','cov','hard']:pair('color'+mode+key,r[key],y[key],64000)
    log('end')
