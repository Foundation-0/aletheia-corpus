"""Image-only ImageNet-1K classifier entry point."""
import hashlib
import json
from pathlib import Path
import sys
import types

import numpy as np
import torch


def _importer(directory):
    signature=hashlib.sha256()
    for source in sorted(directory.glob('*.py')):
        signature.update(source.name.encode()+b'\0')
        signature.update(hashlib.sha256(source.read_bytes()).digest())
    name=signature.hexdigest()
    package='_classical_imagenet_packed'
    loaded=sys.modules.get(package)
    if loaded is not None and getattr(loaded,'_source_digest',None)!=name:
        package+='_'+name
    if package not in sys.modules:
        sys.modules[package]=types.ModuleType(package)
        sys.modules[package]._source_digest=name
    sys.modules[package].__path__=[str(directory)]
    def module(name):
        return __import__(package+'.'+name,fromlist=[name])
    return module

def _bytes(roots):
    storages,visited = set(),set()
    def visit(x):
        if id(x) in visited:
            return 0
        visited.add(id(x))
        if torch.is_tensor(x):
            storage = x.untyped_storage()
            key = (x.device,storage.data_ptr())
            if key in storages:
                return 0
            storages.add(key)
            return storage.nbytes()
        if isinstance(x,np.ndarray):
            return x.nbytes
        if isinstance(x,dict):
            return sum(visit(v) for v in x.values())
        if isinstance(x,(tuple,list)):
            return sum(visit(v) for v in x)
        if hasattr(x,'__dict__') and not isinstance(x,type):
            return visit(vars(x))
        return 0
    return visit(roots)


def load(directory):
    path = Path(directory)
    module=_importer(path)
    pixels = module('pixels')
    encmod = module('encoding')
    wmod = module('weighting')
    dmod = module('decision')
    packing = module('packing')
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    extended = (path/'features.json').is_file()
    with torch.inference_mode():
        if extended:
            config = json.loads((path/'features.json').read_text())
            if config.get('fusion'):
                descmod=module('fusion_features')
                extractor=descmod.FusionEncoder(path,config)
                if config.get('fast_features'):
                    module('fast_fisher').install(extractor)
                spatial=None
                if config.get('spatial'):
                    spatial=(module('fast_spatial').BatchedDescriptor('cuda') if config.get('fast_features')
                             else module('spatial').Descriptor('cuda'))
                weights=wmod.Projection(path/'projection.npz','cuda')
                subtype=wmod.Projection(path/'subtype.npz','cuda') if config.get('subtype') else None
                channels=None
                if config.get('ranks'):
                    channels=module('channels').ChannelMap(path/'channel_axes.npz',config['streams'],config['ranks'],'cuda')
                extra=config.get('extra_view')
                guide=None
                if extra and extra.get('guide'):
                    guide=module('localize').Localizer(path/'saliency.npz','cuda')
                viewmod=module('view_scores') if config.get('view_pool') or guide is not None or config.get('stack') else None
                batch=(module('batch_decision') if config.get('batched_decisions') and viewmod else None)
                pooler=module('pooling') if config.get('pool_rule') or config.get('extra_rule') else None
                if extra:
                    extmod=module('extra_view')
                    packing_mod=module('adaptive_cache')
                    extmod.geometry(extractor,[*config['resolutions'],extra['resolution']],'cuda')
                stack=module('stacking').Stacking(path/'stack.npz','cuda') if config.get('stack') else None
                group=module('group_head').GroupHead(path,'cuda') if config.get('group') else None
                if group is not None: group.blend=config.get('group_blend',group.blend)
            else:
                descmod = module('describe')
                extractor = descmod.Describer(path,config)
            if config['decision']=='kernel':
                decision = module('kernel_map').KernelDecision(path,'cuda')
                if config.get('fusion') and batch:
                    decision.head=batch.Head(decision.head)
            else:
                decision = dmod.Decision(path/'decision.npz','cuda')
            resident = [extractor,decision]
            offsets=None
            if config.get('bias_key'):
                with np.load(path/'bias.npz') as z:
                    offsets=torch.from_numpy(z[config['bias_key']]).to('cuda').float()*config['bias_weight']
                    if config.get('bias_key2'):
                        offsets+=torch.from_numpy(z[config['bias_key2']]).to('cuda').float()*config['bias_weight2']
                resident.append(offsets)
            if config.get('fusion'): resident.extend([weights,channels,group,spatial,guide,subtype,stack])
            density=None
            sketch=None
            pair=None
            if config.get('density'):
                density=module('density').Density(path/'density.npz','cuda',decision.params)
                dd=weights.d if config.get('fusion') else extractor.W.d
                if density.mix or config.get('pairs'):
                    sm='packed_sketch' if config.get('fusion') and config.get('fast_features') else 'appearance'
                    sketch=module(sm).Sketch(dd,config.get('sketch',1024),'cuda')
                resident.extend([density,sketch])
                if config.get('pairs'):
                    pair=module('pairwise').Pairwise(path/'pairs.npz','cuda')
                    pair.weight=config.get('pair_weight',pair.weight)
                    resident.append(pair)
        else:
            enc = encmod.Encoder(path,'cuda')
            weights = wmod.Projection(path/'projection.npz','cuda')
            decision = dmod.Decision(path/'decision.npz','cuda')
            resident = [enc,weights,decision]

    def decide(s,h=None,g=None,t=None):
        score=decision(s,g,t) if g is not None or t is not None else decision(s)
        if extended and density is not None:
            v=batch.density(density,s,h) if config.get('fusion') and batch else density(s,h)
            score=(1-density.blend)*dmod.standardized(score)+density.blend*dmod.standardized(v)
        return score

    @torch.inference_mode()
    def predict(rgb):
        if extended and config.get('fusion'):
            _,pics=descmod.render(rgb,config)
            pics=[torch.from_numpy(p).unsqueeze(0).cuda() for p in pics]
            spare=None
            if batch and extra and guide is None:
                _,arr=descmod.photo_views(rgb,[extra['view']],extra['resolution'])
                spare=torch.from_numpy(arr).cuda()
            if spatial is None:
                globals_=[None]*(len(pics)+1+int(spare is not None))
            elif spare is not None:
                globals_=spatial.inputs([*pics,spare],[*config['view_weights'],0.])
            else:
                globals_=spatial.inputs(pics,config['view_weights'])
            if viewmod:
                pool=config.get('view_pool',[1.,0.,0.])
                maps=[] if guide is not None else None
                enabled=[stack is not None or w>0 or (i==0 and (pair is not None or group is not None)) for i,w in enumerate(pool)]
                xs=viewmod.vectors(extractor,pics,channels,enabled,maps,joint=bool(batch),spare=spare)
                if batch:
                    s,contributions=batch.project(weights,xs,group.sizes if group is not None else None)
                    if stack is not None: stack_scores=stack(s[None,:3,:],decision.params)
                    h=sketch(xs) if sketch is not None else None
                    ref_s,ref_h=s[:1],h[:1] if h is not None else None
                    active=[w for w,f in zip(pool,enabled) if f]
                    keep=[i for i,w in enumerate(active) if w]
                    if spare is not None: keep.append(len(active))
                    mask=[*enabled,True] if spare is not None else enabled
                    aux=torch.cat([g for g,flag in zip(globals_,mask) if flag]) if spatial is not None else None
                    if len(keep)!=len(s):
                        select=torch.tensor(keep,device=s.device)
                        s=s.index_select(0,select)
                        if h is not None: h=h.index_select(0,select)
                        if aux is not None: aux=aux.index_select(0,select)
                        if subtype is not None: xs=xs.index_select(0,select)
                    sub=batch.project(subtype,xs)[0] if subtype is not None else None
                    per=dmod.standardized(decide(s,h,aux,sub))
                    active=[w for w in active if w]
                    values=per[:len(active)].split(1)
                    if spare is not None: spare_score=per[-1:]
                    scores=sum(w*r for w,r in zip(active,values))
                    reference=scores
                    if config.get('pool_rule'): scores=pooler.combine(values,active,config['pool_rule'])
                else:
                    scores=0.
                    for i,(x,w) in enumerate(zip(xs,pool)):
                        if x is not None:
                            if i==0 and group is not None:
                                s,contributions=weights.components(x,group.sizes)
                            else:
                                s=weights(x)
                            h=sketch(x) if sketch is not None else None
                            if i==0: ref_s,ref_h=s,h
                            if w: scores=scores+w*dmod.standardized(decide(s,h,globals_[i],subtype(x) if subtype is not None else None))
            else:
                x=extractor.vector(pics)
                if channels is not None:
                    x=channels.apply(x.split(channels.sizes,1))
                if group is not None:
                    ref_s,contributions=weights.components(x,group.sizes)
                else:
                    ref_s=weights(x)
                ref_h=sketch(x) if sketch is not None else None
                scores=decide(ref_s,ref_h,globals_[0],subtype(x) if subtype is not None else None)
            if extra:
                z=dmod.standardized(scores)
                anchor=dmod.standardized(reference) if config.get('pool_rule') else z
                limit=extra.get('gap')
                use=limit is None
                if limit is not None:
                    v=anchor.topk(2).values[0]
                    use=bool(v[0]-v[1]<limit)
                if use:
                    if spare is not None:
                        ex_score=spare_score
                    else:
                        view=extra['view']
                        if guide is not None:
                            px,py=guide.centers(maps,anchor,[view[0]])[0,0].tolist()
                            view=[view[0],px,py]
                        _,v=descmod.photo_views(rgb,[view],extra['resolution'])
                        pic=torch.from_numpy(v).cuda()
                        x=extmod.vector(extractor,pic,channels)
                        s=weights(x)
                        h=sketch(x) if sketch is not None else None
                        aux=packing_mod.quantize(spatial.view(pic)) if spatial is not None else None
                        ex_score=dmod.standardized(decide(s,h,aux,subtype(x) if subtype is not None else None))
                    ew=extra['weight']
                    scores=(pooler.combine([z,ex_score],[1-ew,ew],config['extra_rule']) if config.get('extra_rule')
                            else (1-ew)*z+ew*ex_score)
            if group is not None:
                if not viewmod: scores=dmod.standardized(scores)
                scores=(1-group.blend)*scores+group.blend*dmod.standardized(group(contributions))
            if stack is not None:
                blend=config['stack_blend']
                scores=(1-blend)*dmod.standardized(scores)+blend*dmod.standardized(stack_scores)
            if pair is not None:
                scores=pair(ref_s,ref_h,scores,decision,density)
        elif extended:
            factors=config.get('resolutions',[1.]*len(config['views']))
            scores_by_view=[None]*len(factors)
            app_by_view=[None]*len(factors)
            for factor in dict.fromkeys(factors):
                sel=[i for i,v in enumerate(factors) if v==factor]
                _,pics=descmod.photo_views(rgb,[config['views'][i] for i in sel],factor)
                x=extractor.vectors(torch.from_numpy(pics).cuda())
                for i,v in zip(sel,x.split(1)):
                    scores_by_view[i]=extractor.W(v)
                    if sketch is not None: app_by_view[i]=sketch(v)
            weights_view=config['view_weights']
            if config.get('pool','input')=='input':
                s=sum(w*v for w,v in zip(weights_view,scores_by_view))
                h=sum(w*v.float() for w,v in zip(weights_view,app_by_view)) if sketch is not None else None
                scores=decide(s,h)
            else:
                scores=sum(w*decide(v,h) for w,v,h in zip(weights_view,scores_by_view,app_by_view))
        else:
            _,pic = pixels.resize(rgb)
            im = torch.from_numpy(np.array(pic,copy=True)).unsqueeze(0).cuda()
            x = packing.quantize(torch.cat(enc.features(im,cache=False),1))
            scores = decision(weights(x))
        if extended and offsets is not None: scores=dmod.standardized(scores)+offsets
        return scores[0].topk(5).indices.tolist()

    predict.resident_bytes = _bytes([*resident,pixels._BOUNDARIES])+8192
    return predict
