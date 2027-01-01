"""Quantize Fisher projections and compute fit leave-one-out score estimates."""
import argparse
import json
import time
from pathlib import Path

import numpy as np
import torch
from ridge import feed,open_cache
import training_store


def encode_weights(W,mean,bits,group):
    levels = ([.1284,.3881,.6568,.9423,1.2562,1.6180,2.0690,2.7326] if bits==4 else
              [.2451,.7560,1.3440,2.1520])
    pos = torch.tensor(levels,device=W.device)
    table = torch.cat([pos,-pos])
    bounds = (pos[1:]+pos[:-1])/2
    d,c = W.shape
    assert d%group==0 and group%8==0
    storage,scales = [],[]
    quant = torch.empty_like(W,dtype=torch.float16)
    for i in range(0,d,group*32):
        orig = (1024*W[i:i+group*32]).reshape(-1,group,c)
        mag = orig.abs()
        scale = mag.amax(1,keepdim=True).clamp_min(1.e-7)/pos[-1]
        for _ in range(4):
            idx = torch.bucketize((mag/scale).contiguous(),bounds)
            v = pos[idx]
            scale = (v*mag).sum(1,keepdim=True)/(v*v).sum(1,keepdim=True)
            scale = scale.clamp_min(1.e-7)
        scale = scale.half()
        idx = torch.bucketize((mag/scale).contiguous(),bounds)
        codes = (idx + (orig<0)*len(pos))
        quant[i:i+orig.shape[0]*group] = (table[codes]*scale).reshape(-1,c)
        scales.append(scale.squeeze(1))
        codes = codes.reshape(-1,8,c)
        word = torch.zeros((len(codes),c),device=W.device,dtype=torch.int64)
        for k in range(8):
            word |= codes[:,k] << (bits*k)
        storage.append(torch.stack([((word>>(8*k))&255).byte() for k in range(bits)],1).reshape(-1,c))
    bias = -(mean @ quant.float())
    pt = dict(table=table,scales=torch.cat(scales),packed=torch.cat(storage),bias=bias)
    arrays = {k:v.cpu().numpy() for k,v in pt.items()}
    arrays.update(bits=bits,group=group)
    return arrays,quant,bias


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--solution',default='ridge_work.npz')
    p.add_argument('--bits',type=int,choices=[2,3,4],default=3)
    p.add_argument('--vector-rate',type=float,choices=[1.5,2.,3.])
    p.add_argument('--band-rates',type=float,nargs='+')
    p.add_argument('--group',type=int,default=128)
    p.add_argument('--reuse',action='store_true',help='Recreate development responses from an already fitted quantizer')
    p.add_argument('--rotation',choices=['none','row','metric'],default='none')
    p.add_argument('--dir',default='choice')
    p.add_argument('--full',action='store_true')
    p.add_argument('--layout')
    p.add_argument('--sketch',type=int,default=0)
    p.add_argument('--scratch',default='.')
    p.add_argument('--reduction')
    a = p.parse_args()
    training_store.configure(a.layout,a.reduction)
    dest = Path(a.dir)
    dest.mkdir(exist_ok=True)
    torch.set_float32_matmul_precision('high')
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    torch.set_num_threads(1)
    with np.load(a.solution) as z:
        mean,W,prior = [torch.from_numpy(z[k]).cuda() for k in ['mean','V','prior']]
        weighted='weighted' in z
        if weighted:
            wh,ph,rows_h,neg_h=[z[k] for k in ['ordinary_hat','positive_hat','hard_rows','hard_hat']]
            reg_bias=torch.from_numpy(z['reg_bias']).cuda()
            wcfg=json.loads(str(z['weighted']))
            neg_on=wcfg['negative']>0
            negative_target=wcfg.get('negative_target',0.)*wcfg['negative']/(1.+wcfg['negative'])
            active_h=None
            if neg_on:
                classes_h=np.broadcast_to(np.arange(1000)[:,None],rows_h.shape).reshape(-1)
                ix_h=np.argsort(rows_h.reshape(-1),kind='stable')
                rows_h=rows_h.reshape(-1)[ix_h]
                classes_h=classes_h[ix_h]
                neg_h=neg_h.reshape(-1)[ix_h]
                if 'hard_active' in z: active_h=z['hard_active'].reshape(-1)[ix_h]
        else:
            leverage=torch.from_numpy(z['leverage']).cuda()
        counts = z['counts']
        config = json.loads(str(z['config']))
    start = time.monotonic()
    if a.reuse:
        assert not a.full
        from choice.weighting import Projection,expand_weights
        saved=Projection(dest/'projection.npz',mean.device)
        Q,bias=expand_weights(saved),saved.bias
        assert Q.shape==W.shape
    elif a.rotation=='none':
        par,Q,bias = encode_weights(W,mean,a.bits,a.group)
    else:
        from rotate_quant import encode
        L=None
        if a.rotation=='metric':
            from ridge import statistics,factor
            G,_,_,_,_=statistics(['fit','dev','extra'] if a.full else ['fit'])
            if config.get('augmentation'):
                from augmentation import apply
                apply(G,config)
            L=factor(G,max(config['reg'],.012),config['exponent'])
            del G
        device=L.device if L is not None else W.device
        with torch.cuda.device(device):
            if a.band_rates:
                from mixed_quant import encode as encode_bands
                from choice.channels import WIDTHS
                cfg=training_store.settings
                sizes=[WIDTHS[k][0]*cfg.get('ranks',{}).get(k,sum(WIDTHS[k][1])) for k in cfg['streams']]
                par,Q,bias=encode_bands(W.to(device),mean.to(device),a.band_rates,sizes,L)
            elif a.vector_rate:
                from vector_quant import encode as encode_vector
                assert L is not None
                par,Q,bias=encode_vector(W.to(device),mean.to(device),a.vector_rate,L)
            else:
                par,Q,bias=encode(W.to(device),mean.to(device),a.bits,L,block=192)
        Q,bias=Q.to(W.device),bias.to(W.device)
        del L
    if not a.reuse: np.savez(dest/'projection.npz',**par)
    err = (W - Q.float()/1024).square().mean()/W.square().mean()
    print('projection relative RMSE',float(err.sqrt()),'bytes',(dest/'projection.npz').stat().st_size)
    n = int(counts.sum())
    parts = ['fit','dev','extra'] if a.full else ['fit','dev']
    # Fit projections from all training rows. Development scores remain in a distinct file.
    scratch=Path(a.scratch)
    scratch.mkdir(exist_ok=True,parents=True)
    sk=None
    if a.sketch:
        from choice.appearance import Sketch
        sk=Sketch(len(Q),a.sketch,Q.device)
        app=np.lib.format.open_memmap(scratch/'appearance.npy',mode='w+',dtype=np.float16,shape=(n,a.sketch))
        eval_app=[]
    oof = np.lib.format.open_memmap(scratch/'fit_scores.npy',mode='w+',dtype=np.float16,shape=(n,1000))
    leverage_est = np.empty(n,dtype=np.float32)
    labels = np.empty(n,dtype=np.int16)
    offset = 0
    for part in parts:
        is_train = a.full or part=='fit'
        for rank in range(2):
            data,y = open_cache(part,rank)
            if not is_train and rank==0:
                eval_scores,eval_labels = [],[]
            for lo,x,t in feed(data,y,mean.device,2048):
                s = (torch.mm(x,Q,out_dtype=torch.float32) + bias)/1024
                if is_train:
                    if not weighted:
                        u = torch.mm(x,leverage.half(),out_dtype=torch.float32) - mean @ leverage
                    hi = offset+len(x)
                    oof[offset:hi] = s.half().cpu().numpy()
                    if sk:
                        app[offset:hi]=sk(x).cpu().numpy()
                    leverage_est[offset:hi] = wh[offset:hi] if weighted else ((1+u.square().mean(1))/n).cpu().numpy()
                    labels[offset:hi] = y[lo:lo+len(x)]
                    offset = hi
                else:
                    eval_scores.append(s.cpu().numpy())
                    if sk:
                        eval_app.append(sk(x).cpu().numpy())
                    eval_labels.append(y[lo:lo+len(x)])
        if not is_train:
            if sk:
                np.save(scratch/'eval_appearance.npy',np.concatenate(eval_app))
            np.savez(scratch/'eval_scores.npz',s=np.concatenate(eval_scores),y=np.concatenate(eval_labels))
    assert offset==n and np.array_equal(np.bincount(labels,minlength=1000),counts)
    avg = leverage_est.mean(dtype=np.float64)
    print('hat diagonal mean/std',avg,leverage_est.std(),flush=True)
    # Shrink noisy randomized estimates toward the trace estimate.
    for lo in range(0,n,8192):
        s = torch.from_numpy(np.array(oof[lo:lo+8192])).cuda().float()
        h = torch.from_numpy(leverage_est[lo:lo+len(s)]).cuda()
        target = torch.from_numpy(labels[lo:lo+len(s)].astype(np.int64)).cuda()
        ar=torch.arange(len(s),device=s.device)
        if weighted:
            H=h[:,None].expand(-1,1000).clone()
            H[ar,target]=torch.from_numpy(ph[lo:lo+len(s)]).cuda()
            if neg_on:
                first,last=np.searchsorted(rows_h,[lo,lo+len(s)])
                rr=torch.from_numpy(rows_h[first:last].astype(np.int64)-lo).cuda()
                cc=torch.from_numpy(classes_h[first:last]).cuda()
                H[rr,cc]=torch.from_numpy(neg_h[first:last].astype(np.float32)).cuda()
            s+=H*(reg_bias*prior.rsqrt())
            s[ar,target]-=H[ar,target]*prior[target].rsqrt()
            if neg_on and negative_target:
                delta=H[rr,cc]*negative_target*prior[cc].rsqrt()
                if active_h is not None: delta*=torch.from_numpy(active_h[first:last]).cuda()
                s[rr,cc]-=delta
            s/=1-H
        else:
            h = (.65*h+.35*float(avg)).clamp(0,.65)
            s += h[:,None]*prior.sqrt()
            s[ar,target] -= h*prior[target].rsqrt()
            s/=1-h[:,None]
        oof[lo:lo+len(s)] = s.half().cpu().numpy()
    oof.flush()
    np.save(scratch/'fit_score_labels.npy',labels)
    if sk: app.flush()
    print('projected',n,round(time.monotonic()-start,2))


if __name__=='__main__':
    with torch.inference_mode():
        main()
