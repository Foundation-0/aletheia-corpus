"""Use the local NumPy package and full Gram spectra, one projection at a time."""
from common import *
import numpy as np
import assignments
import statistics as st
XR=HERE.parent/'portal_dec26_tensorxray_llkv/tensor_xray_pr_work'
sys.path.insert(0,str(XR/'src'))
import tensor_xray
from tensor_xray.safetensors_xray import svd_subspace_summary,decode_bf16_bytes

def spectrum(t):
    raw=decode_bf16_bytes(tbytes(t),tuple(t.shape))
    k=min(raw.shape)
    if k<=1024:
        report,basis=svd_subspace_summary(raw,n_top=k,return_left_k=8)
        vals=np.asarray(report['top_svals'])
        engine='tensor-xray svd_subspace_summary'
    else:
        m=torch.from_numpy(raw).cuda()
        gram=m@m.T if m.shape[0]<=m.shape[1] else m.T@m
        vals=torch.linalg.eigvalsh(gram).clamp_min_(0).sqrt_().flip(0).double().cpu().numpy()
        basis=None
        engine='CUDA FP32 Gram eigvalsh'
    p=vals/vals.sum()
    ent=-float(p[p>0]@np.log(p[p>0]))
    powers=vals**2/(vals@vals)
    return dict(engine=engine,top_svals=vals[:8].tolist(),effective_rank=math.exp(ent),entropy_nats=ent,
            top1_energy_fraction=float(powers[0]),participation_ratio=float(1/(powers@powers))),basis

def largest_entry(original,reconstructed):
    w=original.cuda().float()
    e=(w-reconstructed.cuda().float()).abs()
    idx=int(e.argmax())
    i,j=divmod(idx,w.size(1))
    group=w[i,(j//64)*64:(j//64+1)*64]
    rms=float(w.square().mean().sqrt())
    local=float(group.square().mean().sqrt())
    return dict(row=i,column=j,original=float(w[i,j]),reconstructed=float(reconstructed[i,j]),
        matrix_rms=rms,group_rms=local,group_to_matrix_rms=local/rms,abs_error_over_group_rms=float(e[i,j])/local)

def pair(key,meta,file,levels):
    original=source(key+'.weight')
    q=file.get_tensor(key+'.qindices_u4').cuda()
    s=file.get_tensor(key+'.scales_f16').cuda()
    d=rt.diagonal(original.size(1),meta['seed'],'cuda')
    verification=assignments.audit(key,original,q,s,d,levels)
    y=rt.expand(q,s,d,levels,torch.bfloat16).cpu()
    check(torch.equal(y[:8],rt.expand(q[:8].cpu(),s[:8].cpu(),d.cpu(),levels.cpu(),torch.bfloat16,False)),'unpack '+key)
    verification["largest_error_entry"]=largest_entry(original,y)
    a,u=spectrum(original)
    b,v=spectrum(y)
    row=dict(verification=verification,bf16=a,lut4=b,sigma1_ratio=b['top_svals'][0]/a['top_svals'][0],
         rank_delta=b['effective_rank']-a['effective_rank'],entropy_delta_nats=b['entropy_nats']-a['entropy_nats'],
         sqnr_db=meta['lut4']['sqnr_db'],max_abs=meta['lut4']['max_abs'],cosine=meta['lut4']['cosine'],
         rotated_kurtosis=meta['kurtosis_rotated'],tail_fraction=meta['beyond_outer_fraction'],
         tail_error_share_estimate=meta['excess_squared_over_error'])
    if u is not None:
        row['top8_left_subspace_overlap']=float(np.linalg.norm(u.T@v,'fro')**2/8)
    return row

def pooled(rows,codec):
    sums={k:sum(x[codec][k] for x in rows) for k in ('signal','error','dot','reconstruction')}
    a,b,c,d=[sums[k] for k in ('signal','error','dot','reconstruction')]
    return dict(sqnr_db=10*math.log10(a/b),cosine=c/math.sqrt(a*d),max_abs=max(x[codec]['max_abs'] for x in rows))

def run(s,arm):
    check(tensor_xray.__version__=='1.0.1','version')
    manifest=read(ROOT/'quant_manifest.json')
    info=manifest['diagnostics']
    rows={}
    with safe_open(ROOT/'model-00002-of-00002.safetensors',framework='pt') as f:
        levels=f.get_tensor('lut4.levels').cuda()
        for j,(k,r) in enumerate(info.items()):
            rows[k]=pair(k,r,f,levels)
            if j%7==6:
                torch.cuda.empty_cache()
                print(j+1,k,round(rows[k]['sigma1_ratio'],6))
    layers={}
    for i in range(34):
        tensors=[r for r in info.values() if r['layer']==i]
        check(len(tensors)==7,'missing layer')
        layers[str(i)]={arm:pooled(tensors,arm) for arm in ('lut4','rtn4')}
    compare={}
    for field,higher in [('sqnr_db',True),('cosine',True),('max_abs',False)]:
        diffs={k:(r['lut4'][field]-r['rtn4'][field])*(1 if higher else -1) for k,r in info.items()}
        compare[field]=dict(wins=sum(d>0 for d in diffs.values()),ties=[k for k,d in diffs.items() if d==0],
                            regressions=[k for k,d in diffs.items() if d<0])
    summary=dict(median_sigma1_ratio=st.median(r['sigma1_ratio'] for r in rows.values()),
           median_rank_delta=st.median(r['rank_delta'] for r in rows.values()),
           median_entropy_delta_nats=st.median(r['entropy_delta_nats'] for r in rows.values()),
           worst_sqnr=sorted(rows,key=lambda k:rows[k]['sqnr_db'])[:10],
           worst_sigma=sorted(rows,key=lambda k:abs(1-rows[k]['sigma1_ratio']),reverse=True)[:10],
           largest_absolute=sorted(rows,key=lambda k:-rows[k]['max_abs'])[:10],
           layer_lowest_sqnr=min(layers,key=lambda i:layers[i]['lut4']['sqnr_db']),
           median_rotated_kurtosis=st.median(r['rotated_kurtosis'] for r in rows.values()),
           median_tail_share=st.median(r['tail_error_share_estimate'] for r in rows.values()),
           compare=compare)
    summary["coordinates_verified"]=sum(r["verification"]["coordinates"] for r in rows.values())
    summary["sample_groups"]=sum(r["verification"]["sample_groups"] for r in rows.values())
    summary["interval_violations"]=sum(r["verification"]["interval_violations"] for r in rows.values())
    check(summary["coordinates_verified"]==manifest["quantized_parameters"] and not summary["interval_violations"],"assignment coverage")
    report=dict(package='tensor-xray',version=tensor_xray.__version__,source_sha256=sha(XR/'src/tensor_xray/safetensors_xray.py'),
        model_sha256=manifest['model_sha256'],revision=REV,
        method='All projection coefficients decoded by tensor-xray from BF16. Full spectra, without subsampling. NumPy tensor-xray for K/V, CUDA FP32 Gram eigensolver for wider matrices. Negative numerical eigenvalues clipped to zero. Effective rank is exp(entropy) of normalised singular values. K/V overlap is squared Frobenius norm of U.T @ V divided by 8.',
        scope='Reconstructed BF16 prefill weights. Tail share estimates squared excess beyond the fitted outer level divided by total reconstruction error. FP16 product and BF16 expansion rounding can affect this ratio.',
        summary=summary,pooled={a:pooled(list(info.values()),a) for a in ('lut4','rtn4')},by_layer=layers,projections=rows)
    save(ROOT/'tensor_xray_report.json',report)
    print(report['pooled'],summary['worst_sqnr'][:3],summary['median_sigma1_ratio'])
