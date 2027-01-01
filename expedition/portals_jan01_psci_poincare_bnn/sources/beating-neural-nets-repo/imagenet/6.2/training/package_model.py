"""Assemble a self-contained directory of ordinary inference files."""
import argparse
import json
from pathlib import Path
import shutil
import numpy as np
import zipfile

CORE=['model.py','pixels.py','local_features.py','encoding.py','packing.py','weighting.py',
      'decision.py','views.py','fast_geometry.py','describe.py','region_fisher.py','part_stats.py','fourbit.py','reduction.py']
DICTIONARIES=['shape.npz','color.npz','region.npz','part_axes.npz','parts.npz','prototypes.npz']


def assemble(source,dest,config,trained=None):
    src,dst=Path(source),Path(dest)
    trained=Path(trained or source)
    dst.mkdir(exist_ok=True,parents=True)
    sources=CORE.copy()
    if config.get('fusion'):
        sources=[s for s in sources if s not in ['describe.py','region_fisher.py','part_stats.py','fourbit.py','reduction.py']]
        sources+=['fusion_features.py','adaptive_cache.py','opponent.py']
        if config.get('view_pool'): sources+=['view_scores.py']
        if config.get('fast_features'): sources+=['fast_fisher.py']
        if config.get('batched_decisions'): sources+=['batch_decision.py']
        if config.get('extra_view'): sources+=['extra_view.py']
        if config.get('pool_rule') or config.get('extra_rule'): sources+=['pooling.py']
        if config.get('extra_view',{}).get('guide') and 'view_scores.py' not in sources: sources+=['view_scores.py']
    fixed=DICTIONARIES.copy() if set(config['streams']).intersection(['parts','cov','match','evidence']) else DICTIONARIES[:3]
    if set(config['streams']) & {'opponent','opregion'}: fixed+=['opponent.npz','opregion.npz']
    learned=['projection.npz']
    if config.get('subtype'): learned+=['subtype.npz']
    if config.get('bias_key'): learned+=['bias.npz']
    if config.get('stack'):
        sources+=['stacking.py']
        learned+=['stack.npz']
        assert config.get('batched_decisions')
        if 'view_scores.py' not in sources: sources+=['view_scores.py']
    if config.get('extra_view',{}).get('guide'):
        sources+=['localize.py']
        learned+=['saliency.npz']
    if config.get('ranks'):
        sources+=['channels.py']
        learned+=['channel_axes.npz']
    if config.get('reduced',True): learned+=['reduction.npz']
    if config['decision']=='kernel':
        sources+=['kernel_map.py']
        learned+=['kernel.npz','kernel_head.npz']
    else:
        learned+=['decision.npz']
    if config.get('density'):
        sources+=['appearance.py','density.py']
        if config.get('fusion') and config.get('fast_features'): sources+=['packed_sketch.py']
        learned+=['density.npz']
    if config.get('pairs'):
        sources+=['pairwise.py']
        learned+=['pairs.npz']
    if config.get('group'):
        sources+=['group_head.py']
        learned+=['group.npz','group_head.npz']
    if config.get('spatial'):
        sources+=['spatial.py']
        if config.get('fast_features'): sources+=['fast_spatial.py']
    if config.get('cooccurrence'): sources+=['cooccurrence.py']
    if 'evidence' in config['streams']:
        sources+=['window_evidence.py']
        fixed+=['window_reduction.npz','window_weights.npz','window_common.npz']
    for name in sources+fixed:
        if (src/name).resolve()!=(dst/name).resolve():
            shutil.copyfile(src/name,dst/name)
    for name in learned:
        if (trained/name).resolve()!=(dst/name).resolve():
            shutil.copyfile(trained/name,dst/name)
    if config.get('compact'):
        with np.load(dst/'kernel.npz') as z:
            kern={k:z[k] for k in z}
        if config.get('density'):
            with np.load(dst/'density.npz') as z:
                den={k:z[k] for k in z}
            for k in ['mean','sd','center','P']:
                if k in den:
                    value=den.pop(k)
                    assert np.array_equal(value,kern[k])
            if not config.get('pairs') and float(den['mix'])==0.:
                den.pop('hmean',None)
                den.pop('hP',None)
            np.savez(dst/'density.npz',**den)
        pts=kern['landmarks']
        if pts.size and 'landmark_scale' not in kern:
            scale=np.maximum(np.abs(pts.astype(np.float32)).max(0)/127.,1.e-7).astype('f2')
            kern['landmarks']=np.rint(pts.astype(np.float32)/scale).clip(-127,127).astype('i1')
            kern['landmark_scale']=scale
            np.savez(dst/'kernel.npz',**kern)
        for name in learned:
            archive=dst/name
            tmp=archive.with_suffix('.zip.tmp')
            with zipfile.ZipFile(archive) as src_zip, zipfile.ZipFile(tmp,'w',zipfile.ZIP_DEFLATED,compresslevel=2) as dst_zip:
                for member in src_zip.namelist():
                    info=zipfile.ZipInfo(member,date_time=(1980,1,1,0,0,0))
                    info.external_attr=0o600<<16
                    dst_zip.writestr(info,src_zip.read(member),zipfile.ZIP_DEFLATED,compresslevel=2)
            tmp.replace(archive)
    (dst/'features.json').write_text(json.dumps(config,indent=2)+'\n')
    expected=set(sources+fixed+learned+['features.json'])
    assert {p.name for p in dst.iterdir()}==expected
    assert all(p.is_file() and not p.is_symlink() for p in dst.iterdir())


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('source')
    p.add_argument('dest')
    p.add_argument('policy')
    p.add_argument('--trained')
    a=p.parse_args()
    assemble(a.source,a.dest,json.loads(Path(a.policy).read_text()),a.trained)
