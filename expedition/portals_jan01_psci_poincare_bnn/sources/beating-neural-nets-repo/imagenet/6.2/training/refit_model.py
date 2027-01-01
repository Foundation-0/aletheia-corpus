"""Refit the sealed recipe after the new labeled partition is released."""
import json
import os
from pathlib import Path
import subprocess
import shutil
import sys
import tempfile
import numpy as np
from dataio import index
from manifests import digest,read_manifest,verify


def run(script,*args):
    subprocess.run([sys.executable,'-B',script,*map(str,args)],check=True)


def main():
    missing=verify('refit.sha256',allow_missing_caches=True)
    verify('choice.sha256')
    verify('inputs.sha256')
    frozen=json.loads(Path('refit_config.json').read_text())
    policy=json.loads(Path('choice/features.json').read_text())
    layout=json.loads(Path('frozen_layout.json').read_text())
    assert layout['streams']==policy['streams']
    parts=['fit','dev','extra']
    ix=index()
    assert [len(ix[p]) for p in parts]==[1245167,16000,20000]
    rows=np.concatenate([ix[p] for p in parts])
    assert np.array_equal(np.sort(rows),np.arange(1281167))
    assert not Path('submission').exists() and not Path('full-fit.json').exists()
    scratch=Path(tempfile.mkdtemp(prefix='full-work-',dir='.'))
    dest=scratch/'parameters'
    dest.mkdir()
    for part in parts:
        if policy.get('fusion'):
            run('fusion_cache.py',part,'--recipe',layout['recipe'],'--streams',*layout['streams'])
        else:
            run('extract.py',part)
        if policy.get('spatial'):
            run('spatial_cache.py',part,'--recipe',layout['recipe'])
    if missing:
        manifest=read_manifest('refit.sha256')
        assert all(digest(name)==manifest[name] for name in missing)
    if policy.get('ranks'):
        axes=dest/'channel_axes.npz'
        run('fit_channels.py','--layout','frozen_channels_input.json','--out',axes,'--full')
        os.environ['IM20_AXES_PATH']=str(axes)
    if policy.get('extra_view',{}).get('guide'):
        run('learn_saliency.py','--full','--layout','layout_saliency.json','--out',dest/'saliency.npz')
    ridge=json.loads(Path('frozen_ridge.json').read_text())
    if ridge.get('augmentation'):
        aug=scratch/'augmentation.npz'
        run('augmentation_fit.py','--full','--layout','frozen_layout.json','--out',aug,'--samples',ridge['augmentation_samples'])
        os.environ['IM20_AUG_PATH']=str(aug)
    solution=scratch/'weighted.npz'
    run('weighted_fit.py','--full','--layout','frozen_layout.json','--base-policy','frozen_ridge.json',
        '--fixed','frozen_weighted.json','--out',solution)
    options=['--vector-rate',str(frozen['vector_rate'])] if frozen.get('vector_rate') else []
    if frozen.get('band_rates'): options=['--band-rates',*frozen['band_rates']]
    run('projection.py','--full','--solution',solution,'--dir',dest,'--layout','frozen_layout.json',
        '--rotation','metric','--bits',frozen['bits'],'--scratch',scratch,'--sketch',policy.get('sketch',0),*options)
    if policy.get('subtype'):
        run('subtype_fit.py','--full','--solution',solution,'--dir',dest,'--layout','frozen_layout.json','--scratch',scratch)
    run('calibrate.py','--full','--fixed','frozen_kernel.json','--dir',dest,'--solution',solution,'--scratch',scratch,'--rotation')
    if policy.get('density'):
        run('density_fit.py','--fixed','frozen_density.json','--dir',dest,'--scratch',scratch)
    if policy.get('bias_key'): run('bias_fit.py','--full','--dir',dest,'--scratch',scratch)
    if policy.get('pairs'):
        run('pair_fit.py','--fixed','frozen_pair.json','--dir',dest,'--scratch',scratch)
    if policy.get('group') or policy.get('stack'):
        basis=scratch/'component_basis.npz'
        os.environ['IM20_STACK_SPLIT']='basis'
        aux='frozen_aux_' if frozen.get('auxiliary_layout') else 'frozen_'
        run('weighted_fit.py','--full','--no-hat','--layout',aux+'layout.json',
            '--base-policy',aux+'ridge.json','--fixed',aux+'weighted.json','--out',basis)
        os.environ.pop('IM20_STACK_SPLIT')
    if policy.get('stack'):
        run('stack_fit.py','--full','--fixed','frozen_stack.json','--policy','choice/features.json','--dir',dest,'--basis',basis,'--basis-layout',aux+'layout.json')
    if policy.get('group'):
        run('group_fit.py','--full','--layout','frozen_layout.json','--fixed','frozen_group.json',
            '--dir',dest,'--basis',basis,'--solution',solution,'--scratch',scratch)
    staged=scratch/'model'
    run('package_model.py','choice',staged,'choice/features.json','--trained',dest)
    result=scratch/'full-fit.json'
    run('verify_full.py',staged,solution,scratch/'fit_score_labels.npy',result)
    # The two outputs appear only after all model and coverage checks succeeded.
    staged.rename('submission')
    try:
        result.rename('full-fit.json')
    except BaseException:
        Path('submission').rename(staged)
        raise
    shutil.rmtree(scratch)


if __name__=='__main__': main()
