"""Collect non-release measurements if the ablation produced no winner."""
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_v2 as v
from verify_v2 import b, t


@t.inference_mode()
def rebuild(report, directory):
    row = report['arms'][b.EQ]
    cal, _, _ = b.data()
    base, merged = b.source()
    b.check(report['adapter_sha256']==b.sha(b.RAW/'adapter.safetensors'), 'adapter drift')
    b.check(b.sha(b.A/'model.safetensors')=='439fdbb2e8a9ca90b71852d5be223aeb5bb6a39bd8c627ab75506f30ca64885a',
            'prototype drift')
    h, _ = b.calibrate(merged,cal)
    b.clear()
    sd,cfg,meta = b.build(merged,h,row['outer_demoted'],b.EQ,row['down'],row['fold'],row['relu'])
    b.check(all(row[key]==value for key,value in meta.items()), 'allocation drift')
    b.check(t.cuda.max_memory_allocated() <= 6*b.GiB,'diagnostic packing peak')
    for filename in ('configuration_dory2.py','modeling_dory2.py','generation_config.json',
                     'tokenizer.json','tokenizer_config.json','special_tokens_map.json','chat_template.jinja'):
        shutil.copyfile(b.V/filename,directory/filename)
    b.write(directory/'config.json',cfg)
    path = directory/'model.safetensors'
    b.save_file(sd,path)
    return dict(arm=b.EQ,status='DIAGNOSTIC_ONLY',model_sha256=b.sha(path),file_bytes=path.stat().st_size,
                gpu=t.cuda.get_device_name(),torch=t.__version__,energy_power_status=v.STATUS,**meta)


if __name__=='__main__':
    report = json.loads(b.RESULT.read_text())
    b.check(report['status']=='NO_DOMINANT_ARM' and report['winner'] is None and
            report['end_allocated_bytes']==0 and not report['arms'][b.EQ]['dominates'],
            'diagnostics require a completed failed selection')
    b.init_gpu()
    with TemporaryDirectory(prefix='doryeq_',dir='/tmp') as temp:
        directory = Path(temp)
        metrics = rebuild(report,directory)
        b.clear()
        v.verify(report,metrics,directory=directory,diagnostic=True)
        b.clear()
        metrics['end_allocated_bytes'] = t.cuda.memory_allocated()
        b.check(not metrics['dominates'], 'unexpected change in dominance')
        b.write(b.HERE/'diagnostic_EQ.json',metrics)
        print('DIAGNOSTIC_ONLY',metrics['peak_bytes'],metrics['end_allocated_bytes'])
