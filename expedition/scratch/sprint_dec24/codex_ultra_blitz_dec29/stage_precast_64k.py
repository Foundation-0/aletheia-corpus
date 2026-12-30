#!/usr/bin/env python3
"""Stage the complexspinor-precast-bf16-64k study into the kernels repo clone.

Copies allowed source/data files from the read-only source directory,
applies leak scrubs (host paths, internal IDs, em/en dashes), sanitizes
PREREGISTRATION.json / LOCK.json, and recomputes their seals.
"""
import hashlib
import json
import re
import shutil
from pathlib import Path

SRC = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k')
DEST = Path.home() / '.cache/pr_stage/kernels_precast_64k/studies/complexspinor-precast-bf16-64k'

SOURCES = [
    'attention.py', 'auditlib.py', 'calibration_audit.py', 'chart.py',
    'compile.sh', 'decode.py', 'design.py', 'evaluate.py', 'fit.py',
    'fused.py', 'guard.sh', 'inference.py', 'inspect_long.py',
    'kernel_scan.py', 'lengths.py', 'lock.py', 'long_audit.py', 'memory.py',
    'models.py', 'mount_test.py', 'nl5.cu', 'online.py', 'onlinecheck.py',
    'precast.py', 'precision.py', 'publication.py', 'profileops.py',
    'prose.py', 'quality_audit.py', 'rebuild.py', 'register.py',
    'remaining.sh', 'reproduce.sh', 'retention.py', 'retrieval.py',
    'router.py', 'samples.py', 'sensitivity.py',
    'service_audit.py', 'serving.py', 'stimuli.py', 'storage.py',
    'streaming.py', 'validate.py', 'worker.py',
]

DATA = [
    'ARCHIVE.csv', 'ATEN.csv', 'CAUSAL.csv', 'DECISIONS.json',
    'FACTORIAL.csv', 'FP32.csv', 'FP32_ROWS.csv', 'LOCK.json', 'LONG.csv',
    'LONG_SEEDS.csv', 'ONLINE.csv', 'PARITY.csv', 'PASSIVE.csv',
    'POOLED.csv', 'PRECAST.csv', 'PREREGISTRATION.json', 'PROBES.csv',
    'PROFILE.csv', 'SERVING.csv', 'SPLITS.csv', 'TEST_OPEN.json',
    'VALIDATION.csv', 'WORKER_ENERGY.csv', 'WORKERS.csv',
    'SERVING_AND_64K_SCALING.svg',
]

# Per-file literal replacements: (old, new). Applied in order.
SCRUB = {
    'chart.py': [
        ('ASTRA-38 · Cached decoding and continuous retrieval on RTX 3080 Laptop',
         'ComplexSpinor precast BF16 · Cached decoding and retrieval on RTX 3080 Laptop'),
        ("text(54,50,'ASTRA-38',17,COL['np'],700)",
         "text(54,50,'NL5 precast',17,COL['np'],700)"),
        ("text(1420,1086,'ASTRA-38   /   GPU',15,INK,700,'end')",
         "text(1420,1086,'Precast   /   64K',15,INK,700,'end')"),
        ('The 2–8K archive has five suites. The 16–64K set uses fresh prompts.',
         'The 2-8K archive has five suites. The 16-64K set uses fresh prompts.'),
    ],
    'SERVING_AND_64K_SCALING.svg': [
        ('ASTRA-38 · Cached decoding and continuous retrieval on RTX 3080 Laptop',
         'ComplexSpinor precast BF16 · Cached decoding and retrieval on RTX 3080 Laptop'),
        ('>ASTRA-38</text>', '>NL5 precast</text>'),
        ('>ASTRA-38   /   GPU</text>', '>Precast   /   64K</text>'),
        ('The 2–8K archive has five suites. The 16–64K set uses fresh prompts.',
         'The 2-8K archive has five suites. The 16-64K set uses fresh prompts.'),
    ],
    'mount_test.py': [
        ('Inputs remain local to ASTRA38 after this step.',
         'Inputs remain local to this study after this step.'),
        ("root=Path('../astra34_gpu_multiscale_eq_nl5')",
         "root=Path('../reference-heads')"),
    ],
    'publication.py': [
        ("say('# ASTRA-38-GPU · Fair BF16 serving, controlled calibration and 64K retrieval')",
         "say('# ComplexSpinor precast BF16 · Fair serving, controlled calibration and 64K retrieval')"),
        ('The actual reference directories were astra32_gpu_eq_window_nl4 for the backbone files and astra34_gpu_multiscale_eq_nl5 for the heads and archived data. ASTRA-36 supplied the starting code and pin metadata. All verification inputs are local.',
         'The backbone files and heads came from the two prior studies in this repository, which also supplied the starting code and pin metadata. All verification inputs are local.'),
        ('used in ASTRA-36.', 'used in the prior study.'),
        ("'ASTRA38_GPU_REPORT.md'", "'SOURCE_REPORT.md'"),
    ],
    'register.py': [
        ("prior=Path('../astra36_gpu_fused_nl5_32k/PREREGISTRATION.json')",
         "prior=Path('../prior-study/PREREGISTRATION.json')"),
        ("plan.update(study='ASTRA38_GPU'", "plan.update(study='complexspinor-precast-bf16-64k'"),
        ('as ASTRA36.', 'as the prior study.'),
        ('using ASTRA36 design', 'using the prior study design'),
    ],
    'worker.py': [
        ('ALETHEIA_RESOURCE_GUARD_ACTIVE', 'RESEARCH_RESOURCE_GUARD_ACTIVE'),
        ('ALETHEIA_RESOURCE_GUARD_LOCK', 'RESEARCH_RESOURCE_GUARD_LOCK'),
        ("Path.home()/'.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py'",
         "Path.home()/'.config/research/host_resource_guard.py'"),
    ],
    'guard.sh': [
        ('$HOME/.venvs/aletheia-gpu/bin/python3', '$HOME/.venvs/research-gpu/bin/python3'),
        ('$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py',
         '$HOME/.config/research/host_resource_guard.py'),
    ],
    'reproduce.sh': [
        ('$HOME/.venvs/aletheia-gpu/bin/python3', '$HOME/.venvs/research-gpu/bin/python3'),
        ('mutate_astra38_gpu.py', 'mutate_study.py'),
    ],
}

# Files where every em dash and en dash becomes an ASCII hyphen.
DASH_SCRUB = ['publication.py', 'chart.py', 'SERVING_AND_64K_SCALING.svg']


def scrub_text(name, text):
    for old, new in SCRUB.get(name, []):
        if old not in text:
            raise SystemExit(f'scrub pattern missing in {name}: {old[:60]!r}')
        text = text.replace(old, new)
    if name in DASH_SCRUB:
        text = text.replace('—', '-').replace('–', '-')
    return text


def sanitize_preregistration(text):
    plan = json.loads(text)
    assert plan['study'] == 'ASTRA38_GPU'
    plan['study'] = 'complexspinor-precast-bf16-64k'
    plan['factorial']['test'] = plan['factorial']['test'].replace(
        'as ASTRA36.', 'as the prior study.')
    plan['long']['protocol'] = plan['long']['protocol'].replace(
        'using ASTRA36 design', 'using the prior study design')
    plan['sanitization'] = ('Public copy: internal project codenames replaced with '
                            'descriptive phrases. The byte-exact original sealed '
                            'contract hashed to '
                            '82d24569311103d126368043d83bd7e5dd6ab301dc2cf44a9c914858b9bb8b98.')
    return json.dumps(plan, indent=2, sort_keys=True) + '\n'


def sanitize_lock(text):
    lock = json.loads(text)
    validation = lock['decision'].pop('validation')
    lock['decision']['validation'] = {
        k.replace('raw/', ''): v for k, v in validation.items()}
    lock['sanitization'] = ('Public copy: raw dump path prefixes removed from '
                            'validation receipt keys. The byte-exact original '
                            'decision record hashed to '
                            '696350f619babc4cc8ac51fbc049ee3724848c85f4034386c643f436b91a0169.')
    return json.dumps(lock, indent=2, sort_keys=True) + '\n'


def device_ops_summary():
    """Compact per-(B, arm) operation counts from the 3 MB DEVICE_OPS.csv."""
    counts = {}
    with (SRC / 'DEVICE_OPS.csv').open() as handle:
        header = handle.readline().strip().split(',')
        for line in handle:
            parts = line.split(',', 2)
            key = (parts[0], parts[1])
            counts[key] = counts.get(key, 0) + 1
    out = ['B,arm,device_ops']
    for (b, arm), n in sorted(counts.items(), key=lambda kv: (int(kv[0][0]), kv[0][1])):
        out.append(f'{b},{arm},{n}')
    return '\n'.join(out) + '\n'


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    for name in SOURCES + DATA:
        src = SRC / name
        if not src.is_file():
            raise SystemExit(f'missing source file: {name}')
        text = src.read_text()
        if name == 'PREREGISTRATION.json':
            text = sanitize_preregistration(text)
        elif name == 'LOCK.json':
            text = sanitize_lock(text)
        else:
            text = scrub_text(name, text)
        (DEST / name).write_text(text)
        print(f'staged {name}')

    # Recomputed seals over the sanitized copies.
    for stem in ('PREREGISTRATION', 'LOCK'):
        digest = hashlib.sha256((DEST / f'{stem}.json').read_bytes()).hexdigest()
        (DEST / f'{stem}.sha256').write_text(f'{digest}  {stem}.json\n')
        print(f'sealed {stem}.sha256 = {digest}')

    (DEST / 'DEVICE_OPS_SUMMARY.csv').write_text(device_ops_summary())
    print('staged DEVICE_OPS_SUMMARY.csv')


if __name__ == '__main__':
    main()
