#!/usr/bin/env python3
"""Build the staged study directory: copy, scrub, synthesize summaries."""
import csv
import hashlib
import json
import re
import statistics
import sys
from collections import Counter, defaultdict
from decimal import Decimal as D
from pathlib import Path

SRC = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k')
DST = Path.home() / '.cache/pr_stage/kernels-spanconf-256k/studies/complexspinor-span-confidence-256k'

CSV_FILES = ['ARCHIVE.csv', 'CONTINUITY.csv', 'CPU_REFERENCE.csv', 'CUTS.csv',
             'DECOMPOSITION.csv', 'DISJOINT.csv', 'DISTRACTORS.csv', 'FIT.csv',
             'FREEZE.csv', 'G5.csv', 'GRIDS.csv', 'HISTOGRAM.csv', 'LONG.csv',
             'LONG_SEEDS.csv', 'OCCUPANCY.csv', 'ONLINE.csv', 'OVERFLOW.csv',
             'OVERWRITE.csv', 'PARITY.csv', 'POOLED.csv', 'PREFILL.csv',
             'PROBES.csv', 'SCORES.csv', 'SERVING.csv', 'SPLITS.csv',
             'SUPPRESSION.csv', 'TIMING.csv', 'VALIDATION.csv',
             'VALIDATION_GATE.csv', 'WORKERS.csv', 'WORKER_ENERGY.csv']
JSON_FILES = ['DECISIONS.json', 'LOCK.json', 'TEST_OPEN.json']
SEAL_FILES = ['LOCK.sha256']
SRC_FILES = ['archive.py', 'audit_grid.py', 'audit_long.py', 'audit_perf.py',
             'audit_stress.py', 'bulk.py', 'challenges.py', 'chart.py',
             'context42.py', 'dataio.py', 'decode.py', 'design.py', 'devdata.py',
             'fused.py', 'inference.py', 'instrument.py', 'kernel_scan.py',
             'ladder.py', 'lengths.py', 'lock.py', 'margin.py', 'memory.py',
             'models.py', 'open_test.py', 'precast.py', 'precision.py',
             'probes.py', 'prose.py', 'publication.py', 'rebuild.py',
             'reference.py', 'register.py', 'replay.py', 'retrieval.py',
             'router.py', 'seal.py', 'serving.py', 'stimuli.py', 'storage.py',
             'stress.py', 'timing.py', 'validate.py', 'worker.py',
             'nl5_spanconf.cu', 'compile.sh', 'compiler_reference.sh',
             'guard.sh', 'instrument.sh', 'publish.sh', 'reproduce.sh',
             'remaining.sh']
OTHER_FILES = ['SPAN_CONFIDENCE_256K.svg']

# Ordered scrub rules: (pattern, replacement). Longest/most specific first.
SCRUB = [
    (r'verify_astra42_gpu', 'verify_study'),
    (r'mutate_astra42_gpu', 'mutate_study'),
    (r"\$HOME/\.venvs/aletheia-gpu/bin/python3", 'python3'),
    (r"\$HOME/\.gemini/config/plugins/aletheia-research/scripts/host_resource_guard\.py",
     'tools/host_resource_guard.py'),
    (r"Path\.home\(\)/'\.gemini/config/plugins/aletheia-research/scripts/host_resource_guard\.py'",
     "ROOT/'tools/host_resource_guard.py'"),
    (r'ALETHEIA_RESOURCE_GUARD', 'RESOURCE_GUARD'),
    (r'astra42_gpu_span_confidence_256k', 'complexspinor_span_confidence_256k'),
    (r'astra40_gpu_priority_eviction_128k', 'prior_priority_eviction_128k'),
    (r'astra38_gpu_precast_pareto_64k', 'prior_precast_pareto_64k'),
    (r'ASTRA-42-GPU', 'SPANCONF-256K'),
    (r'ASTRA-42', 'SPANCONF-256K'),
    (r'ASTRA42_GPU_REPORT\.md', 'REPORT.md'),
    (r'ASTRA42_GPU', 'SPANCONF_256K'),
    (r'ASTRA42', 'SPANCONF256K'),
    (r'astra42_gpu', 'spanconf_256k'),
    (r'astra42', 'spanconf256k'),
    (r'ASTRA-40', 'the prior 128K study'),
    (r'ASTRA40', 'prior128K'),
    (r'astra40', 'prior128k'),
    (r'ASTRA-38', 'the prior 64K study'),
    (r'ASTRA38', 'prior64K'),
    (r'astra38', 'prior64k'),
    ('—', '-'),
    ('–', '-'),
]


def scrub(text):
    for pat, rep in SCRUB:
        text = re.sub(pat, rep, text)
    return text


def sha256_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read_csv(p):
    with open(p, newline='') as h:
        return list(csv.DictReader(h))


def main():
    DST.mkdir(parents=True, exist_ok=True)
    # 1. Copy CSVs (verbatim; they contain no forbidden patterns).
    for name in CSV_FILES:
        text = (SRC / name).read_text()
        (DST / name).write_text(scrub(text))
    # 2. Copy JSONs with scrub; PREREGISTRATION gets a sanitization note.
    for name in JSON_FILES:
        (DST / name).write_text(scrub((SRC / name).read_text()))
    for name in SEAL_FILES:
        (DST / name).write_text(scrub((SRC / name).read_text()))
    prereg_orig_sha = sha256_file(SRC / 'PREREGISTRATION.json')
    prereg = json.loads(scrub((SRC / 'PREREGISTRATION.json').read_text()))
    prereg['sanitization'] = (
        'Public release copy. Internal study codenames, host paths and tool '
        'names were replaced with neutral labels; no protocol, threshold or '
        'result field was altered. Original registered file SHA-256: '
        + prereg_orig_sha)
    (DST / 'PREREGISTRATION.json').write_text(
        json.dumps(prereg, indent=2, sort_keys=True) + '\n')
    (DST / 'PREREGISTRATION.sha256').write_text(
        sha256_file(DST / 'PREREGISTRATION.json') + '  PREREGISTRATION.json\n')
    # 3. Copy source files with scrub.
    for name in SRC_FILES + OTHER_FILES:
        (DST / name).write_text(scrub((SRC / name).read_text()))
    # 4. DEVICE_OPS_SUMMARY.csv from raw DEVICE_OPS.csv.
    ops = read_csv(SRC / 'DEVICE_OPS.csv')
    groups = defaultdict(list)
    for r in ops:
        groups[(r['arm'], r['B'])].append(r)
    out_rows = []
    total_rows = 0
    for (arm, b), rs in sorted(groups.items(), key=lambda kv: (int(kv[0][1]), kv[0][0])):
        ns = sorted(D(r['ns']) for r in rs)
        n = len(ns)
        med = ns[n // 2] if n % 2 else (ns[n // 2 - 1] + ns[n // 2]) / 2
        out_rows.append({
            'arm': arm, 'B': b, 'device_op_rows': n,
            'distinct_operations': len(set(r['operation'] for r in rs)),
            'ns_min': ns[0], 'ns_median': med, 'ns_max': ns[-1],
            'ns_total': sum(ns)})
        total_rows += n
    all_ns = sorted(D(r['ns']) for r in ops)
    n_all = len(all_ns)
    med_all = all_ns[n_all // 2] if n_all % 2 else (all_ns[n_all // 2 - 1] + all_ns[n_all // 2]) / 2
    out_rows.append({'arm': 'ALL', 'B': 'ALL', 'device_op_rows': total_rows,
                     'distinct_operations': len(set(r['operation'] for r in ops)),
                     'ns_min': all_ns[0], 'ns_median': med_all,
                     'ns_max': all_ns[-1], 'ns_total': sum(all_ns)})
    cols = ['arm', 'B', 'device_op_rows', 'distinct_operations', 'ns_min',
            'ns_median', 'ns_max', 'ns_total']
    with open(DST / 'DEVICE_OPS_SUMMARY.csv', 'w', newline='') as h:
        w = csv.DictWriter(h, fieldnames=cols, lineterminator='\n')
        w.writeheader()
        for r in out_rows:
            w.writerow({k: (str(v) if not isinstance(v, D) else format(v, 'f')) for k, v in r.items()})
    # 5. PR_SUMMARY.csv from raw PR.csv.
    pr = read_csv(SRC / 'PR.csv')
    val = {(r['seed'], r['name']): r for r in read_csv(SRC / 'VALIDATION.csv')}
    lock = json.loads((SRC / 'LOCK.json').read_text())
    pgroups = defaultdict(list)
    for r in pr:
        pgroups[(r['seed'], r['name'])].append(r)
    prows = []
    for (seed, name), rs in sorted(pgroups.items()):
        v = val[(seed, name)]
        exact_total = int(v['exact'])
        tau = D(v['tau'])
        pts = sorted(rs, key=lambda r: D(r['score']), reverse=True)
        # Operating point at the locked threshold: last point with score >= tau.
        tp = fp = None
        for r in pts:
            if D(r['score']) >= tau:
                tp, fp = int(r['tp']), int(r['fp'])
            else:
                break
        best_f1 = D(-1); best = None
        prev_recall = D(0)
        auc = D(0)
        for r in pts:
            p, rec = D(r['precision']), D(r['recall'])
            auc += (rec - prev_recall) * p
            prev_recall = rec
            if p + rec > 0:
                f1 = 2 * p * rec / (p + rec)
                if f1 > best_f1:
                    best_f1, best = f1, (p, rec, D(r['score']))
        prows.append({
            'seed': seed, 'name': name, 'points': len(rs),
            'exact_total': exact_total, 'prose_total': int(v['prose']),
            'min_score': min(D(r['score']) for r in rs),
            'max_score': max(D(r['score']) for r in rs),
            'val_auc': D(v['auc']), 'val_ap': D(v['ap']),
            'pr_auc_step': auc, 'f1_max': best_f1,
            'f1_score': best[2], 'f1_precision': best[0], 'f1_recall': best[1],
            'tau': tau, 'tp_at_tau': tp, 'fp_at_tau': fp,
            'precision_at_tau': D(tp) / D(tp + fp),
            'recall_at_tau': D(tp) / D(exact_total)})
    pcols = ['seed', 'name', 'points', 'exact_total', 'prose_total', 'min_score',
             'max_score', 'val_auc', 'val_ap', 'pr_auc_step', 'f1_max',
             'f1_score', 'f1_precision', 'f1_recall', 'tau', 'tp_at_tau',
             'fp_at_tau', 'precision_at_tau', 'recall_at_tau']
    with open(DST / 'PR_SUMMARY.csv', 'w', newline='') as h:
        w = csv.DictWriter(h, fieldnames=pcols, lineterminator='\n')
        w.writeheader()
        for r in prows:
            w.writerow({k: (format(v, 'f') if isinstance(v, D) else v) for k, v in r.items()})
    # 6. RAW_OMISSIONS_PROVENANCE.json
    prov = {
        'omitted_raw_files': [
            {'file': 'DEVICE_OPS.csv', 'rows': len(ops),
             'sha256': sha256_file(SRC / 'DEVICE_OPS.csv'),
             'bytes': (SRC / 'DEVICE_OPS.csv').stat().st_size,
             'summary': 'DEVICE_OPS_SUMMARY.csv',
             'reason': 'Per-operation CUPTI trace; compact per-arm per-batch aggregates shipped instead.'},
            {'file': 'PR.csv', 'rows': len(pr),
             'sha256': sha256_file(SRC / 'PR.csv'),
             'bytes': (SRC / 'PR.csv').stat().st_size,
             'summary': 'PR_SUMMARY.csv',
             'reason': 'Per-score precision-recall points; per-policy operating points and PR-AUC/F1 checkpoints shipped instead.'},
        ],
        'excluded_directories': ['raw/', 'build/', '.cache/', 'snapshots/'],
        'excluded_patterns': ['*.log', 'BRIEF_*.md', '__pycache__/', '*.pyc',
                              '*.pt', '*.pth', '*.bin', '*.safetensors', '*.onnx',
                              '*.gguf', '*.ckpt', '*.npz', '*.npy'],
        'weights': 0,
    }
    (DST / 'RAW_OMISSIONS_PROVENANCE.json').write_text(
        json.dumps(prov, indent=2, sort_keys=True) + '\n')
    print('staged files:', len(list(DST.iterdir())))
    print('prereg orig sha:', prereg_orig_sha)
    print('device ops rows:', total_rows, 'pr rows:', len(pr))


main()
