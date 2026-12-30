#!/usr/bin/env python3
"""Zero-leak scan for the staged study directory. Exits nonzero on any hit."""
import re
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
    '[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels_precast_64k/studies/complexspinor-precast-bf16-64k')

INTERNAL_IDS = ['ASTRA', 'OPUS', 'CLAUDE', 'CODEX', 'GEMINI', 'VIBE', 'MISTRAL',
                'SWARM', 'EXP-Q', 'LPI-', 'SOP-', 'CS-', 'AUDIT-', 'kaizen',
                'aletheia', 'sprint_dec', 'codex_ultra_blitz']
FORBIDDEN_SUFFIXES = ('.npz', '.npy', '.pt', '.pth', '.bin', '.safetensors',
                      '.onnx', '.so', '.o', '.a', '.cubin', '.ptx', '.ttir',
                      '.ttgir', '.llir', '.gz', '.log', '.pyc')
FORBIDDEN_DIRS = {'build', 'inputs', 'raw', 'snapshots', 'weights',
                  '__pycache__', '.cache'}
PROSE_EXT = {'.md', '.json', '.csv', '.svg', '.sh', '.cu', '.sha256', '.txt'}

hits = []
files = sorted(p for p in ROOT.rglob('*') if p.is_file())
for path in files:
    rel = path.relative_to(ROOT).as_posix()
    lower = rel.lower()
    if lower.endswith(FORBIDDEN_SUFFIXES):
        hits.append(f'forbidden suffix: {rel}')
    if set(rel.split('/')) & FORBIDDEN_DIRS:
        hits.append(f'forbidden dir: {rel}')
    try:
        text = path.read_text()
    except UnicodeDecodeError:
        hits.append(f'non-text file: {rel}')
        continue
    for pattern, label in ((r'/home/\S+', 'host home path'),
                           (r'/Users/\S+', 'host users path')):
        for m in re.finditer(pattern, text):
            hits.append(f'{label} in {rel}: {m.group(0)[:60]}')
    for ident in INTERNAL_IDS:
        for m in re.finditer(re.escape(ident), text, re.IGNORECASE):
            hits.append(f'internal id {ident} in {rel}: ...{text[max(0,m.start()-30):m.end()+30]!r}...')
    for dash, label in (('\u2014', 'em dash'), ('\u2013', 'en dash')):
        if dash in text:
            hits.append(f'{label} in {rel}')
    if path.suffix.lower() in PROSE_EXT:
        for m in re.finditer(r'@[A-Za-z0-9_]+', text):
            hits.append(f'@-mention in {rel}: {m.group(0)}')
    elif path.suffix == '.py':
        for i, line in enumerate(text.splitlines(), 1):
            stripped = line.lstrip()
            if stripped.startswith('@'):
                continue  # decorator, allowed per repo precedent
            for m in re.finditer(r'@[A-Za-z0-9_]+', line):
                hits.append(f'@-mention in {rel}:{i}: {m.group(0)}')

if hits:
    print(f'FAIL: {len(hits)} leak hit(s)')
    for h in hits[:50]:
        print(' ', h)
    sys.exit(1)
print(f'CLEAN: {len(files)} files scanned, 0 leaks, '
      f'{sum(p.stat().st_size for p in files)} bytes total')
