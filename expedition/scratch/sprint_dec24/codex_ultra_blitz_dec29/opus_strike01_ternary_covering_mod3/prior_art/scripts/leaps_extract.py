import sys, re, subprocess, json
S, W = sys.argv[1], sys.argv[2]
def text(path):
    return subprocess.run([sys.executable, '-I', S + '/html2text.py', path], capture_output=True, text=True).stdout
out = []
for n in range(6, 15):
    for R in (1, 2, 3):
        t = text(f'{W}/leaps_const_covering-code-3-{n}-{R}.html')
        m = re.search(r'Value: \$(\d+)\$', t)
        if m:
            lo = hi = int(m.group(1))
        else:
            lo = int(re.search(r'Lower bound:\s*\$(\d+)\$', t).group(1))
            hi = int(re.search(r'Upper bound:\s*\$(\d+)\$', t).group(1))
        hist = t.split('History', 1)[1].split('Superseded certificates')[0]
        rows = re.split(r'\n \| (\d{4}(?:-\d\d(?:-\d\d)?)?|undated)\n', hist)
        recs = []
        for i in range(1, len(rows) - 1, 2):
            date, body = rows[i], rows[i + 1]
            bm = re.search(r'\$\\(ge|le) (\d+)\$', body)
            if not bm: continue
            kind, val = bm.group(1), int(bm.group(2))
            lines = [l.strip() for l in body.split('\n')]
            lines = [l for l in lines if l and l != '|' and not l.startswith('$') and not re.fullmatch(r'\([\d,]+\)', l)]
            badge = [l for l in lines if l in ('Lean proof', 'Checked construction', 'Attested')]
            src = [l for l in lines if l not in ('Lean proof', 'Checked construction', 'Attested')]
            recs.append(dict(date=date, kind=kind, val=val, src=' '.join(src), badge=','.join(badge)))
        lsrc = [r for r in recs if r['kind'] == 'ge' and r['val'] == lo]
        usrc = [r for r in recs if r['kind'] == 'le' and r['val'] == hi]
        out.append(dict(n=n, R=R, lower=lo, upper=hi, lower_src=lsrc[0] if lsrc else None, upper_src=usrc[0] if usrc else None))
json.dump(out, sys.stdout, indent=1, ensure_ascii=False)
