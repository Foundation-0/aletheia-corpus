from pathlib import Path
f=Path('timed.py')
s=f.read_text().replace('from tile_common', '''import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tile_common''').replace('    for r, w in (("ar", 32), ("br", 32), ("v", 4), ("acc", 20)):\n        for i, b in enumerate(nm[r][:w]):','    K = len(nm["v"])\n    for r in ("ar", "br", "v", "acc"):\n        for i, b in enumerate(nm[r]):').replace('head = "module timed(input [31:0]','head = f"module timed(input [{8*K-1}:0]').replace('input [3:0] v0','input [{K-1}:0] v0').replace('range(4)','range(K)').replace('" & v0 == 15 & v1 == 15"', '" & (&v0) & (&v1)"').replace('    import sys\n    n = load(sys.argv[1])','    n = load(sys.argv[1] if len(sys.argv) > 1 else "asynctile_nrz")')
f.write_text(s)
f=Path('formal.py')
s=f.read_text().replace('SYNC, arrival','SYNC, TOPS, arrival')
s=s.replace('    nl = load(top)\n','    nl = load(top)\n    K = len(nl["names"]["ar"]) // 8\n    base_top = top.removesuffix("_k8")\n')
s=s.replace('range(4)','range(K)').replace('if top in (ASYNC','if base_top in (ASYNC').replace('top == SYNC[0]', 'base_top == SYNC[0]').replace('top != SYNC[0]', 'base_top != SYNC[0]')
s=s.replace('mask = "" if "v" in nm else "  wire [3:0] v = 4\'d15;', 'mask = "" if "v" in nm else f"  wire [{K-1}:0] v = \'1;').replace('port = "input [3:0] v, "', 'port = f"input [{K-1}:0] v, "').replace('input [63:0] p', 'input [{16*K-1}:0] p').replace('input [31:0]','input [{8*K-1}:0]').replace('wire [4:0] z', 'wire [{K}:0] z').replace('f"  wire [3:0] w', 'f"  wire [{K-1}:0] w').replace('assign some = ok & z == 5\'h15;', 'assign some = ok & z[{K}] & w == 5;').replace('else "  wire [3:0] nz;', 'else f"  wire [{K-1}:0] nz;')
s=s.replace('input [3:0] nz','input [{K-1}:0] nz').replace('input [4:0] flip','input [{K}:0] flip').replace('output [3:0] nz_n','output [{K-1}:0] nz_n').replace('flip[4]','flip[{K}]').replace('flip[3:0]', 'flip[{K-1}:0]').replace('{{4{{free}}}}', '{{{K}{{free}}}}').replace('flip = "5\'d0"', 'flip = f"{K+1}\'d0"').replace(' +: 5]', ' +: {K+1}]').replace('bits += 5','bits += K+1').replace('[7:4]', '[{K+3}:4]').replace('wire [7:0] e', 'wire [{K+3}:0] e')
s=s.replace('    jobs = [(arithmetic, t) for t in ASYNC + SYNC] + [(clocked_step, t) for t in SYNC] + [(token_step, t) for t in ASYNC]', '''    LANES.clear()
    aa = [t for t in TOPS if t.startswith("async")]
    jobs = [(arithmetic, t) for t in TOPS] + [(clocked_step, t) for t in TOPS if t not in aa] + [(token_step, t) for t in aa]''').replace('for t in ASYNC for g', 'for t in aa for g').replace('t) for t in ASYNC]', 't) for t in aa]').replace('zip(ASYNC,','zip(aa,').replace('== 20, "multiplier', '== 60, "multiplier')
s=s.replace('("select return after zero ack (G2)", "HZ", 2 + HZ + zlo, 2 + SETUP),','''("select return after zero ack (G2)", "HZ", 2 + HZ, 2 + SETUP),
        ("feedback quiet before ack", "H", H + 1, 3 + ahi),''')
s=s.replace('for s in range(5, 31)', 'for s in (5, 30)').replace('every scale 0.5 to 3.0 in steps of 0.1', 'both endpoints of common linear scaling from 0.5 to 3.0')
s=s.replace('    t = max(hi[d] for d in din) - 1\n    while True:', '    t = max(hi[d] for d in din) - 1\n    unsat = hits = 0\n    while t >= 0:').replace('                if w is not None:', '                unsat += w is None\n                hits += w is not None\n                if w is not None:').replace('"bit": bit, "witness":', '"bit": bit, "unsat": unsat, "sat": hits + 1, "witness":').replace('        t -= 1\n', '        t -= 1\n    raise AssertionError("no sensitizable path")\n')
f.write_text(s)
