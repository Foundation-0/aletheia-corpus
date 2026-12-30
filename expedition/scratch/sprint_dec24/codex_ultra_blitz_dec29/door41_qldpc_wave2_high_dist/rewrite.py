from pathlib import Path
p=Path("verify_door41_qldpc.py")
s=p.read_text().replace("for the six staged","for the staged")
def repl(a,b,v):
 global s
 i=s.index(a);j=s.index(b,i)
 s=s[:i]+v+'\n\n'+s[j:]
repl('EXPECTED = {','def require','EXPECTED = {}')
repl('def exact(','def graph_layer',Path('exact.tmp').read_text())
repl('        gates = [','        expected.append(start)',Path('skeleton.tmp').read_text())
s=s.replace('order.extend(a + r for a in anc)','order.extend(xf+zf)')
s=s.replace('wanted[(t + m,)] = 1 << (m + j)','for h in range(flags):\n                    u=m+j*flags+h\n                    wanted[(rep*stride+u,)] = 1 << u')
s=s.replace('[[j, doc["n"] + j] for j in range(len(rows))]', '[[j, doc["n"] + j*route["flags"]+h] for j in range(len(rows)) for h in range(route["flags"])]')
s=s.replace('# Each flag is a degree-one neighbor of its own check on plane 0.','# Each private flag is a leaf on plane 0.')
s=s.replace('len(route["schedule"]) + 2 * route["flags"]','len(route["schedule"])')
s=s.replace('HOME / "pr_staging"', 'HOME')
s=s.replace('"lighter_supports_checked": count','"enumeration": count')
repl('    # For flagged d=5','    return {\n        "d_circ"',Path('collapse.tmp').read_text())
repl('        "pair_tests":','        "witness": witness,','        "projection": audit,')
s=s.replace('    table = {0:0}', '    table = {0:0}')
p.write_text(s)
