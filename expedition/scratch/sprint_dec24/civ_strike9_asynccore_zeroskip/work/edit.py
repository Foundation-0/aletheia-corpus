p='di_zeroskip_mac8.sv'
s=open(p).read().replace('// Define ZEROSKIP_RX and read netlists/*_rx.sv to use the receiver-protected mapping.  The\n// unguarded logic below is the input to that mapping and assumes isochronic forks.', '''// Build with both netlists/*_rx.sv. Default is the checked receiver mapping.
// ZEROSKIP_MAP is private to the mapping pass. It contains unbound timing directives.
// Bind c2 and di_rx as atomic library cells. The feedback model is for simulation
// and cost characterization only. Hold spacer to quiescence before first use.
\x60ifndef ZEROSKIP_MAP
  \x60define ZEROSKIP_RX
\x60endif
\x60ifdef SYNTHESIS
  \x60ifndef ZEROSKIP_MAP
    \x60define ZS_ATOMIC
  \x60endif
\x60endif''')
s=s.replace('(* keep_hierarchy *)\nmodule','\x60ifdef ZS_ATOMIC\n(* blackbox *)\n\x60endif\n(* keep_hierarchy *)\nmodule')
s=s.replace('  assign q = (a & b)',"\x60ifndef ZS_ATOMIC\n  assign q = (a & b)").replace('  wire ia, ib;', '\x60ifndef ZS_ATOMIC\n  wire ia, ib;')
s=s.replace('endmodule','\x60endif\nendmodule',2)
open(p,'w').write(s)
p='yosys_verify_zeroskip.py'
s=open(p).read()
s=s.replace('THEOREMS.md','METHODS.md').replace(', a sibling YoWASP environment','')
s=s[:s.index('JOBS =')] + '''JOBS = min(4, max(1, int(os.environ.get("ZEROSKIP_JOBS", "3"))))
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1")
if hasattr(os, "sched_setaffinity"):
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
''' +s[s.index('FAILURES ='):]
s=s[:s.index('    near =')] +s[s.index('    for c in (os.environ'):]
s=s.replace(', os.path.abspath(near)','').replace('-DSYNTHESIS %s','-DSYNTHESIS -DZEROSKIP_MAP %s').replace('-DZEROSKIP_RX %s','%s')
s=s.replace('    anchors = []','''    if top == DI[0]:
        nl["cuts"] = {k: v["bits"] for k, v in m["netnames"].items() if
                      re.fullmatch(r"t|cy|wp[0-3]|w[xc]\\[[0-4]\\]|ws|wr", k)}
    anchors = []''')
s=s.replace('    every = [(a, b, 0, tag_of(a, b)) for a in range(256) for b in range(256)]','    every = sample_ops(8192, 37)')
s=s.replace('    for q in signals[part:part + ACK]:','    for q in signals[part:part + ACK]:')
s=s.replace('    signals = [q for q in', '''    for q in env:
        if any((q, r) not in local for r in readers[q]):
            problems.append("unprotected endpoint fork")
    signals = [q for q in''')
s=s.replace('used |= {owner[p] for p in seen | {q} if p in owner}', 'used |= {owner[p] for p in seen | {q} if p in owner}')
s=s.replace('sorted({g[1] for g in part})','sorted({g[1] for g in part})')
open(p,'w').write(s)
