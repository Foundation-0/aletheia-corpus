from pathlib import Path
f=Path('stress.py')
s=f.read_text().replace('import ASYNC, COMB, HERE, HOLD, JOBS, MIS, SETUP, SYNC, load, loads, need','import COMB, HERE, JOBS, MIS, family, load, loads, need, topo')
s=s.replace('TYPES =', '''def configure(width):
    global ASYNC, SYNC, K
    K = width
    ASYNC, SYNC = family(K)[:2], family(K)[2:]
    energy.configure(K)


configure(4)
TYPES =''')
s=s.replace('        ctl = {','''        enables = [nets[b] for b in nl["names"]["en"]] if not sync else []
        w += [len(enables)] + enables
        ctl = {''')
s=s.replace('        return [x.split() for x in r.stdout.splitlines()]','''        rows = [x.split() for x in r.stdout.splitlines()]
        need(len(rows) == sum(2 if x == "N" else int(x[0] in "RCM") for x in lines), "missing simulation output")
        return rows''')
s=s.replace('range(4)', 'range(K)').replace('m = rng.randrange(16)', 'm = rng.randrange(1 << K)').replace('z = rng.randrange(4)','z = rng.randrange(K)').replace('[0] * 4','[0] * K').replace('[255] * 4','[255] * K')
s=s.replace('range(401)', 'range(401)').replace('4 * len(tokens)', '6 * len(tokens)').replace('else 4 * (len', 'else 6 * (len').replace('interior adds 4','interior adds 6')
s=s.replace('        out[top] = {"settled"', '        need(got == want, f"{top} settled {got} vs {want}")\n        out[top] = {"settled"')
s=s.replace('An upper bound on glitch energy.', 'Coincident combinational arrivals are grouped.').replace('for kind in range(K)', 'for kind in range(4)')
s=s.replace('    size = [n for n in range(44, 63)]','    size = [n for n in range(46 + 2*(K-4), 63 + 10*(K//8))]').replace('    ratios = [1000, 1100, 1200, 1276, 1277, 1300, 1500, 2000, 3000, 10000, 100000]', '    ratios = [1000, 1100, 1200, 1276, 1277, 1300, 1500, 2000, 3000, 10000, 100000]')
s=s.replace('        out[top] = {"zero": r["zero_max"] / 1000, "live": r["live_max"] / 1000}', '        need(r["error"] == "ok" and r["violations"] == 0, "latency replay")\n        out[top] = {"zero": r["zero_max"] // 1000, "live": r["live_max"] // 1000}')
s=s.replace('    need(sum(o["tokens"] for o in out.values()) >= 10000, "campaign size")', '        need(o["runs"] == 72 and o["tokens"] == o["zero"] + o["live"] == 7200 and min(o["zero"],o["live"]) > 0, "campaign size")')
s=s.replace('    return out\n\n\ndef latency', '''    arrival = 49 + 2*(K-4)
    need(out["unit"][arrival] == "clean" and out["unit"][arrival-1] != "clean" and
         out["unit"][arrival-2] == "accumulator_value" and out["corner"][size[-1]] == "clean", "critical replay")
    need(out["one_slow_arc"][99000][0] > 0, "no skew failures")
    return out


def latency''')
i=s.index('        with open(os.path.join(HERE, "FORMAL.json"))')
s=s[:i]+'''        out = {}
        for width in (4, 8):
            configure(width)
            with open(os.path.join(HERE, "FORMAL.json")) as f:
                w = json.load(f)["critical"][ASYNC[1]]["witness"]
            parts = {"crosscheck": lambda: crosscheck(exe), "glitch_energy": lambda: glitches(exe, pool),
                     "campaign": lambda: campaign(exe, pool), "bounds": lambda: bounds(exe, pool, w),
                     "latency": lambda: latency(exe), "mutations": lambda: mutations(exe, pool)}
            want = sys.argv[1:] or list(parts)
            out[width] = {k: parts[k]() for k in want}
        print(json.dumps(out, sort_keys=True, indent=1))
'''
f.write_text(s)
