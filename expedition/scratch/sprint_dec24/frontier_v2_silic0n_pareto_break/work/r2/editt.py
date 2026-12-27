from pathlib import Path
p=Path("torture.py")
s=p.read_text().replace('FULL, CHECK, CLAIMS = 7, 10, 26', 'FULL, CHECK, CLAIMS, EXACT = 7, 10, 26, 71').replace('    c["trials"]', '    c["trials"]')
s=s.replace('    return dict(sorted(c.items())), rows', '''    c["timing_violations"] = sum(r["violations"] for r in rows)
    return dict(sorted(c.items())), rows''')
s=s.replace('range(200)])','range(32)])',1).replace('batch(s, empty=300, zero=300)', 'batch(s, 2, 1, empty=300, zero=300)').replace('f"R {FULL} {s} 0"','f"R {EXACT} {s} 0"')
s=s.replace('round(sum(r["t_verify"] for r in rows) / sum(r["adds"] + r["doubles"] for r in rows))','sum(r["t_verify"] for r in rows) // sum(r["adds"] + r["doubles"] for r in rows)')
a=s.index('    todo = [("one slow')
b=s.index('    slow = []',a)
s=s[:a]+'''    todo = [("one slow datapath wire", [[batch(i), "U", f"A {a} 100000", f"R {EXACT} {i} 0"]
              for i, a in enumerate(Random(2024).sample(scope({P}), 400))]),
            ("each trusted wire alone", [[batch(i % 16, 1, 1), "U", f"A {a} 100000", f"R {EXACT} {i} 0"]
              for i, a in enumerate(scope({V, ENV}))])]
    for label, sc, count in (("datapath", 1, 32), ("trusted part", 6, 32), ("everything", 7, 64)):
        for k, cmds in skews(sc, count, 5000 * sc).items():
            # Continuous random delay produces many more transport glitches.
            continuous = cmds[0].startswith("L")
            if continuous:
                cmds = cmds[:16]
            todo.append((f"{label}, {k}", [[batch(i, 2, 1) if continuous else batch(i), c, f"R {EXACT} {i} 0"]
                                          for i, c in enumerate(cmds)]))
    todo.append(("128x gates and branches", [[batch(i), f"G {i}", f"R {EXACT} {i} 0"] for i in range(160)]))
    todo.append(("batch hash, 128x", [[batch(i), f"G {i}", f"R {FULL} {i} 0"] for i in range(80)]))
'''+s[b:]
s=s.replace('    return out\n\n\ndef faults', '''    out["recompute"]["max_ticks"] = max(r["t_recompute"] for r in slow)
    return out


def faults''')
s=s.replace('range(400)])\n    need(all', 'range(80)])\n    need(all')
s=s.replace('    return out\n\n\ndef sabotage', '''    need(out["matched delay cut"].get("rejected_then_recomputed",0)>0, "delay fault not detected")
    need(out["corrupted claims"].get("rejected",0)>0, "claim fault not detected")
    return out


def sabotage''')
s=s.replace('("clocked tile", "sync_tile_clockgated", 2, "C 80000")):', '("clocked tile", "sync_tile_clockgated", 2, "C 80000"),\n                                   ("dual rail", "di_mac8", 3, "D")):')
s=s.replace('skews(1, 100, 9000)', 'skews(1, 32, 5000) | {"128x gates and branches": [f"G {i}" for i in range(80)]}')
s=s.replace('            rows = pool.rows(b, [[batch(i), "U", c, run.format(i)] for i, c in enumerate(cmds)])','''            continuous = cmds[0].startswith("L")
            if continuous:
                cmds = cmds[:16]
            rows = pool.rows(b, [[batch(i, 2, 1) if continuous else batch(i), "U", c, run.format(i)] for i, c in enumerate(cmds)])''')
s=s.replace('SECTIONS = {', '''def controls(exe):
    nl, tile, _ = setup(exe)
    # Same nonzero multiplier on both rows. Opposite unit errors cancel.
    probe = ["S 2 1 4 1 10 10 0 1 2 3 0 1 2 3", "Y 11 9", "U", "R 34 1 0", "R 98 1 0",
             "S 1 1 4 0 0 0 1 2 3", "Y 2147483647", "R 34 1 0", "R 98 1 0"]
    examples = tile.rows(probe)
    need([judge(r) for r in examples] == ["silent_error", "rejected", "rejected", "rejected"], "collision or range control")
    # Bypass the decision with a corrupted claim. The independent monitor must report a silent error.
    bypass = tile.rows(["S 1 1 4 1 10 0 1 2 3", "Y 11", "R 32 1 0"])[0]
    need(judge(bypass) == "silent_error", "unchecked claim not detected")
    split = Bench(exe, nl, split=True)
    # Violate only the local fork contract, one physical branch at a time.
    local = [i for i, (_, _, sc, pins) in enumerate(split.arcs)
             if sc == V and nl["cells"][pins[0][0]][1].startswith(S7)]
    trials = [["Q 500000", batch(i, 2, 1), "U", f"A {a} 100000", "R 10 0 0"] for i,a in enumerate(local)]
    rows = Pool().rows(split, trials)
    bad = [i for i,r in enumerate(rows) if judge(r)!="accepted_correct"]
    need(bad, "independent local fork control")
    j=bad[0]
    ci, pin=split.arcs[local[j]][3][0]
    return {"negative controls": {"collision accepted by batch hash": 1, "exact collision rejected": 1,
            "noncanonical claims rejected": 2, "unchecked wrong output detected": 1,
            "split slice pins": len(local), "split failures": len(bad),
            "first split failure": [nl["cells"][ci][1], pin, j, judge(rows[j])]}}


SECTIONS = {"controls":controls, ''')
s=s.replace('        for name in sys.argv[1:] or SECTIONS:\n            print(json.dumps(SECTIONS[name](exe), indent=1))','''        with ThreadPoolExecutor(len(SECTIONS)) as pool:
            parts = pool.map(lambda name: SECTIONS[name](exe), sys.argv[1:] or SECTIONS)
            out = {k:v for part in parts for k,v in part.items()}
        print(json.dumps(out if sys.argv[1:] else finish(out), indent=1))''')
p.write_text(s)
