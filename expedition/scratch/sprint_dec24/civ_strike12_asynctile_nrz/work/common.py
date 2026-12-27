from pathlib import Path
f=Path("tile_common.py")
s=f.read_text().replace('LIB = ','''def family(k):
    return [name + ("_k8" if k == 8 else "") for name in ASYNC + SYNC]


TOPS = family(4) + family(8)
LIB = ''').replace('    sys.exit("yosys not found:', '''    sys.exit("yosys not found:''')
s=s.replace('    _, out = yosys(SYNTH % (" ".join(RTL), top, LIB), src)\n    m = out["n.json"]["modules"][top]', '''    base = top.removesuffix("_k8")
    k = 4 if base == top else 8
    script = SYNTH % (" ".join(RTL), base, LIB)
    if k == 8:
        script = script.replace("hierarchy", f"chparam -set K 8 {base}\\nhierarchy")
    _, out = yosys(script, src)
    m = out["n.json"]["modules"][base]''')
s+='''

if __name__ == "__main__":
    from concurrent.futures import ThreadPoolExecutor
    src = read_rtl()
    with ThreadPoolExecutor(JOBS) as pool:
        for nl in pool.map(lambda t: synth(t, src), TOPS):
            save(nl)
            print(nl["top"], len(nl["cells"]), dict(sorted(Counter(c[0] for c in nl["cells"]).items())))
'''
f.write_text(s)
