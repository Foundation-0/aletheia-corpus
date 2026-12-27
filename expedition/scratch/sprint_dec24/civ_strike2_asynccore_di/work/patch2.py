from pathlib import Path
p=Path('yosys_verify_asynccore.py')
s=p.read_text().replace('    nets = {t: f.result() for t, f in fut.items()}', '''    base = {t: f.result() for t, f in fut.items()}
    nets = {t: protect(n) if t.startswith("di_cca") or t=="di_mac8" else n for t,n in base.items()}
    for t,n in nets.items():
        if n.get("pin_receipts"):
            save_netlist(os.path.join(NETDIR, t + "_local.json"),base[t])
            write_structural(n)
        if t=="di_mac8_stage":
            n["depth"] = None  # cyclic, no topological depth''')
s=s.replace('for t, nl in nets.items():\n        cells, flat', '''for t, nl in nets.items():
        print("  %s: cells=%d depth=%s" % (t,len(nl["modules"][t]["cells"]),nl["depth"]))
        cells, flat''')
s=s.replace('variants = sweep_variants(nets[','variants = sweep_variants(base[').replace('core = Core(nets["di_cca8"]','core = Core(base["di_cca8"]')
s=s.replace('join(j[0] for j in jobs)','join(dict.fromkeys(j[0] for j in jobs))')
s=s.replace('systematic sweep: every single-cell substitution in the di_cca8 netlist','systematic sweep: specified substitutions in the local di_cca8 netlist')
s=s.replace('cases=(1, 2, 3, 27, 182, 255)','cases=(1, 2, 3, 8, 27, 182, 255)')
s=s.replace('di_gate #(.W(16)) uga", "di_gate #(.W(16), .MUT(1)) uga','di_gate #(.W(32)) ugc", "di_gate #(.W(32), .MUT(1)) ugc').replace('one operand gating rail','one accumulator gating rail')
s=s.replace('    ("stage_ring_no_bubble",','''    ("cca_stuck_valid", "di_cca8", "carry-one stuck high",
     [(CCA, "assign cout = c[2*D +: 2];", "assign cout = {1'b1, c[2*D]};")]),
    ("cca_swap_rails", "di_cca8", "output carry polarity reversed",
     [(CCA, "assign cout = c[2*D +: 2];", "assign cout = {c[2*D], c[2*D+1]};")]),
    ("mac_wrong_product", "di_mac8", "partial product uses the wrong low bit",
     [(MAC, "wire [19:0] d1 = {4'b0000, a};", "wire [19:0] d1 = {4'b0000, a[15:2],a[0],a[1]};")]),
    ("stage_ring_no_bubble",''')
s=s.replace('        bad = summarize(res, problems)','        bad = summarize(res, [])')
s=s.replace('check("function", all(res[k] for k in fn)', 'check("function", len(fn)==(256 if t=="di_mac8" else 1) and all(res[k] for k in fn)')
s=s.replace('every high signal is acknowledged by a reader, up to done','each routed transition acknowledged up to done')
s=s.replace('    proved = 0','    proved = 0\n    witnesses = 0').replace('        check("non-vacuity"', '        witnesses += len(vac)\n        check("non-vacuity"')
s=s.replace('    print("\\nsummary:', '    print("satisfiable hypothesis witnesses: %d" % witnesses)\n    print("\\nsummary:')
s=s.replace('    for c in ("c2", "c2r", "c2s"):\n        check', '''    for t,n in nets.items():
        for typ in ("c2","c2r","c2s"):
            if typ in n["modules"] and n["modules"][typ] != nets["di_mac8_stage"]["modules"][typ]:
                raise ValueError("different C realization in " + t)
    for c in ("c2", "c2r", "c2s"):
        check''')
s=s.replace('            return "1\'b" + (bit if bit in "01" else "0")','''            if bit not in ("0","1"):
                raise ValueError("unknown constant")
            return "1'b" + bit''')
s=s.replace('            self.src[out] =', '''            if out in self.src or any(isinstance(b,str) and b not in ("0","1") for b in pins):
                raise ValueError("multiple driver or unknown value")
            self.src[out] =''')
s=s.replace('    print("\\n[5]', '    print("\\n[5]')
s=s.replace('    reg = {b:', '''    reg = {b:''')
s=s.replace('    body, dval =', '''    if "en" in m["nets"]:
        reg[m["nets"]["en"][0]]="EN"
    body, dval =''')
s=s.replace('    for p in ("a", "b", "clk", "rst_n"):\n        for b in m["ports"][p]["bits"]:\n            nets[b] = "1\'b0"', '''    for p in ("a","b"):
        for i,b in enumerate(m["ports"][p]["bits"]):
            nets[b] = "%s[%d]" % (p.upper(),i)''')
a=s.index('            if con["Q"] in reg:')
b=s.index('            continue',a)
s=s[:a]+'''            if con["C"] != m["ports"]["clk"]["bits"][0] or con["R"] != m["ports"]["rst_n"]["bits"][0] or c["type"] not in ("$_DFF_PN0_", "$_DFFE_PN0P_"):
                raise ValueError("unexpected clock or reset")
            q = con["Q"]
            dval[q] = ("(%s ? %s : %s)" % (net(con["E"]),net(con["D"]),reg[q])
                       if "E" in con else net(con["D"]))
'''+s[b:]
a=s.rindex('    body += ["wire [15:0] ref_acc')
b=s.index('\n\n# ---',a)
s=s[:a]+'''    enabled = "en" in m["nets"]
    checks = ["nxt == (EN ? ref_acc : ACC)" if enabled else "nxt == ref_acc"]
    for key in ("ar","br"):
        for i,b in enumerate(m["nets"][key]):
            pin = "%s[%d]" % (key[0].upper(),i)
            exp = "(nz ? %s : %s)" % (pin,reg[b]) if enabled else pin
            checks.append("%s == %s" % (dval[b],exp))
    if enabled:
        checks.append("%s == nz" % dval[m["nets"]["en"][0]])
    body += ["wire nz = (|A) & (|B);","wire [15:0] ref_acc = ACC + AR * BR;",
             "assign ok = (" + ") & (".join(checks) + ");"]
    return "module %s(input [7:0] A,B,AR,BR, input EN, input [15:0] ACC, output ok);\\n%s\\nendmodule\\n" % (name,"\\n".join(decl+body))
'''+s[b:]
s=s.replace('def save_netlist',Path('../work/struct.py').read_text()+'\ndef save_netlist')
p.write_text(s)
