def write_structural(nl):
    """Emit the protected RTL with each local pin and consuming C in one primitive."""
    top = nl["top"]
    m = nl["modules"][top]
    cells = list(m["cells"].values())
    pin = {c["connections"]["Y"][0]: c["connections"]["A"][0] for c in cells if c["type"]=="$_BUF_"}
    def net(b):
        return "n%d" % b if isinstance(b,int) else "1'b"+b
    decl, body = [], []
    for p,v in m["ports"].items():
        bits = v["bits"]
        decl.append("%s wire [%d:0] %s" % (v["direction"],len(bits)-1,p))
        bus = "{"+",".join(map(net,reversed(bits)))+"}"
        body.append("assign %s = %s;" % ((bus,p) if v["direction"]=="input" else (p,bus)))
    wires = set()
    for i,c in enumerate(cells):
        k = c["type"]
        d = {p:b[0] for p,b in c["connections"].items()}
        wires.update(b for b in d.values() if isinstance(b,int))
        if k=="$_BUF_":
            continue
        if k=="c2":
            a,b,q = (d[p] for p in ("a","b","q"))
            if (a in pin or b in pin) and i < next(idx for idx,cell in enumerate(cells) if cell["type"]=="$_BUF_"):
                body.append("di_rx #(%d, %d) r%d (%s, %s, %s, %s, %s);" % (
                    int(a in pin),int(b in pin),i,net(pin.get(a,a)),net(pin.get(b,b)),net(q),
                    net(a) if a in pin else "",net(b) if b in pin else ""))
            else:
                body.append("c2 c%d (%s, %s, %s);" % (i,net(a),net(b),net(q)))
        else:
            args = [net(d[p]) for p in ("A","B") if p in d]
            body.append("assign %s = %s;" % (net(d["Y"]),VEXPR[k] % tuple(args)))
    text = "module %s_rx(\n  %s);\n" % (top,",\n  ".join(decl))
    text += "".join("wire %s;\n" % net(b) for b in sorted(wires))
    text += "\n".join(body)+"\nendmodule\n"
    log,_ = yosys("read_verilog -sv di_cca.sv rx.sv\nhierarchy -check -top %s_rx\nproc\ncheck -assert %s_rx\n" %
                  (top,top), {"di_cca.sv":read_rtl()["di_cca.sv"],"rx.sv":text})
    with open(os.path.join(NETDIR,top+"_rx.sv"),"w") as f:
        f.write(text)

