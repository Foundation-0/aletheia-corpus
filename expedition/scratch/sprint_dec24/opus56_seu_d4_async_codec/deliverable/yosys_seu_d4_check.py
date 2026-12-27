"""Yosys 0.72 flow: synthesise every candidate, bind seu_d4_netlist.json, and prove the codec and receiver by SAT.

  python3 -I -B yosys_seu_d4_check.py [--yosys PATH] [--write]

--write regenerates seu_d4_netlist.json. Without it the committed file must match byte for byte.
"""
import hashlib, importlib.util, json, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location("seu_d4_model", os.path.join(HERE, "seu_d4_model.py"))
M = importlib.util.module_from_spec(_s); _s.loader.exec_module(M)
SV, NET = ("seu_d4_codec_ref.sv", "baseline_codecs.sv", "psl14_codec.sv"), "seu_d4_netlist.json"
CODES = (15, 16, 14, 18, 20, 8); PROVE = (15, 16, 14)
CORE = "proc -norom; flatten {c}; opt {c}; techmap {c}; opt {c}; abc -g AND,OR,XOR {c}; opt_clean {c}"
TAIL = "flatten; opt_clean; opt_expr; techmap; opt_expr; opt_merge; opt_clean"
TPAR = {14: 200}                                                    # T1 = T2; PSL14 has a deeper checker

def check(name, ok, detail=""):
    if not ok: raise RuntimeError("FAILED %s %s" % (name, detail))
    print("[YOSYS] %s%s" % (name, (" :: " + str(detail)) if detail != "" else ""))

def yosys(exe, cwd, script, fail=False):
    r = subprocess.run([exe, "-Q", "-T", "-p", script], cwd=cwd, capture_output=True, text=True)
    if (r.returncode != 0) != fail: raise RuntimeError("yosys exit %d: %s" % (r.returncode, (r.stdout + r.stderr)[-1500:]))
    return r.stdout + r.stderr

def compact(path, top):
    with open(path) as f: m = json.load(f)["modules"][top]
    cells = []
    for _, c in m["cells"].items():
        if c["type"] == "$scopeinfo": continue
        row = [c["type"], {p: b[0] for p, b in sorted(c["connections"].items())}]
        if c["type"] == "seu_rise_delay": row.append(int(c["parameters"]["T"], 2))
        cells.append(row)
    ports = {k: p["bits"] for k, p in m["ports"].items()}
    nets = {k: n["bits"] for k, n in sorted(m["netnames"].items()) if not n.get("hide_name") and k not in ports and "." not in k}
    return {"cells": cells, "ports": ports, "nets": nets}

def read(code, side):
    par = "-chparam CODE %d -chparam N %d" % (code, M.N_OF[code])
    if side == "decoder": par += " -chparam T1 {0} -chparam T2 {0}".format(TPAR.get(code, 100))
    return "read_verilog -sv %s; hierarchy -check -top seu_d4_%s %s" % (" ".join(SV), side, par)

def synth(exe, cwd, code, side):
    core = CORE.format(c=M.CORE[code] + ("_enc" if side == "encoder" else "_dec"))
    b = "g%d_%s" % (code, side)
    yosys(exe, cwd, "%s; %s; %s; rename -top dutmod; write_json %s.json; write_rtlil %s.il" % (read(code, side), core, TAIL, b, b))
    return compact(os.path.join(cwd, b + ".json"), "dutmod")

# ---------------------------------------------------------------- proofs
# State nets are cut and become free inputs: each property holds for EVERY value of the state and of the live wires.
# `word` is a table printed from the mathematical definition in seu_d4_model.py, not from the RTL.
CUT = ("cap", "prev", "tok", "quiet", "sure")
def spec(code):
    n, w, tab = M.N_OF[code], M.W_OF[code], M.spec_table(code)
    return """
module word(input [7:0] d, output reg [%d:0] m); always @* case (d)
%s
endcase endmodule
module pop(input [%d:0] x, output [5:0] c); assign c = %s; endmodule
module dec(input rst_n, ready, tok, quiet, sure, input [%d:0] w, cap, prev, output [7:0] data, output valid, hit, tok_n, hold, en);
  \\dutmod u (.rst_n(rst_n), .ready_i(ready), .wire_i(w), .data_o(data), .valid_o(valid), .hit(hit), .hold(hold), .en(en), .tok(tok_n),
    .\\cap.i (cap), .\\prev.i (prev), .\\tok.i (tok), .\\quiet.i (quiet), .\\sure.i (sure));
endmodule
module formal(input rst_n, ready, tok, quiet, sure, input [%d:0] w, w2, prev, x, e, k, input [7:0] b,
              output p1, p2, p3, p4, p5, p6, p7, p8, f1, f2, f3);
  wire [%d:0] c; word s(.d(b), .m(c)); wire [5:0] we, wx; pop q0(.x(e), .c(we)); pop q1(.x(x), .c(wx));
  // u1: cap = prev ^ word ^ e.  u2: cap = prev ^ (word & k) ^ e, any subset k has arrived.  u3, u4: any cap, two values of the live wires.
  wire [7:0] d1, d2, d3, d4; wire h1, h2, h3, h4, v3, v4, t3, t4, o3, o4, n3, n4;
  dec u1(.rst_n(rst_n), .ready(ready), .tok(tok), .quiet(quiet), .sure(sure), .w(w), .cap(prev ^ c ^ e), .prev(prev), .data(d1), .hit(h1));
  dec u2(.rst_n(rst_n), .ready(ready), .tok(tok), .quiet(quiet), .sure(sure), .w(w), .cap(prev ^ (c & k) ^ e), .prev(prev), .data(d2), .hit(h2));
  dec u3(.rst_n(rst_n), .ready(ready), .tok(tok), .quiet(quiet), .sure(sure), .w(w),  .cap(prev ^ x), .prev(prev), .data(d3), .hit(h3), .valid(v3), .tok_n(t3), .hold(o3), .en(n3));
  dec u4(.rst_n(rst_n), .ready(ready), .tok(tok), .quiet(quiet), .sure(sure), .w(w2), .cap(prev ^ x), .prev(prev), .data(d4), .hit(h4), .valid(v4), .tok_n(t4), .hold(o4), .en(n4));
  wire [%d:0] r; word s2(.d(d3), .m(r));
  assign p1 = e != 0 | (h1 & d1 == b);
  assign p2 = ~(we >= 1 & we <= 3) | ~h1;
  assign p3 = ~(we <= 1 & h2) | d2 == b;
  assign p4 = h3 == (r == x);
  assign p5 = ~h3 | wx == %d;
  assign p6 = {d3, h3, v3, t3, o3, n3} == {d4, h4, v4, t4, o4, n4};
  assign p7 = (v3 == (sure & ~tok)) & (~(t3 & ~tok) | (v3 & ready & rst_n));
  assign p8 = (o3 | ~(tok | (quiet & rst_n))) & (~n3 | (tok & o3 & x != 0)) & (~(tok & x != 0 & rst_n) | (n3 & t3));
  assign f1 = ~h3;
  assign f2 = ~(we == 4) | ~h1;
  assign f3 = ~(we == 2 & h2) | d2 == b;
endmodule
""" % (n - 1, "\n".join("8'd%d: m = %d'd%d;" % (b, n, tab[b]) for b in range(256)), n - 1, "+".join("x[%d]" % i for i in range(n)), n - 1, n - 1, n - 1, n - 1, w)
ENC = """
module enc(input rst_n, req, ack, ph, input [7:0] d, input [%d:0] q, output [%d:0] qn, output phn);
  \\dutmod u (.rst_n(rst_n), .req_i(req), .link_ack_i(ack), .data_i(d), .mask(qn));
endmodule
module formal(input [7:0] a, b, output p1, p2, p3, f1);
  wire [%d:0] ma, mb, sa; word s(.d(a), .m(sa)); wire [5:0] wa, wd;
  enc u(.d(a), .qn(ma)); enc v(.d(b), .qn(mb)); pop q0(.x(ma), .c(wa)); pop q1(.x(ma ^ mb), .c(wd));
  assign p1 = ma == sa;
  assign p2 = wa == %d;
  assign p3 = a == b | wd >= 4;
  assign f1 = a == b | wd >= 5;
endmodule
"""
DP = (("p1", "round trip: every byte is accepted and decoded to itself"),
      ("p2", "all 1-, 2- and 3-wire upsets arriving with any word: never accepted"),
      ("p3", "any subset of the transitions has arrived, plus any single upset: only the true byte can be accepted"),
      ("p4", "exactness: a pattern is accepted if and only if it is the codeword of data_o"),
      ("p5", "constant weight: accepted patterns have exactly w toggled wires"),
      ("p6", "with the capture latches cut, no output or control net depends on the live wires"),
      ("p7", "valid_o = sure and not yet accepted; a word is taken only while valid_o and ready_i are high"),
      ("p8", "capture stays closed while locked or accepting; prev opens only while it differs from the closed capture"))
DF = (("f1", "nothing is ever accepted"), ("f2", "4-wire upsets are always caught"),
      ("f3", "partial arrival plus 2 upsets is always safe"))
EP = (("p1", "encoder mask = codeword table"), ("p2", "constant weight w on all 256 words"), ("p3", "distance >= 4 on all 32,640 pairs"))
EF = (("f1", "distance >= 5"),)

def prove(exe, cwd, code, side, kind):
    """returns names of refuted properties; cut netlist is prepared once, each property is one SAT call"""
    b = "%s%d_%s" % ("g" if kind == "gates" else "r", code, side)
    if kind == "RTL": yosys(exe, cwd, "%s; proc -norom; flatten; opt_clean; rename -top dutmod; write_rtlil %s.il" % (read(code, side), b))
    if side == "decoder":
        cut = "select -set s %s; expose -cut @s; select -set k %s; expose @k" % (" ".join("w:" + x for x in CUT), " ".join("w:" + x for x in ("hit", "hold", "en")))
        body, props, false = spec(code), DP, DF
    else:
        cut = "expose w:mask"
        n = M.N_OF[code]; body = spec(code).split("module dec(")[0] + ENC % (n - 1, n - 1, n - 1, M.W_OF[code]); props, false = EP, EF
    kill = "delete */t:$_DFF_* */t:$_DLATCH_* */t:$dlatch */t:$adlatch */t:$dff */t:$adff */t:seu_rise_delay"

    with open(os.path.join(cwd, "s_%s.v" % b), "w") as f: f.write(body)
    prep = "read_rtlil %s.il; %s; %s; opt_clean; read_verilog -sv s_%s.v; hierarchy -top formal; proc -norom; flatten; opt; " % (b, cut, kill, b)
    r = yosys(exe, cwd, prep + "; ".join("sat -verify -prove %s 1" % p for p, _ in props))
    if r.count("no model found: SUCCESS!") != len(props): raise RuntimeError("proof missing")
    for p, _ in false:
        if "model found: FAIL!" not in yosys(exe, cwd, prep + "sat -verify -prove %s 1" % p, fail=True): raise RuntimeError("control %s not refuted" % p)
    return len(props), len(false)

def histogram(cells):
    n = {}
    for c in cells: n[c[0]] = n.get(c[0], 0) + 1
    return dict(sorted(n.items()))

def main():
    a = sys.argv[1:]; exe = None
    if "--yosys" in a: i = a.index("--yosys"); exe = os.path.abspath(a[i + 1]); del a[i:i + 2]
    exe = exe or shutil.which("yosys") or shutil.which("yowasp-yosys")
    if not exe or a not in ([], ["--write"]): raise SystemExit(__doc__)
    ver = subprocess.run([exe, "-V"], capture_output=True, text=True).stdout.split(" (")[0]
    check("tool version", ver == "Yosys 0.72", ver)
    print("core flow: %s\nrest: %s" % (CORE.format(c="CORE"), TAIL))
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as t, ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as pool:
        for f in SV: shutil.copyfile(os.path.join(HERE, f), os.path.join(t, f))

        d = hashlib.sha256()
        for f in SV:
            with open(os.path.join(HERE, f), "rb") as g: d.update(g.read())
        jobs = {(c, s): pool.submit(synth, exe, t, c, s) for c in CODES for s in ("encoder", "decoder")}
        out = {"flow": "%s; %s" % (CORE.format(c="CORE"), TAIL), "sv_sha256": d.hexdigest()}
        for c in CODES:
            out[str(c)] = {s: jobs[c, s].result() for s in ("encoder", "decoder")}
            e, r = (out[str(c)][s]["cells"] for s in ("encoder", "decoder"))
            check("%-17s n=%d w=%d: %d cells = encoder %d + decoder %d" % (M.NAME[c], M.N_OF[c], M.W_OF[c], len(e) + len(r), len(e), len(r)), True, "%s | %s" % (histogram(e), histogram(r)))
        blob = json.dumps(out, sort_keys=True, separators=(",", ":")).encode() + b"\n"
        if a:
            with open(os.path.join(HERE, NET), "wb") as f: f.write(blob)
        with open(os.path.join(HERE, NET), "rb") as f: check("committed netlist = fresh synthesis, byte for byte", f.read() == blob, hashlib.sha256(blob).hexdigest())
        P = [(c, s, k) for c in PROVE for k in ("RTL", "gates") for s in ("encoder", "decoder")]
        for (c, s, k), r in zip(P, pool.map(lambda p: prove(exe, t, *p), P)):
            check("%s %s, %s: %d properties proved by SAT, %d false controls refuted" % ((M.NAME[c], s, k) + r), True)
    for tag, L in (("encoder", EP), ("receiver", DP), ("encoder control, must fail", EF), ("receiver control, must fail", DF)):
        for p, s in L: print("        %s %s: %s" % (tag, p, s))
    print("\nALL YOSYS CHECKS PASSED")

if __name__ == "__main__":
    main()
