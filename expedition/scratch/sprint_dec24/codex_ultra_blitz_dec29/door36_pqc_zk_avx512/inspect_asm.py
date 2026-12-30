"""Count static instruction sites within emitted SIMD functions on a GCC x86-64 build."""
from collections import Counter
import csv
import re
import subprocess
import sys

assembly = subprocess.check_output(["objdump","-dC","-Mintel","--no-show-raw-insn","door36"],text=True)
stats = {}
current = None
for line in assembly.splitlines():
    hit = re.match(r"^[0-9a-f]+ <(.*)>:$",line)
    if hit:
        name = hit[1].split("(")[0].removeprefix("void ")
        if name.startswith(("bear::F<","d36wide::kernel<","d36ntt::Plan::","d36pqc::Plan::")):
            current = stats.setdefault(name,Counter())
        else:
            current = None
        continue
    inst = re.match(r"^\s*[0-9a-f]+:\s+(\w+)(.*)",line)
    if current is None or not inst:
        continue
    op, operands = inst.groups()
    current["sites"] += 1
    current["VPMUL"] += op.startswith("vpmul")
    current["IFMA"] += op.startswith("vpmadd52")
    current["ZMM"] += "zmm" in operands
    current["stack_vector"] += op.startswith("v") and ("[rsp" in operands or "[rbp-" in operands)
    current["jcc"] += op.startswith("j") and op != "jmp"
    current["div"] += op in ("div","idiv")
    current["calls"] += op == "call"
fields = "sites ZMM VPMUL IFMA stack_vector jcc div calls".split()
out = csv.writer(sys.stdout,lineterminator="\n")
out.writerow(["function"]+fields)
for name, counts in sorted(stats.items()):
    out.writerow([name]+[counts[f] for f in fields])
