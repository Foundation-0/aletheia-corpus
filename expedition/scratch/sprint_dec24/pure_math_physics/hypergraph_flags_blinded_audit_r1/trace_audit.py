"""Runtime observation and cross-check outside the independent proof. CPython 3.14."""
import ast
import contextlib
from hashlib import sha256
from itertools import permutations, combinations
from math import factorial
from pathlib import Path
import io
import json
import sys
import types

home = Path(__file__).resolve().parent
snapshot = Path.home()/".cache/aletheia-snaps/hypergraph_flags_blinded_r1"
candidate = sys.argv[1] == "candidate"
source = (snapshot/"verify_hypergraph_flags.py" if candidate else
          home/"independent_audit_hypergraph_flags.py")
raw = source.read_bytes()
tree = ast.parse(raw)
module = compile(raw, str(source), "exec")
stats = {"float_literals":0, "float_calls":0, "floats_observed":0, "asserts":0,
         "operators_to_review":[], "returns":0, "yields":0,"nested_visits":0}
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        stats["asserts"] += 1
    if isinstance(node, ast.Constant) and type(node.value) in (float,complex):
        stats["float_literals"] += 1
    if isinstance(node, ast.Name) and node.id in ("float","complex"):
        stats["float_calls"] += 1
    if isinstance(node, (ast.BinOp,ast.AugAssign)) and isinstance(node.op, (ast.Div,ast.Pow)):
        stats["operators_to_review"].append([node.lineno,ast.unparse(node)])

def require(value):
    if not value:
        raise ValueError("trace or comparison failed")

def visit(x):
    stats["nested_visits"] += 1
    if type(x) in (float,complex):
        stats["floats_observed"] += 1
    elif isinstance(x,dict):
        for key,v in x.items():
            visit(key)
            visit(v)
    elif isinstance(x,(tuple,list,set,frozenset)):
        for y in x:
            visit(y)

captured = []
def returning(code, offset, value):
    stats["returns"] += 1
    if type(value) is float or type(value) is complex:
        stats["floats_observed"] += 1
    if code.co_name in ("certify","compute_cert","load_json_strict","verify_cert","parse_gram","pivots","correction","ldl_psd"):
        visit(value)
    if candidate and code.co_name == "compute_cert":
        captured.append(value)

def yielding(code, offset, value):
    stats["yields"] += 1
    if type(value) is float or type(value) is complex:
        stats["floats_observed"] += 1

mon = sys.monitoring
tool = mon.PROFILER_ID
mon.use_tool_id(tool, "exact-audit")
mon.register_callback(tool,mon.events.PY_RETURN,returning)
mon.register_callback(tool,mon.events.PY_YIELD,yielding)

def enable(code):
    mon.set_local_events(tool,code,mon.events.PY_RETURN | mon.events.PY_YIELD)
    for obj in code.co_consts:
        if isinstance(obj,types.CodeType):
            enable(obj)

enable(module)
sys.argv = [str(source)]
with contextlib.redirect_stdout(io.StringIO()) as sink:
    try:
        exec(module,{"__file__":str(source),"__name__":"__main__"})
    except SystemExit as exc:
        require(exc.code == 0)
mon.free_tool_id(tool)
output = sink.getvalue().encode()
stats["source_sha256"] = sha256(raw).hexdigest()
stats["output_sha256"] = sha256(output).hexdigest()
require(output == ((snapshot/"verification_report.json") if candidate else (home/"runs/independent.IB.out")).read_bytes())
require(not any(stats[k] for k in ("float_calls","float_literals","floats_observed","asserts")))
require(stats["returns"] > 0)

def to_minima(r,n,words):
    # Candidate integers use colex too. Apply every vertex bijection directly.
    edges = sorted(combinations(range(n),r),key=lambda e:e[::-1])
    bits = {e:1 << i for i,e in enumerate(edges)}
    moves = [[bits[tuple(sorted(p[x] for x in e))] for e in edges]
             for p in permutations(range(n))]
    for g in words:
        active = [i for i in range(len(edges)) if (g >> i) & 1]
        yield min(sum(move[i] for i in active) for move in moves)

def compare():
    results = json.loads((home/"runs/independent.IB.out").read_bytes())["certificates"]
    report = json.loads(output)["certificates"]
    require(len(captured) == len(results) == len(report) == 16)
    for cert, res, actual in zip(results,captured,report):
        for name in ("id","models","labelled_models","psd_ranks","min_slack","tight_models",
                     "bound","n","sense","uniformity","gap","sharp","construction","novelty","sha256"):
            require(cert[name] == actual[name])
        pr = res["prob"]
        words = pr["models"]
        targets = cert["targets"]
        mapped = list(to_minima(pr["r"],pr["n"],words))
        require(sorted(mapped) == [row[0] for row in targets] and len(set(mapped)) == len(words))
        groups = {}
        for j,b in enumerate(pr["blocks"]):
            require(b["size"] == b["all_flags"])
            groups.setdefault((b["k"],b["m"]),[]).append(j)
        commitment = sha256()
        pairs = sha256()
        nonzero = 0
        for idx, row in zip(sorted(range(len(words)),key=mapped.__getitem__),targets):
            mask, orbit, objective, adjustment, slack = row
            require(factorial(pr["n"]) == pr["aut"][words[idx]]*orbit)
            require(str(pr["objv"][idx]) == objective and str(res["slacks"][idx]) == slack)
            for indices in groups.values():
                entries = []
                for j in indices:
                    b = pr["blocks"][j]
                    for (a,c),v in b["products"][idx].items():
                        num, rem = divmod(v*orbit,b["N"])
                        require(rem == 0 and num > 0)
                        entries.append(((j,a,c),num))
                nonzero += len(entries)
                pairs.update(str((mask,orbit,sorted(entries))).encode("ascii"))
        require(pairs.hexdigest() == cert["pair_counts_sha256"])
        by_model = {row[0]:row[4] for row in targets}
        for g,m in zip(words,mapped):
            commitment.update(f"{g}:{by_model[m]};".encode("ascii"))
        supplied = json.loads((snapshot/"certificates"/actual["file"]).read_bytes())
        require(commitment.hexdigest() == res["digest"] == supplied["claims"]["slack_digest"])
        yield dict(id=cert["id"], missing=0, spurious=0, duplicates=0, slacks_matched=len(words),
                   products_nonzero=nonzero, pair_counts_sha256=pairs.hexdigest(),
                   slack_digest=commitment.hexdigest())

if candidate:
    stats["crosscheck"] = list(compare())
print(json.dumps(stats,sort_keys=True,indent=1))
