"""Compile independent, single-site executable mutants in memory. Never patch an archive."""
import argparse
import collections
from pathlib import Path
import sys
import types

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symcancel74 as M
import verify_symcancel74 as V

# Each edit must resolve uniquely. Syntax, import and unexpected runtime failures are fatal.
EDITS = {
    "C3": [
        ("repeat rotation", "(1, 2, 0), (2, 0, 1)", "(1, 2, 0), (1, 2, 0)"),
        ("reverse orbit", "(1, 2, 0), (2, 0, 1)", "(2, 0, 1), (1, 2, 0)"),
        ("skip centering", "mean = sum(row) / 3", "mean = 0"),
        ("wrong center", "mean = sum(row) / 3", "mean = sum(row) / 2"),
        ("unnormalized", "/ len(maps)", "/ 1"),
        ("downweight B", "/ len(maps)", "/ (len(maps) + int(m[c] == 1))"),
        ("fixed divisor", "/ len(maps)", "/ 3"),
        ("forget permutation", "row[m[c]]", "row[c]"),
        ("swap semantic class", "row[m[c]]", "row[m[(c+1)%3]]"),
        ("round logp", "row[m[c]]", "round(row[m[c]], 3)"),
        ("rotate fixed", "C3[:1] if fixed else C3\n    a", "C3[1:2] if fixed else C3\n    a"),
        ("prefer smallest", "ACTIONS[max(", "ACTIONS[min("),
        ("reject full orbit", "len(rows) == n", "len(rows) < n"),
        ("reject rational", "type(x) in (int, Fraction)", "type(x) in (int,)"),
    ],
    "K4": [
        ("repeat last", "(1, 0), (1, 1)", "(1, 0), (1, 0)"),
        ("ignore order", "order ^ label", "label"),
        ("ignore letter", "order ^ label", "order"),
        ("logical or", "order ^ label", "order or label"),
        ("positive only", "order ^ label", "False"),
        ("invert signs", "left - right", "right - left"),
        ("sum logits", "left - right", "left + right"),
        ("halve orbit", "(left - right) / 4", "(left - right) / 8"),
        ("weight recent", "(left - right) / 4", "(left - right) / (4 + order)"),
        ("reverse winner", "a if delta > 0 else b", "b if delta > 0 else a"),
        ("tie by first", "return min(a, b)", "return a"),
    ],
    "state": [
        ("backwards", "sorted(events, key=lambda e: (e.t, e))", "sorted(events, reverse=True, key=lambda e: (e.t, e))"),
        ("first write wins", "if writes:", "if writes and current == NONE:"),
        ("ignore all writes", "if writes:", "if False:"),
        ("write subject", "current = winner.y", "current = winner.x"),
        ("accept draft", "if actions[e] == WRITE]", "if actions[e] in (WRITE, IGNORE)]"),
        ("ignore retract", "if actions[e] == RETRACT and", "if False and"),
        ("draft clears", "if actions[e] == RETRACT and", "if actions[e] != WRITE and"),
        ("retract target only", "not targeted or e.y == current", "e.y == current"),
        ("drop target check", "not targeted or e.y == current", "True"),
        ("retract writes", "current = NONE\n    return current", "current = e.y\n    return current"),
        ("erase no-op", "if writes:", "if not writes: current = NONE\n        if writes:"),
        ("mixed roles", "for e in ordered}) <= 1", "for e in ordered}) <= 9"),
        ("unknown action", "actions[e] in ACTIONS", "True"),
        ("hybrid bypass", "and tiebreak is not None", "and False"),
        ("gold deny revokes", "(WRITE, RETRACT, IGNORE, IGNORE)", "(WRITE, RETRACT, RETRACT, IGNORE)"),
        ("gold unknown", "code in (0, 1, 2, 3)", "True"),
        ("empty route", "if not x or not route:", "if not x:"),
        ("one hop only", "for r in route:\n        x = replay", "for r in route[:1]:\n        x = replay"),
        ("skip first hop", "for r in route:\n        x = replay", "for r in route[1:]:\n        x = replay"),
        ("route reversal", "for r in route:\n        x = replay", "for r in reversed(route):\n        x = replay"),
    ],
    "graph": [
        ("right-open", "or e.t <= stop)", "or e.t < stop)"),
        ("leak future", "or e.t <= stop)", "or True)"),
        ("BFS leaks future", "g.find(a, r, stop)", "g.find(a, r)"),
        ("replay leaks future", "g.find(x, r, stop)", "g.find(x, r)"),
        ("reverse lookup", "self.xr.get((x, r)", "self.xr.get((r, x)"),
        ("omit branch", "for a in sorted(frontier)", "for a in sorted(frontier)[:1]"),
        ("BFS stays put", "frontier = {e.y for e in hop}", "frontier = {e.x for e in hop}"),
        ("overflow allowed", "len(found) <= 24", "len(found) <= 25"),
        ("mutable order", "e.t >= last", "True"),
        ("zero time", "e.t > 0", "e.t >= 0"),
        ("start offset", "t += lens[text]", "t += 1"),
        ("forward context", "y, t, text, prev)", "y, t, text, text)"),
        ("leak previous proposal", "if prev and ops[prev][2]:", "if False:"),
        ("mask every context", "if e.t in g.prior_proposals", "if True"),
        ("null leaves subject", "Edge(alias[e.x], e.r", "Edge(e.x, e.r"),
        ("null leaves object", "e.r, alias[e.y]", "e.r, e.y"),
        ("null leaves clause", "sub(e.text)", "e.text"),
        ("null leaves frame", "sub(e.prev)", "e.prev"),
    ],
    "prompts": [
        ("assignment inversion", "mapping.index(i)", "mapping[i]"),
        ("fixed rotation leak", "(C3[:1] if fixed else C3)", "(C3 if fixed else C3)"),
        ("omit evidence", "text=e.text)", 'text="")'),
        ("constant labels", "LETTERS[i ^ label]", "LETTERS[i]"),
        ("constant order", "**evidence(g, (a, b)[i ^ order])", "**evidence(g, (a, b)[i])"),
        ("allow self pair", "and a != b", "and True"),
    ],
    "integrity": [
        ("unchecked manifest", "sha(path) == expected", "True"),
        ("unchecked tape", "sha(root / name) == h", "True"),
        ("ignore coverage", "len(entries) == count", "True"),
        ("accept duplicates", "name not in entries and", "True and"),
        ("accept escape", "(root / name).resolve().is_relative_to(root)", "True"),
    ],
}


EDITS.update({
    "threshold":[
        ("tie to identity","return gap <= tau","return gap < tau"),
        ("invert gate","return gap <= tau","return gap >= tau"),
        ("third margin","values[0] - values[1]","values[0] - values[2]"),
        ("signed shift","values[0] - values[1]","values[0]"),
        ("ascending","[0], reverse=True)","[0], reverse=False)"),
        ("allow negative","and tau >= 0","and True"),
        ("omit rotations","if uncertain(row, tau):","if False:"),
        ("always rotate","if uncertain(row, tau):","if True:"),
        ("wrong series ratio","power /= 9","power /= 8"),
        ("truncate log","lo + Fraction(9, 4) * power / i","lo"),
        ("wrong log scale","lo += 2 * power","lo += 3 * power"),
    ],
    "contest":[
        ("wrong winner","-totals[e], -e.t","totals[e], -e.t"),
        ("oldest tie","-totals[e], -e.t","-totals[e], e.t"),
        ("input tie","-e.t, e))","-e.t, 0))"),
        ("lose reverse score","totals[b] -= delta","totals[b] += delta"),
        ("omit first score","totals[a] += delta","totals[a] += 0"),
        ("abs contrast","totals[a] += delta","totals[a] += abs(delta)"),
        ("accept missing","not pending and sum","True and sum"),
        ("permit mixed keys","for e in edges}) == 1","for e in edges}) >= 1"),
        ("permit ints","and type(delta) is Fraction","and True"),
    ],
    "dispatch":[
        ("skip reversal","if reverse:","if False:"),
        ("wrong candidate order","if e in active]","if e in active][::-1]"),
        ("skip pairwise","for v in groups.values() for p in itertools.combinations(v, 2)","for v in () for p in itertools.combinations(v, 2)"),
        ("nonwinner retract","if e in active else IGNORE","if e in active else RETRACT"),
        ("never retract","gate(e, tau) if e in active","WRITE if e in active"),
        ("unconditional c3","gate(e, LN2)","gate(e, tau)"),
        ("leak fixed","classify(cyclic([o[0]], fixed=True))","classify(cyclic([o[j] for j in range(3)]))"),
        ("leak iso","classify(cyclic([o[j] for j in range(3)]))","classify(cyclic([o[0]], fixed=True))"),
    ],
})

ASSIGNED = dict(C3=V.algebra, K4=V.algebra, graph=V.synthetic, state=V.synthetic, prompts=V.synthetic,
                threshold=V.threshold, contest=V.contest, dispatch=V.dispatch, integrity=V.integrity)


def campaign():
    file = Path(M.__file__)
    source = file.read_text()
    results, unique = [], set()
    def test(group, label, change, check, subject):
        digest = M.pin(change)
        M.need(digest not in unique, "duplicate mutant")
        unique.add(digest)
        try:
            check(subject)
        except ValueError as error:
            reason = str(error)
        else:
            reason = ""
        results.append(dict(group=group,name=label,sha256_json_source=digest,killed=bool(reason),
                            assigned=check.__name__,check=reason))
    for group, edits in EDITS.items():
        for label, old, new in edits:
            M.need(source.count(old)==1 and old!=new, "edit site "+label)
            code = source.replace(old,new)
            mutant = types.ModuleType("mutant")
            mutant.__file__ = str(file)
            exec(compile(code,str(file),"exec"),mutant.__dict__)
            check = V.synthetic if group=="K4" and label in ("tie by first","reverse winner") else ASSIGNED[group]
            check(M)
            test(group,label,code,check,mutant)
    full = [(k,{"ok":True}) for k in V.EXPECTED_CHECKS]
    V.complete(full)
    for i, (k,_) in enumerate(full):
        omit = full[:i]+full[i+1:]
        test("completeness","omit "+k,omit,V.complete,omit)
    for name, payload in [("duplicate",full+[full[-1]]),("reordered",full[::-1]),
                          ("empty",[(full[0][0],{})]+full[1:]),
                          ("nonzero",[(full[0][0],{"residual":"1"})]+full[1:])]:
        test("completeness",name,payload,V.complete,payload)
    survivors = [r["name"] for r in results if not r["killed"]]
    return dict(total=len(results), killed=len(results)-len(survivors), survivors=survivors,
                groups=dict(collections.Counter(r["group"] for r in results)), results=results,
                source_sha256=M.sha(file))


def main():
    M.cpu_only()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    result = campaign()
    if args.output:
        M.dump(args.output,result)
    M.need(result["total"]>=60 and not result["survivors"], "survived "+str(result["survivors"]))
    print(f"PASS {result['killed']}/{result['total']} killed | " + M.pin(result))


if __name__ == "__main__":
    main()
