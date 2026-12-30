"""Curated first-order semantic mutants. Syntax and unexpected runtime failures are not kills."""
import json
from pathlib import Path
import sys
import types

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import test_gate as tests

# Each edit must have exactly one location and compile before entering the denominator.
MUTATIONS = [
    ("include base",'d["model"] == "instruct"','True'),
    ("include matched",'d["split"] == "main"','True'),
    ("include hybrid",'d["arm"] == ARM','True'),
    ("reverse factuality",'math.exp(-abs(a-r))) - n','math.exp(-abs(a-r))) + n'),
    ("reverse time",'Score(f, a-r, a-n)','Score(f, r-a, a-n)'),
    ("generic odds",'Score(f, a-r, a-n)','Score(f, a-r, r-n)'),
    ("drop zero confidence",'bits))[0] < 0','bits))[0] <= 0'),
    ("change sign cutoff",'bits))[0] < 0','bits))[0] < -1'),
    ("open factual boundary",'self.f >= -1.5','self.f > -1.5'),
    ("open temporal boundary",'self.t >= 5.75','self.t > 5.75'),
    ("time sign tie",'if s.t < 0:', 'if s.t <= 0:'),
    ("admit excluded tie",'s.u > cut','s.u >= cut'),
    ("understate risk",'r.y == "N" and r.score is not None for r in rows','r.y == "N" for r in rows'),
    ("forget locked charges",'int(RISK * proposed_n(rows)) - sum','int(RISK * proposed_n(rows)) - 0*sum'),
    ("allow overrun",'return False, None','return True, None'),
    ("wrong tail",'reverse=True)\n    if room', 'reverse=False)\n    if room'),
    ("replace strictest bank",'cut = max((v','cut = min((v'),
    ("include held labels",'for b in BANKS if b != held','for b in BANKS'),
    ("wrong survival",'Q(m[y], n[y])','Q(n[y], n[y])'),
    ("unselected prior",'pi[y] * survival[y] for y','pi[y] for y'),
    ("count selection twice",'prior[y] * vote * within','prior[y] * vote * within * self.survival[y]'),
    ("count locked vote twice",'within = p[k]/vote','within = p[k]'),
    ("erase specific alternatives",'vote = p_r if k != "write" else 1-p_r','vote = Q(1,2)'),
    ("perturb smoothing",'2*hist[y, k]+1','2*hist[y, k]+2'),
    ("normalize by total",'2*m[y]+len(CELLS)','2*n[y]+len(CELLS)'),
    ("break unselected control",'mode == "unselected" else','False else'),
    ("break pooled control",'Q(2*mistakes+1, 2*total+2)','Q(1,2)'),
    ("ignore feasible set",'if allow else "NR"','if allow else "NRA"'),
    ("block becomes retract",'if s is None or not s.passes:\n        return "N"',
                             'if s is None or not s.passes:\n        return "R"'),
    ("strict gain",'gain >= GAIN','gain > GAIN'),
    ("strict risk",'risk <= RISK','risk < RISK'),
    ("disjunctive gate",'GAIN and risk','GAIN or risk'),
    ("absolute recall as gain",'c["AA"]-base','c["AA"]'),
    ("risk among all N",'Q(c["NA"], proposed_n(rows))','Q(c["NA"], n["N"])'),
    ("transpose confusion",'r.y + p for r, p','p + r.y for r, p'),
    ("full credit ties",'2*(other-fp)-b','2*(other-fp)'),
    ("wrong precision",'Q(tp, tp+fp)','Q(tp, pos)'),
    ("sort by raw margin",'lr_key(a, b) if oracle else value','(False, Q(value)) if oracle else value'),
    ("reverse NP order",'key=lambda pair: lr_key(*pair), reverse=True','key=lambda pair: lr_key(*pair), reverse=False'),
    ("round fractional bound",'a*Q(take, n)','a*int(Q(take, n))'),
    ("reuse cells",'range(int(budget), n-1, -1)','range(n, int(budget)+1)'),
    ("lower-left rectangle",'if u >= f:', 'if u <= f:'),
    ("pool bank passes",'overall = all(', 'overall = any('),
    ("ignore T risk",'if c["N"] > budget:', 'if c["N"] > 10000:'),
    ("maximize best bank",'min(gains), sum','max(gains), sum'),
    ("break fitted F/T ceiling",'if fixed_f else sorted','if True else sorted'),
]


def main():
    path = HERE/"ascertainment_gate.py"
    source = path.read_text()
    tests.fixtures(tests.gate)
    tests.archive_checks(tests.gate)
    outcomes = {}
    for name, old, new in MUTATIONS:
        if source.count(old) != 1 or name in outcomes or old == new:
            raise ValueError("ambiguous edit "+name)
        code = compile(source.replace(old,new), str(path), "exec")
        m = types.ModuleType("mutant")
        m.__file__ = str(path)
        sys.modules[m.__name__] = m
        exec(code, m.__dict__)
        try:
            tests.fixtures(m)
            tests.archive_checks(m)
        except tests.Mismatch as exc:
            outcomes[name] = "test: "+str(exc)
        except ValueError as exc:
            if str(exc) not in {"channel normalization", "selection identity", "double counted selection", "source risk", "NP relaxation"}:
                raise
            outcomes[name] = "invariant: "+str(exc)
        else:
            outcomes[name] = "SURVIVED"
        finally:
            del sys.modules[m.__name__]
    survivors = [name for name, outcome in outcomes.items() if outcome == "SURVIVED"]
    n = len(outcomes)
    result = dict(scope="curated first-order substitutions", total=n, killed=n-len(survivors),
                  survivors=survivors, outcomes=outcomes, replay_sha256=tests.gate.digest(path.read_bytes()))
    (HERE/"MUTATIONS.json").write_bytes(tests.gate.serialize(result))
    print(json.dumps({k:v for k,v in result.items() if k != "outcomes"}, sort_keys=True))
    if survivors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
