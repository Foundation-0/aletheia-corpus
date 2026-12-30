"""Independent small exact fixtures and archived reference checks for EXP-LPI432B."""
import csv
from collections import Counter
from fractions import Fraction as Q
import io
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ascertainment_gate as gate


class Mismatch(Exception):
    pass


def require(test, msg):
    if not test:
        raise Mismatch(msg)


def fixtures(g):
    S = g.Score
    def row(y, s):
        return g.Row(y, s, 13, 1)
    sample = dict(model="instruct", split="main", arm="PROMPT-VERIFIED-CASCADE")
    require(g.main_row(sample) and all(not g.main_row(sample | {k:v}) for k,v in
            [("model","base"), ("split","matched"), ("arm","HYBRID-55")]), "population filters")
    ptr = [ord("X"),1,ord("Y"),0,0]
    p = tuple(map(math.log,(0.5,0.1,0.4)))
    name = "Xylophone Alice Bob"
    score, logs = g.unpack("Xylophone X Y",ptr,{name:p})
    require(logs == p and math.isclose(score.f,math.log(9)) and math.isclose(score.u,math.log(5))
            and math.isclose(score.t,math.log(1.25)), "score direction and anonymization")
    require(g.unpack("",ptr[:4]+[3212836864],{"":p}) == (None,None), "pointer sign")
    require(g.unpack("",[0]*5,{}) == (None,None), "null pointer")
    require(S(-1.5,5.75,0).locked == "A" and S(-1.501,9,1).locked == "N"
            and S(0,5.749,2).locked == "R", "locked boundaries")
    require(g.passes(Q(1,5),Q(1,100)) and not g.passes(Q(199,1000),0)
            and not g.passes(1,Q(11,1000)), "kill gate endpoints")
    block, past = S(-2,6,0), S(1,-1,1)
    write, high, low = S(1,6,1), S(2,0,2), S(0,1,0)
    require([g.cell(s,0) for s in (write,past,high,low)] == ["write","past","strong","weak"],
            "four tied cells")
    require(g.cell(low,None) == "strong" and g.cell(S(0,1,-1),0) == "weak","strict cut")
    data = [row("A",s) for s in [block,write,high]] + [row("R",s) for s in [past,block]]
    data += [row("N",s) for s in [low,block,None]]
    require(g.proposed_n(data) == 2 and not data[-1].selected and not data[0].selected,
            "proposal versus survivor")
    require(g.cutoff([row("N",write)]) == (False,None), "locked overflow")
    require(g.cutoff([row("N",low)]*98+[row("N",high),row("N",block)]) == (True,0), "risk budget")
    require(g.cutoff([row("N",low)]*98+[row("N",high),row("N",write)]) == (True,2), "reserve writes")
    require(g.cutoff([row("N",past)]) == (True,None), "no eligible N")
    fit = g.fit({"one":data})
    require(fit.prior == dict(A=Q(3,8),R=Q(1,4),N=Q(3,8)), "unselected prior")
    require(fit.survival == dict(A=Q(2,3),R=Q(1,2),N=Q(1,3)), "class survival")
    require(fit.conditional == dict(A=Q(1,2),R=Q(1,4),N=Q(1,4)), "selected prior")
    require(fit.likelihood["A"] == dict(write=Q(3,8),past=Q(1,8),strong=Q(3,8),weak=Q(1,8))
            and fit.likelihood["R"]["past"] == Q(1,2) and fit.likelihood["N"]["weak"] == Q(1,2),
            "directed likelihood")
    require(fit.posterior("write") == dict(A=Q(9,13),R=Q(2,13),N=Q(2,13)), "Bayes posterior")
    require(fit.posterior("write","unselected") != fit.posterior("write"),"prior ablation")
    require(fit.posterior("write","pooled_errors") == dict(A=Q(10,17),R=Q(3,17),N=Q(4,17)),
            "pooled errors ablation")
    require(fit.table() == dict(write="A",past="R",strong="A",weak="N"), "actions")
    require(g.decide(None, 0, fit.table()) == g.decide(block,0,fit.table()) == "N", "blocked actions")
    fit.enabled = False
    require("A" not in fit.table().values() and fit.table("map")["strong"] == "A", "feasible set")
    second = data+[row("N",high)]
    require(g.fit({"one":data,"two":second}).cut == 2, "strictest source")
    for b in g.BANKS:
        class Blind(dict):
            def __getitem__(self,k):
                require(k != b, "held bank read")
                return super().__getitem__(k)
        banks = Blind({k:data if k != b else None for k in g.BANKS})
        trained = g.train_fold(banks,b)
        require(set(trained.sources)==set(g.BANKS)-{b}, "LOCO exclusion")
    stats = g.measures(data, list("AAA" "RN" "ANN"))
    require(stats["risk"] == Q(1,2) and stats["risk_all"] == Q(1,3) and stats["gain"]==Q(2,3)
            and stats["cm"]["NA"]==1 and not stats["passed"],"confusion denominators")
    hist = {0:Counter(A=2,N=1), 1:Counter(A=1,N=2)}
    writer = csv.writer(io.StringIO())
    c = g.curve(hist, "N", False, writer, [])
    require(c["auc"] == Q(1,3) and c["average_precision"] == Q(4,9), "ties and AP")
    o = g.curve(hist, "N", True, writer, [])
    require(o["auc"] == Q(2,3) and o["min_errors"] == 2, "likelihood ratio ordering")
    hist[2] = Counter(A=2)
    require(g.budget_ceiling(hist,Q(3,2)) == dict(deterministic_AA=4, randomized_AA=Q(17,4)),
            "integral and randomized ceilings")
    # A single atom cannot be selected twice even when the budget has spare capacity.
    require(g.budget_ceiling({0:Counter(A=2,N=1)},Q(2))["deterministic_AA"] == 2,
            "tied atom reused")
    non_greedy = {0:Counter(A=5,N=3),1:Counter(A=3,N=2),2:Counter(A=3,N=2)}
    require(g.budget_ceiling(non_greedy,Q(4))["deterministic_AA"]==6, "0/1 knapsack")
    box = [row("A",S(2,2,2)),row("N",S(1,3,1)),row("R",S(3,1,1))]
    require(g.rectangle(box,True)["AA"] == 0 and g.rectangle(box,False)["AA"] == 1,
            "factual/temporal rectangle")


def archive_checks(g):
    products = g.run()
    obj = json.loads(products["REPLAY.json"])
    folds = obj["folds"]
    require(not obj["confirmed"],"conjunctive verdict")
    expected = {"OOD-37": (791,0,288,695,1007,1151), "OOD-55": (547,48,262,355,475,645),
                "OOD-58": (334,0,240,358,647,647)}
    rows = list(csv.DictReader(io.StringIO(products["DECISIONS.csv"].decode())))
    require(len(rows) == len({(r["bank"],r["seed"],r["index"]) for r in rows}) == 6192,
            "one out-of-fold prediction per clause")
    for b, want in expected.items():
        f = folds[b]
        cm = f["primary"]["cm"]
        d = obj["diagnostics"][b]
        require((cm["AA"], cm["NA"], cm["RR"], d["T_only"]["AA"], d["FT_rectangle"]["AA"],
                 d["selected_FT"]["budget"]["deterministic_AA"]) == want, "archived counts")
        require(d["selected_T"]["R_rank"]["auc"] == d["selected_T"]["R_rank"]["average_precision"] == "1",
                "survivor ranking")
        require(d["selected_FT"]["three_way_errors"] == 0, "empirical ceiling")
        require(Counter(r["y"]+r["primary"] for r in rows if r["bank"]==b) == Counter(cm), "row parity")
        require(f["primary"]["passed"] == (b != "OOD-55"), "bank verdict")
    require(obj["common_oracles"]["u"]["worst_gain"] == "29/80", "shared threshold ceiling")
    require(obj["diagnostics"]["OOD-55"]["coarsened"]["budget"]["randomized_AA"] == "4463/20",
            "fractional obstruction")
    return products


if __name__ == "__main__":
    fixtures(gate)
    print(json.dumps({k:gate.digest(v) for k,v in archive_checks(gate).items()}, sort_keys=True))
