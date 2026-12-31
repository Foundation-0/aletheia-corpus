"""Post-run descriptive audit. Reads sealed observations only. No fitting or model calls."""
from collections import Counter, defaultdict
from fractions import Fraction
import bisect
import csv
import gzip
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent/"src"))
import symcancel74 as m
import metrics74

OUT = m.ROOT/"phase2"


def read(name):
    return json.loads((OUT/name).read_bytes())


def historical_ood():
    m.check_manifest(m.OLD,m.OLD_MANIFEST,10)
    observations = json.loads(gzip.decompress((m.OLD/"OUTPUTS.json.gz").read_bytes()),parse_float=Fraction)
    with (m.OLD/"QUERIES.csv").open(newline="") as src:
        hits = {(r["key"],r["arm"]):int(r["hit"]) for r in csv.DictReader(src)
                if r["suite"]==m.OOD and r["orientation"]=="original"}
    results = {}
    for label,sign in (("C3 gains",1),("C3 losses",-1)):
        gaps = []
        cases = 0
        transitions = Counter()
        for t in observations:
            if not t["key"].startswith(m.OOD+"/") or not t["key"].endswith("/original"):
                continue
            key = t["key"].removesuffix("/original")
            c3,fixed = t["results"][:2]
            if hits[key,c3["arm"]]-hits[key,fixed["arm"]] != sign:
                continue
            cases += 1
            for i,(a,b) in enumerate(zip(c3["actions"],fixed["actions"],strict=True)):
                if a==b:
                    continue
                transitions[b+" to "+a] += 1
                row = t["observations"][3*i]["logits"]
                gaps.append(m.margin(row))
        results[label] = dict(cases=cases,edges=len(gaps),transitions=transitions,
                             mean_gap=str(sum(gaps)/len(gaps)),minimum=str(min(gaps)),maximum=str(max(gaps)),
                             at_or_below_ln2=sum(m.uncertain((gap,0,0),m.LN2) for gap in gaps),
                             at_or_below_cal=sum(gap<=4 for gap in gaps))
    return results


def board_peaks():
    board = json.loads(gzip.decompress((OUT/"NVML.json.gz").read_bytes()))
    trace = board["trace"]
    times = [v[0] for v in trace]
    peaks = {}
    for n in m.LENGTHS:
        spans = [v for k,v in board["meters"].items() if k.startswith(f"{m.OOD}/{n}/")
                 and k.endswith("/original")]
        m.need(len(spans)==72,"power population")
        samples = []
        for span in spans:
            a,b = span["intervals"][0]
            samples.extend([a,b])
            samples.extend(trace[bisect.bisect_right(times,a[0]):bisect.bisect_left(times,b[0])])
        peaks[str(n)] = dict(board=max(s[2] for s in samples),reserved=max(s["reserved_bytes"] for s in spans),
                             allocated=max(s["peak_bytes"] for s in spans))
    return peaks


def baseline_drift(original):
    prior = json.loads(gzip.decompress((m.OLD/"OUTPUTS.json.gz").read_bytes()))
    changes = defaultdict(Counter)
    def inputs(t):
        return sorted(q["input_sha"] for q in t["observations"] if q["kind"]!="K4")
    for t in prior:
        if not t["key"].endswith("/original"):
            continue
        current = original[t["key"].removesuffix("/original")]
        m.need(inputs(t)==inputs(current), "unary token multiset drift")
        records = {r["arm"]:r for r in current["results"]}
        counts = changes[t["key"].split("/")[0]]
        counts["matched"] += 1
        for k, index in ((m.FIXED,1),(m.ISO,0)):
            counts[k] += int(t["results"][index]["answer"]!=records[k]["answer"])
    m.need(sum(v["matched"] for v in changes.values())==1080,"drift coverage")
    return changes


def audit():
    m.cpu_only()
    m.need(read("VERDICT.json")["cpu_replay"] is True, "await CPU replay")
    traces = json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
    original = {t["key"].removesuffix("/original"):t for t in traces if t["key"].endswith("/original")}
    reversed_docs = {t["key"].removesuffix("/reversed"):t for t in traces if t["key"].endswith("/reversed")}
    drift = baseline_drift(original)
    groups = defaultdict(Counter)
    f = m.archive()
    for c in m.fixtures(f):
        t = original.pop(c.key)
        edges = m.candidates(c.graph,c.query)
        by_time = {e.t:e for e in edges}
        r = t["results"][0]
        m.need(r["arm"]==m.PRIMARY and len(edges)==len(by_time) and r["offsets"]==list(by_time),"audit join")
        acts = dict(zip(edges,r["actions"],strict=True))
        selected = {by_time[i] for i in r["selected"]}
        gold = {e:m.annotated(c.gold.get(e.text,3)) for e in edges}
        buckets = m.buckets(edges)
        score = dict.fromkeys(edges,Fraction(0))
        counts = Counter(n=1,hit=c.hit(r["answer"]),weak=len(r["fallback"]),selected=len(selected),
                         pairs=len(r["contrasts"]))
        # Pair logits independently reproduce the archived scalar contrast.
        pair_logits = [o["logits"] for o in t["observations"] if o["kind"]=="K4"]
        m.need(len(pair_logits)==4*len(r["contrasts"]), "pair coverage")
        for i,(a,b,v) in enumerate(r["contrasts"]):
            block = pair_logits[4*i:4*i+4]
            direct = sum((Fraction(u)-Fraction(w))*s for (u,w),s in zip(block,(1,-1,-1,1),strict=True))/4
            m.need(direct==Fraction(v), "pair scalar")
            score[by_time[a]] += Fraction(v)
            score[by_time[b]] -= Fraction(v)
            counts["zero_pairs"] += int(Fraction(v)==0)
        for key, bucket in buckets.items():
            winner = max(bucket,key=lambda e:(score[e],e.t))
            m.need(selected.intersection(bucket)=={winner},"winner")
            if len(bucket)<2:
                continue
            counts["contested_keys"] += 1
            counts["tied_maximum"] += int(sum(score[e]==score[winner] for e in bucket)>1)
            counts["has_retraction"] += int(any(gold[e]==m.RETRACT for e in bucket))
            if sum(gold[e]==m.WRITE for e in bucket)>1:
                counts["multiple_gold_writes"] += 1
                counts["latest_gold_write_won"] += int(winner.y==m.replay(bucket,gold))
            want = m.replay(bucket,gold)
            counts["winner_matches_gold_value"] += int(winner.y==want)
            counts["resolved_matches_gold_value"] += int(m.replay(bucket,acts)==want)
            if winner.y==want and acts[winner]!=m.WRITE:
                counts["correct_winner_suppressed"] += 1
            if c.row["suite"]==m.DOC:
                rev = reversed_docs.pop(c.key)["results"][0]
                counts["raw_winner_order_flips"] += int(winner.t not in rev["selected"])
                counts["raw_winner_target"] += int(winner.y==c.row["target"])
                counts["raw_winner_decoy"] += int(winner.y==c.row["decoy"])
        if c.row["suite"]==m.OOD:
            ids = [o for o in t["observations"] if o["kind"]=="ID"]
            m.need(len(ids)==len(edges)==len(selected),"OOD unary")
            counts["fallback_ln2"] += sum(m.uncertain(tuple(map(Fraction,o["logits"])),m.LN2) for o in ids)
            counts["fallback_tau"] += sum(m.uncertain(tuple(map(Fraction,o["logits"])),Fraction(4)) for o in ids)
            m.need(counts["fallback_tau"]==len(r["fallback"]), "OOD fallback count")
        if not c.hit(r["answer"]):
            if not c.hit(m.resolve(c.graph,c.query,gold)):
                counts["oracle_miss"] += 1
            else:
                x, route = c.query
                for relation in route:
                    group = buckets[x,relation]
                    want = m.replay(group,gold)
                    actual = m.replay(group,acts)
                    if actual!=want:
                        (winner,) = selected.intersection(group)
                        if len(group)==1:
                            cause = "singleton_"+acts[winner]
                        elif winner.y!=want:
                            cause = "contest_wrong_"+gold[winner]
                        else:
                            cause = "contest_correct_then_"+acts[winner]
                        counts[cause] += 1
                        break
                    x = want
                else:
                    raise ValueError("unexplained miss")
        for out in t["results"][1:]:
            counts["gain_vs_"+out["arm"]] += int(c.hit(r["answer"]) and not c.hit(out["answer"]))
            counts["loss_vs_"+out["arm"]] += int(not c.hit(r["answer"]) and c.hit(out["answer"]))
        for name in metrics74.labels(c.row|{"orientation":"original"}):
            groups[name].update(counts)
    m.need(not original and not reversed_docs,"coverage")
    summary = read("SUMMARY.json")
    for k, v in groups.items():
        base = summary["groups"][m.PRIMARY+"/"+k]
        m.need(all(v[x]==base[y] for x,y in (("n","n"),("hit","correct"),("pairs","pairs"),
                                            ("weak","weak"),("selected","selected"))),"summary audit")
        m.need(v["hit"]+v["oracle_miss"]+sum(n for tag,n in v.items() if tag.startswith(("singleton_","contest_")))==v["n"],"partition")
    return dict(posthoc=True,baseline_drift=drift,ood_peak_bytes=board_peaks(),historical_ood=historical_ood(),phase2_manifest=m.sha(OUT/"SHA256SUMS.txt"),groups=groups)


if __name__=="__main__":
    print(m.encode(audit()).decode(),end="")
