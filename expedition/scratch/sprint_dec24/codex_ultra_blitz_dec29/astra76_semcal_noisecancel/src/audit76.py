"""Post-run comparisons. Archive labels are joined only to completed observations."""
import bisect
import gzip
import json
import sys
from collections import Counter,defaultdict
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from archive76 import M, PREV, OUT, ROOT, DOC, OOD, LENGTHS, cpu, archive, read, sha, need, encode
import det_graph as d
import metrics76 as metrics

CAUSES = ("oracle_miss","singleton_NONBINDING","singleton_BINDING_RETRACT",
          "contest_wrong_NONBINDING","contest_wrong_BINDING_WRITE",
          "contest_correct_then_NONBINDING","contest_correct_then_BINDING_RETRACT")


def classify(case,graph,actions,gold):
    if not case.hit(M.resolve(case.graph,case.query,gold)):
        return CAUSES[0],{}
    x,path = case.query
    for hop,r in enumerate(path):
        bucket = graph[x,r]
        want = M.replay(bucket,gold)
        actual = M.replay(bucket,actions)
        if actual==want:
            x=want
            continue
        info = dict(hop=hop+1,subject=x,relation=r,expected=want,actual=actual,
                    edges=[[e.t,e.y,gold[e],actions[e]] for e in bucket])
        if len(bucket)==1:
            return "singleton_"+actions[bucket[0]],info
        last = next(e for e in reversed(bucket) if gold[e]!=M.IGNORE)
        effective = next((e for e in reversed(bucket) if actions[e]!=M.IGNORE),None)
        need(gold[last]==M.WRITE and last.y==want,"gold terminal write")
        if effective is not None and effective!=last:
            # A surviving stale write is distinct from an ignored correct write with no survivor.
            if gold[effective]==M.IGNORE or actions[effective]==M.WRITE:
                return ("contest_wrong_NONBINDING" if gold[effective]==M.IGNORE else "contest_wrong_BINDING_WRITE"),info
        return "contest_correct_then_"+actions[last],info
    raise ValueError("unexplained miss "+case.key)


def board_peaks():
    data=json.loads(gzip.decompress((OUT/"NVML.json.gz").read_bytes()))
    samples=data["trace"]
    times=[v[0] for v in samples]
    intervals=sorted(b-a for a,b in zip(times,times[1:]))
    peaks={}
    for n in LENGTHS:
        spans=[v for k,v in data["meters"].items() if k.startswith(f"{OOD}/{n}/") and k.endswith("/original")]
        need(len(spans)==72,"meter population")
        points=[]
        for s in spans:
            (a,b),=s["intervals"]
            points.extend([a,b])
            points.extend(samples[bisect.bisect_right(times,a[0]):bisect.bisect_left(times,b[0])])
        peaks[str(n)]=dict(allocated=max(s["peak_bytes"] for s in spans),
                           reserved=max(s["reserved_bytes"] for s in spans),nvml=max(p[2] for p in points))
    return dict(ood=peaks,samples=len(samples),median_gap_ns=intervals[len(intervals)//2],
                max_gap_ns=max(intervals),span_count=len(data["meters"]))


def audit():
    cpu()
    need(read(OUT/"VERDICT.json")["cpu_replay"],"replay required")
    summary=read(OUT/"SUMMARY.json")
    trace=json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
    old=json.loads(gzip.decompress((PREV/"phase2/OUTPUTS.json.gz").read_bytes()))
    original={t["key"]:t for t in trace if t["key"].endswith("/original")}
    historic={t["key"]:t for t in old if t["key"].endswith("/original")}
    groups=defaultdict(lambda:defaultdict(Counter))
    errors={}
    f=archive()
    genres=defaultdict(lambda:defaultdict(Counter))
    forms=[(cue,frame) for kind,cue,frame in f.O.forms("new")[:38] if kind=="plain"]
    for case in M.fixtures(f):
        key=case.key+"/original"
        t=original.pop(key)
        previous=historic.pop(key)
        edges=M.candidates(case.graph,case.query)
        gold={e:M.annotated(case.gold.get(e.text,3)) for e in edges}
        graph=M.buckets(edges)
        if case.row["suite"]==OOD:
            seed,length,trial = (int(case.row[k]) for k in ("seed","length","trial"))
            mapping={frame.format(x=x,y=y,r=f.REL[r]):cue
                     for x,r,y in f.S.trial(seed,length,trial)["facts"] for cue,frame in forms}
        results={r["arm"]:r for r in t["results"]}
        ref=case.hit(results[metrics.REF]["answer"])
        ablation=case.hit(results[metrics.ABLATION]["answer"])
        baseline={r["arm"]:r["answer"] for r in previous["results"]}
        for arm,result in results.items():
            need(result["offsets"]==[e.t for e in edges],"offset join")
            acts={e:M.ACTIONS[d.ACTIONS.index(a)] for e,a in zip(edges,result["actions"],strict=True)}
            answer=result["answer"]
            need(M.resolve(case.graph,case.query,acts)==answer,"independent replay")
            hit=case.hit(answer)
            cnt=Counter(n=1,hit=hit,gain_vs_ablation=hit*(1-ablation),loss_vs_ablation=ablation*(1-hit),gain_vs_ref=hit*(1-ref),loss_vs_ref=ref*(1-hit),
                        both_right=hit*ref,both_wrong=(1-hit)*(1-ref),edges=len(edges))
            for label in (M.FIXED,M.LN,M.PRIMARY):
                prior=case.hit(baseline[label])
                cnt["gain_vs_74_"+label]+=hit*(1-prior)
                cnt["loss_vs_74_"+label]+=prior*(1-hit)
                cnt["changed_vs_74_"+label]+=int(answer!=baseline[label])
            for e in edges:
                if case.row["suite"]==OOD:
                    need(gold[e]==M.WRITE,"OOD write")
                    cue,role=mapping[e.text],f.REL[e.r]
                    for k in ("all",cue,"role/"+role,cue+"/"+role):
                        counter=genres[arm][k]
                        counter["n"]+=1
                        counter[acts[e]]+=1
                cnt["gold_"+gold[e]]+=1
                cnt[gold[e]+"_to_"+acts[e]]+=1
            for bucket in graph.values():
                if len(bucket)<2:
                    continue
                cnt["contested_keys"]+=1
                want=M.replay(bucket,gold)
                ok=int(M.replay(bucket,acts)==want)
                cnt["resolved_correct"]+=ok
                if sum(gold[e]==M.WRITE for e in bucket)>1:
                    cnt["multiple_writes"]+=1
                    cnt["latest_resolved"]+=ok
                    if all(acts[e]==M.WRITE for e in bucket if gold[e]==M.WRITE):
                        cnt["all_writes_recognized"]+=1
                        cnt["all_writes_recognized_and_resolved"]+=ok
            if not hit:
                cause,detail=classify(case,graph,acts,gold)
                need(cause in CAUSES,"unmapped cause "+cause)
                cnt[cause]+=1
                errors[arm+"/"+case.key]=dict(cause=cause,**detail)
            for group in metrics.labels(case.row|dict(orientation="original")):
                groups[arm][group].update(cnt)
    need(not original and not historic,"unjoined case")
    for arm,by_suite in groups.items():
        for name,counts in by_suite.items():
            base=summary["groups"][arm+"/"+name]
            for cause in CAUSES:
                counts[cause]+=0
            need(counts["hit"]==base["correct"] and counts["n"]==base["n"] and
                 counts["n"]==counts["hit"]+sum(counts[k] for k in CAUSES),"partition")
    need(all(genres[a]["all"]["n"]==876 for a in metrics.ARMS),"OOD reachability")
    return dict(ood_reachable_by_form=genres,ood_forms=dict(forms),posthoc=True,phase2_manifest=sha(OUT/"SHA256SUMS.txt"),causes=CAUSES,groups=groups,
                telemetry=board_peaks(),misses=errors)


if __name__=="__main__":
    sys.stdout.buffer.write(encode(audit()))
