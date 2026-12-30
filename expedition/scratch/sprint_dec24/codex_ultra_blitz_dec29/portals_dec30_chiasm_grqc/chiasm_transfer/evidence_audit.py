"""Offline source and ASTRA-61 readback. Never import the caller or accelerator libraries."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
C = HERE.parent/"chiasm"
K = HERE.parents[1]/"kernels103_graph_intelligence"
A = HERE.parents[1]/"astra58_gpu_prompt_cascade_512k"
M = C/"src_main/chiasm-main"
RUN = K/"stage1_gpu_run"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def blob(path):
    return subprocess.check_output(["git","hash-object",str(path)],text=True).strip()


def audit():
    pr = json.loads((C/"pr_20.json").read_bytes())
    changes = json.loads((C/"pr_20_files.json").read_bytes())
    tree = json.loads((C/"git_tree.json").read_bytes())
    pins = {x["path"]:x["sha"] for x in tree["tree"]}
    src = M/"src/chiasm_core"
    files = [src/x for x in ["caller.hpp","cavity_phase.hpp","channel.hpp","stats.hpp",
             "sv_placement.hpp","sv_genotype.hpp","sv_exposure.hpp","sv_molecule.hpp",
             "sv_flow.hpp","sv_paths.hpp","hap/hapchunk.hpp","hap_bridge.hpp"]]+[M/"docs/constants.md"]
    for f in files:
        check(blob(f) == pins[str(f.relative_to(M))], "main blob "+f.name)
    check((src/"stats.hpp").read_bytes() == (HERE/"upstream/stats.hpp").read_bytes(), "stats source")
    patch = HERE/"pr20.diff"
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        root = Path(tmp)
        head = root/"src/chiasm_core/trio_joint.hpp"
        head.parent.mkdir(parents=True)
        head.write_bytes((HERE/"upstream/trio_joint.hpp").read_bytes())
        test = root/changes[1]["filename"]
        test.parent.mkdir()
        test.write_text("".join(s[1:]+"\n" for s in changes[1]["patch"].splitlines()[1:]))
        def git(*args):
            return subprocess.check_output(["git","apply",*args,str(patch)],cwd=root,text=True)
        git("-R")
        base = blob(head)
        check(base == "038d86071614846f6fdd7eee72b7213f7e7b5e6d" and not test.exists(),"base")
        stats = git("--numstat").splitlines()
        git()
        for s, d in zip(stats, changes, strict=True):
            check(s.split() == [str(d["additions"]),str(d["deletions"]),d["filename"]], "numstat")
            check(blob(root/d["filename"]) == d["sha"], "PR head blob")
    check(pr["changed_files"]==len(changes)==2 and pr["additions"]==2597 and pr["deletions"]==134,"PR totals")
    metadata = dict(base=pr["base"]["sha"],head=pr["head"]["sha"],base_blob=base,stat=stats,
                    main=tree["sha"],head_blobs={d["filename"]:d["sha"] for d in changes})
    config = json.loads((RUN/"config.json").read_bytes())
    data = json.loads((RUN/"results.json").read_bytes())
    files += [K/"stage1_harness"/k for k in config["source"]]
    for k,v in config["source"].items():
        check(hashlib.sha256((K/"stage1_harness"/k).read_bytes()).hexdigest()==v,"harness changed")
    files += [RUN/f for f in ("results.json","config.json","paired_negatives.csv")]
    for line in (RUN/"SHA256SUMS").read_text().splitlines():
        h, fname = line.split(maxsplit=1)
        if (RUN/fname) in files:
            check(hashlib.sha256((RUN/fname).read_bytes()).hexdigest() == h, "ASTRA-61 seal")
    counts = {}
    for arm in ("0","1"):
        groups = [x for arms in data["results"].values() for name,x in arms[arm].items()
                  if name.startswith("ood/")]
        check(len(groups)==9, "seed-length grid")
        fields = ("queries","query_ok","correct","chain_correct","required","bound","current_to_retract","write_ok")
        counts[arm] = {}
        for mode in ("actual_locked","arm0_locked_binding","negated"):
            def metrics(x):
                if mode == "negated":
                    return x["branches"]["negated"]
                if mode == "actual_locked":
                    return x[mode]["counts"]
                return x[mode]
            counts[arm][mode] = {f:sum(metrics(g).get(f,0) for g in groups) for f in fields}
    with (RUN/"paired_negatives.csv").open() as fp:
        neg = [r for r in csv.DictReader(fp) if r["arm"]=="1" and r["key"].endswith("/negated")
               and r["key"].startswith("ood/")]
    intact = [r for r in neg if r["clean_intact"]=="1"]
    lost = sum(r["lost"]=="1" and r["op"]=="WRITE" and r["effect"]=="UPDATED" and
               r["returned_false"]=="1" for r in intact)
    check((len(neg),len(intact),lost)==(72,11,11),"paired failure")
    files += [C/"pr_20.json", C/"pr_20_files.json", C/"git_tree.json", A/"ASTRA58_GPU_REPORT.md",
              K/"KERNELS_103_DIGEST.md",K/"ASTRA59_KERNELS103_REPORT.md", K/"ASTRA61_GPU_KERNELS103_REPORT.md"]
    return dict(pr20=metadata, run_dir=RUN.resolve().name, astra61=counts,
                negations=dict(total=len(neg),intact=len(intact),overwritten=lost),
                inputs={str(p.relative_to(HERE.parents[1])):hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in files})


if __name__ == "__main__":
    report = audit()
    (HERE/"SOURCE_AUDIT.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    print(report["pr20"], report["astra61"]["1"],report["negations"])
