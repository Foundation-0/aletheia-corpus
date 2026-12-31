"""Sealed generators and split identities. Use inherited batteries without substitution."""
import sys, os, json, re, random, gzip, functools, math
from collections import defaultdict, Counter
from pathlib import Path
ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent / "astra67_sparse_nli_gate"
sys.path.insert(0,str(PREV))
import design67 as H
from design67 import D, F, SEEDS, LENS, SRC, CLASSES, OPS, GOLD, REL, need, sha, pin, load, Ledger, normalize, tokenizer
from prompts69 import PROMPTS, ANSWERS, AXES, zero_shot
from fresh69 import FRESH, QUESTION, prose

PARTS=(*H.PARTS,"T4")
TEST=(2,3,4,5)
ARMS=("0a","Z0v2","Z1v2_Gate","Z1v2_Pure","Z2v2_OOF","Z2v2_InSample","4")
HEADS=("probe","zero","gate","pure","oof","insample")
MODEL=(*HEADS,"gold")
PRIORITY=(1,2,3,4,5)
PARAMETERS=(13831,0,26,56,72,72,0)
GRID={name:[0.0005,0.01,0.1]+([] if name=="gate" else [1.0]) for name in HEADS[2:]}
# Each prompt is an independent causal row. Bucket per question, independent of peers.
BINS=((64,40),(72,32),(80,32),(88,32),(96,24),(112,24),(128,20),(160,16),(192,12),(384,6))

def folds():
    out={}
    for c,frames in enumerate(H.forms(0)):
        keys=sorted(map(normalize,frames))
        need(len(set(keys))==8,"frame count")
        for j,k in enumerate(keys):
            need(k not in out,"cross-class duplicate")
            out[k]=j%4
    need(Counter(out.values())=={f:14 for f in range(4)},"fold balance")
    return out

def row_frame(t):
    group=H.forms(0)[t["cls"]]
    return normalize(group[t["group"]%len(group)])

def fold_plan(s):
    index=folds()
    rows=H.pairs(s,0)
    assign=[index[row_frame(t)] for t in rows]
    out=[]
    for f in range(4):
        tr=[i for i,j in enumerate(assign) if f!=j]
        te=[i for i,j in enumerate(assign) if f==j]
        a,b=({row_frame(rows[i]) for i in v} for v in (tr,te))
        need(not a&b and len(a)==42 and len(b)==14 and len(te)==784,"template split")
        out.append(dict(fold=f,fit_indices=pin(tr),held_indices=pin(te),fit=len(tr),held=len(te),overlap=len(a&b)))
    return out
def weights():
    return [
        str(p)
        for p in ROOT.rglob("*")
        if p.is_file()
        and p.suffix.lower()
        in {
            ".pt",
            ".pth",
            ".bin",
            ".safetensors",
            ".ckpt",
            ".onnx",
            ".pkl",
            ".npz",
            ".npy",
            ".gguf",
            ".h5",
            ".weights",
        }
    ]


def write(name, data, seal=False):
    p = ROOT / name
    with p.open("x" if seal else "w") as f:
        json.dump(data, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    if seal:
        p.chmod(0o444)


def read(name):
    return load(ROOT / name)


def archive(name, data):
    (ROOT / name).write_bytes(
        gzip.compress(
            json.dumps(data, allow_nan=False, separators=(",", ":")).encode(),
            compresslevel=4,
            mtime=0,
        )
    )


def restore(name):
    return json.loads(gzip.decompress((ROOT / name).read_bytes()))


def tape_name(s, p):
    return f"{PARTS[p]}_{s}.json.gz"


def key(s, p):
    return f"{PARTS[p]}_{s}"


def seed_for(s, p):
    return s + 267000 if p == 5 else H.seed_for(s, p)


def names(s, p):
    return D.names(seed_for(s, p), min(2, p))


def forms(p):
    return FRESH if p == 5 else H.forms(p)


def pairs(s, p):
    if p < 5:
        return H.pairs(s, p)
    result = list(D.pairs(seed_for(s, p), 2))
    for row in result:
        x, r, y = row["gold"]
        row["text"] = FRESH[row["cls"]][row["group"] % 6].format(x=x, r=REL[r], y=y)
    return result


def cases(s, p):
    if p < 5:
        return H.cases(s, p)
    # Draw facts and template indices like T1, independently seeded. No rejection sampling.
    result = list(D.streams(seed_for(s, p), 2))
    for case in result:
        for item in case["rows"]:
            text, c, (x, r, y) = item
            i = [D.say(2, c, j, x, r, y) for j in range(6)].index(text)
            item[0] = FRESH[c][i].format(x=x, r=REL[r], y=y)
        x, rs = case["query"]
        case["q"] = QUESTION.format(x=x, r=" of the ".join(REL[j] for j in rs[::-1]))
    return result


@functools.lru_cache(None)
def fillers(p):
    if p < 5:
        return H.fillers(p)
    return prose(tokenizer())

def answer_ids():
    ids = [
        [tokenizer().encode(w, add_special_tokens=False).ids for w in group]
        for group in ANSWERS
    ]
    need(all(len(z) == 1 for v in ids for z in v), "atomic token")
    need(len({z[0] for v in ids for z in v}) == 12, "token aliases")
    return [[z[0] for z in v] for v in ids]


def render(t, op):
    x, rs, y, _ = op
    need(x and y and len(rs) == 1, "proposal only")
    return [q.format(clause=t, x=x, r=REL[rs[0]], y=y) for q in PROMPTS]


def texts(s, p):
    return list(
        dict.fromkeys(
            fillers(p)
            + [r["text"] for r in pairs(s, p)]
            + [t for c in cases(s, p) for t in [c["q"]] + [u[0] for u in c["rows"]]]
        )
    )


def audit():
    # Blind audit. Emit counts and commitments only for inherited held-out data.
    prior=H.audit()
    need(prior==load(PREV/"PREREGISTRATION.json")["audit"],"historical audit")
    known={part:[f for group in forms(p) for f in group]+[([*D.QUESTIONS,F.QUESTION,H.QUESTION])[p]]
           for p,part in enumerate(H.PARTS)}
    # Only the vocabulary and frame inventory are needed to check disjointness.
    here = Path.cwd()
    try:
        os.chdir(SRC)
        import design48 as old

        known["OOD-58"] = [u[2] for u in old.NEW] + old.QTEST + old.Q
        known["other_ood"] = [u[2] for u in old.FRESH + old.OLD["frames"]]
        seen = {x.lower() for group in old.vocabs().values() for x in group}
    finally:
        os.chdir(here)
    seen.update(x.lower() for p in range(5) for s in SEEDS for x in names(s, p))
    known["pointer"] = []
    neutral = set(map(normalize, restore(SRC / "inputs/prose.gz") + fillers(3) + fillers(4)))
    for s in SEEDS:
        bank = restore(SRC / f"inputs/pool{s}.gz")
        seen.update(x.lower() for x in bank["names"])
        for _, x, rs, y, t in bank["train"]:
            neutral.add(normalize(t))
            for v, sub in [(x, "{x}"), (y, "{y}")]:
                if v:
                    seen.add(v.lower())
                    t = t.replace(v, sub)
            for r in REL:
                t = t.replace(r, "{r}")
            known["pointer"].append(t)
    candidates = [normalize(t) for group in FRESH for t in group] + [
        normalize(QUESTION)
    ]
    fresh = [v.lower() for s in SEEDS for v in names(s, 5)]
    overlap = {
        k: len(set(map(normalize, fs)).intersection(candidates))
        for k, fs in known.items()
    }
    overlap.update(
        names=len(seen.intersection(fresh)),
        prose=len(neutral.intersection(map(normalize, fillers(5)))),
    )
    fs=fillers(5)
    nf=set(map(normalize,fs))
    for part,bank in known.items():
        overlap["filler_vs_"+part]=len(nf.intersection(map(normalize,bank)))
    overlap["frame_vs_prose"]=len(neutral.intersection(candidates))
    need(not any(overlap.values()) and len(set(fresh))==432,"disjointness "+str(overlap))
    need(len(nf)==len(fs)==336 and len(set(candidates))==43 and list(map(len,FRESH))==[6]*7,"inventory")
    lengths=[len(e.ids) for e in tokenizer().encode_batch(fs,add_special_tokens=False)]
    need(Counter(lengths)=={n:16 for n in range(10,31)},"prose BPE")
    return dict(inherited_sha=pin(prior), T4_templates=FRESH,T4_question=QUESTION,
                overlap=overlap,entities=pin(fresh),unique_names=len(set(fresh)),normalized=candidates,
                prose=pin(fs),chunks=len(fs),bpe_lengths=lengths,
                fixtures={key(s,5):dict(pairs=pin(pairs(s,5)),queries=pin(cases(s,5)),clauses=pin(texts(s,5)),seed=seed_for(s,5)) for s in SEEDS})

def contexts(s, p, tape):
    lens = {t: item[0] for t, item in tape.items()}
    by = defaultdict(list)
    for t in fillers(p):
        if 10 <= lens[t] <= 30:
            need(not tape[t][1][2], "nonneutral filler " + t)
            by[lens[t]].append(t)
    need(set(by) == set(range(10, 31)), "length coverage")
    seed = seed_for(s, p)
    prefix = []
    for row in pairs(s, p)[::2]:
        g = random.Random(seed * 391 + row["group"])
        seq = list(D.pad(g, row["length"] - lens[row["text"]], by)) + [row["text"]]
        need(sum(map(lens.get, seq)) == row["length"], "probe length")
        prefix.append(pin(seq))
    streams = []
    for case in cases(s, p):
        seq = list(D.sequence(seed, case, lens, by))
        need(sum(map(lens.get, seq)) == case["length"], "query length")
        streams.append(seq)
    return pin(prefix), streams


def renamed(s, p):
    aliases = D.names(seed_for(s, p) + 9013, min(p, 2))
    random.Random(500 + seed_for(s, p)).shuffle(aliases)
    alias = dict(zip(names(s, p), aliases, strict=True))
    need(not set(alias).intersection(aliases), "fresh aliases")
    return alias, [
        re.sub("[A-Za-z]+", lambda m: alias.get(m[0], m[0]), r["text"])
        for r in pairs(s, p)[::2]
    ]
