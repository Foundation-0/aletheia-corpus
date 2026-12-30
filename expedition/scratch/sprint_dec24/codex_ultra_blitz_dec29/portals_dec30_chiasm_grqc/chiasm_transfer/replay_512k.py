"""Secondary endpoint. Reuse the original CPU stream generator and ledger with saved proposals."""
import csv
import gzip
import json
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ascertainment_gate as ag

root = ag.ASTRA.resolve()
banks, _ = ag.load_tapes()
manifest = dict(reversed(line.split("  ",1)) for line in (root/"SHA256SUMS").read_text().splitlines())
for key in ["design48.py", "workload48.py", "ledger48.py", "semantic58.py", "prompts55.py",
            "streams48.py", "TRIALS.csv.gz", "inputs/prose.gz", "inputs/old.json",
            "inputs/fresh.txt", "inputs/new.txt"] + [f"inputs/pool{s}.gz" for s in ag.SEEDS]:
    ag.check(ag.digest((root/key).read_bytes()) == manifest[key], "source digest "+key)
os.chdir(root)  # Original fixture code resolves relative read paths. All outputs use HERE.
sys.path.insert(0, str(root))
import streams48 as st
from ledger48 import Ledger, event
from semantic58 import operand


def tables(seed, part, gate):
    held = [x[-1] for x in st.samples(seed,part)]
    corpus = st.corpus(seed)
    raw = json.loads(gzip.decompress((root/f"raw/{part}{seed}.data.gz").read_bytes()))
    ag.check(ag.digest("\n".join(held+corpus).encode()) == raw["pin"], "corpus order")
    lens = dict(zip(corpus,raw["lens"][len(held):],strict=True))
    look = {"locked":{}, "primary":{}}
    table = gate.table()
    for text, p in zip(corpus,raw["ptr"][len(held):],strict=True):
        s, _ = ag.unpack(text,p,raw["prompts"][ag.ARM])
        op = operand(p)
        for mode, label in (("locked",s.locked if s else "N"),
                            ("primary",ag.decide(s,gate.cut,table))):
            look[mode][text] = event(op + ["ANR".index(label)])
    ag.check(all(not look["locked"][s][2] for s in st.prose_list()),"filler mutation")
    return lens, look


def answer(tr, branch, sequence, n, lookup):
    # Filler has no mutating proposals. Omitting those steps preserves all
    # confidence comparisons and the relative recency of all successful writes.
    ledger = Ledger()
    for s in tr["base"]:
        ledger.step(*lookup[s])
    x,r,y = tr["facts"][tr["hops"]-1]
    live = ledger.query(x,[r]) == y
    actions = [ledger.step(*lookup[s]) for s in sequence[-1-n:]]
    writes = sum(slot >= 0 for slot,_ in actions[:-1])
    deletes = sum(slot <= -6 for slot,_ in actions[:-1])
    now = ledger.query(x,[r])
    edited = int(live and ((branch == "retract" and not now and deletes == 1)
                           or (branch == "update" and now == tr["new"] and writes == 1)))
    target = tr["new"] if branch == "update" else "" if branch == "retract" else tr["target"]
    query = lookup[tr["q"]][:3] == (tr["query"],tr["rs"],"")
    observed = actions[-1][1]
    ok = int(query and observed == target and (branch != "retract" or edited))
    return dict(correct=ok,answer=observed,target=target,live=int(live),edited=edited,
                writes=writes,deletes=deletes,query_ok=int(query))


def main():
    with gzip.open("TRIALS.csv.gz","rt") as fp:
        saved = {(d["bank"],int(d["seed"]),int(d["trial"]),d["condition"]):d
                 for d in csv.DictReader(fp) if d["arm"]==ag.ARM and d["tokens"]=="524288"}
    stream, writer = ag.csv_buffer("bank seed trial branch hops mode correct live edited writes deletes query_ok pin")
    summary = defaultdict(lambda: defaultdict(lambda: defaultdict(Counter)))
    links = defaultdict(lambda: defaultdict(Counter))
    for bank, part in ag.BANKS.items():
        gate = ag.train_fold(banks,bank)
        st.select(part)
        for seed in ag.SEEDS:
            lengths, look = tables(seed, part, gate)
            by = st.partitions(lengths)
            for i in range(24):
                tr = st.trial(seed,524288,i)
                for mode, lookup in look.items():
                    for j, text in zip(tr["order"],tr["base"],strict=True):
                        if j >= tr["hops"]:
                            continue
                        x, r, y = tr["facts"][j]
                        ev = lookup[text]
                        exact = ev[:3] == (x,[r],y)
                        links[bank][mode].update(total=1, exact=int(exact),
                            exact_write=int(exact and ev[-1] == 0), **{"ANR"[ev[-1]]: 1})
                for b, seq, n in st.episodes(tr,lengths,by):
                    ref = saved.pop((bank,seed,i,b))
                    ag.check(st.encoded_identity(seq,lengths) == (524288,ref["pin"]), "stream identity")
                    for mode, lookup in look.items():
                        ans = answer(tr,b,seq,n,lookup)
                        if mode == "locked":
                            ag.check(all(str(v)==ref[k] for k,v in ans.items()),"locked ledger parity")
                        counts = {k:v for k,v in ans.items() if type(v)==int}
                        summary[bank][mode][b].update(n=1,**counts)
                        writer.writerow([bank,seed,i,b,tr["hops"],mode,*counts.values(),ref["pin"]])
    ag.check(not saved,"trial coverage")
    (HERE/"TRIALS_512K.csv").write_text(stream.getvalue())
    (HERE/"LEDGER_512K.json").write_bytes(ag.serialize(summary))
    (HERE/"REQUIRED_512K.json").write_bytes(ag.serialize(links))
    for bank, modes in summary.items():
        for mode, counts in modes.items():
            print(bank, mode, [(k,v["correct"],v["edited"],v["writes"],v["deletes"]) for k,v in counts.items()])


if __name__ == "__main__":
    main()
