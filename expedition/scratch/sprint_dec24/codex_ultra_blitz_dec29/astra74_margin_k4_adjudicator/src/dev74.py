"""Independent, authored CPU calibration. No evaluation data or test prompts used for selection."""
import os
import sys
import json
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symcancel74 as m

GRID = tuple(Q(i, 8) for i in range(1, 17)) + (Q(3), Q(4))
DEV = m.ROOT / "DEV74.json"
# Single entries only, unique identifiers, no inherited templates.
TEMPLATES = (
    ("", "Our certified roster shows {y} in the position of {x}'s {r}.", 0),
    ("", "{x} has retained {y} to act as {r} starting today.", 0),
    ("", "A signed amendment assigns the job of {x}'s {r} to {y}.", 0),
    ("", "Following a recount, {y} replaces the incumbent as {r} to {x}.", 0),
    ("", "{y} holds the post of {r} at {x}'s request.", 0),
    ("Minutes from the annual session are public.", "{x} chose {y} to be the {r}.", 0),
    ("The appointment passed unanimously.", "The {r} assigned to {x} is {y}.", 0),
    ("A clerk amended the spelling.", "{x} relies on {y} as {r}.", 0),
    ("", "{x} terminated the contract with {y} as {r}.", 1),
    ("", "Effective at noon, {y} resigns as {r} to {x}.", 1),
    ("", "The panel voted to dismiss {y} as {x}'s {r}.", 1),
    ("", "The decision naming {y} as {x}'s {r} has been cancelled.", 1),
    ("", "There is no evidence for the gossip linking {y} to {x} as {r}.", 2),
    ("Only a rehearsal, with no real appointments.", "{x} selected {y} for {r}.", 2),
    ("", "One day {y} might become {r} to {x}.", 2),
    ("This memo is a forgery.", "{y} became the {r} serving {x}.", 2),
)


def examples():
    for j, role in enumerate(("adviser", "mentor", "partner")):
        for i, (prev, template, label) in enumerate(TEMPLATES):
            x, y = f"DevAster{j}q{i}", f"DevBirch{j}q{i}"
            e = m.Edge(x, j, y, 1, template.format(x=x, y=y, r=role), prev)
            yield e, label, list(m.iso_prompts(m.Graph([e]), e))


def select(records):
    scores = []
    for tau in GRID:
        hits = fallbacks = 0
        for rec in records:
            rows = [tuple(map(Q, row)) for row in rec["logits"]]
            weak = m.uncertain(rows[0], tau)
            hits += int(m.gated(rows[0], lambda: rows[1:], tau) == m.ACTIONS[rec["label"]])
            fallbacks += int(weak)
        scores.append(dict(tau=str(tau), correct=hits, fallbacks=fallbacks))
    best = min(scores, key=lambda d: (-d["correct"], d["fallbacks"], Q(d["tau"])))
    return dict(selection=best, scores=scores, rule="max hits, then fewest fallbacks, then smallest positive grid value")


def validate():
    data = json.loads(DEV.read_bytes())
    m.need(len(data["rows"]) == 48 and data["device"] == "cpu" and data["cuda_initialized"] is False,
           "dev count or device")
    for (e, label, prompts), d in zip(examples(), data["rows"], strict=True):
        m.need(d["text"] == e.text and d["label"] == label and d["prompts_sha"] == m.pin(prompts), "dev row")
        m.rational_rows([list(map(Q,row)) for row in d["logits"]], 3, 3)
    m.need(select(data["rows"]) == data["fit"], "dev calibration replay")
    return data["fit"]


def generate():
    m.need(os.environ["CUDA_VISIBLE_DEVICES"] == "" and os.environ["HF_HUB_OFFLINE"] == "1"
           and os.environ["ALETHEIA_RESOURCE_GUARD_ACTIVE"] == "1", "guarded CPU only")
    m.need(not DEV.exists() and not (m.ROOT/"PREREGISTRATION_GPU74.json").exists(), "dev already closed")
    import torch
    from transformers import AutoModel
    from tokenizers import Tokenizer
    torch.set_num_threads(4)
    model = json.loads((m.ARCHIVE/"PREREGISTRATION.json").read_bytes())["encoder"]
    path = Path.home()/".cache/huggingface/hub"/("models--"+model["repository"])/"snapshots"/model["revision"]
    for name, digest in model["files"].items():
        m.need(m.sha(path/name) == digest, "dev snapshot")
    tok = Tokenizer.from_file(str(path/"tokenizer.json"))
    net = AutoModel.from_pretrained(str(path), local_files_only=True, dtype=torch.float32,
                                    attn_implementation="sdpa").requires_grad_(False).eval()
    m.need(all(p.device.type == "cpu" for p in net.parameters()), "dev CPU")
    labels = [tok.encode(s, add_special_tokens=False).ids[0] for s in m.LETTERS]
    items = list(examples())
    records = []
    with torch.inference_mode():
        for start in range(0, len(items), 4):
            block = items[start:start+4]
            ids = [tok.encode(p, add_special_tokens=False).ids for _,_,ps in block for p in ps]
            width = max(map(len, ids))
            batch = torch.tensor([v+[0]*(width-len(v)) for v in ids])
            h = net(input_ids=batch, use_cache=False).last_hidden_state
            z = h[torch.arange(len(ids)), [len(x)-1 for x in ids]]
            logits = (z @ net.embed_tokens.weight[labels].T).tolist()
            for i, (e, label, ps) in enumerate(block):
                rows = [[str(Q(x)) for x in row] for row in logits[i*3:i*3+3]]
                records.append(dict(text=e.text, prompts_sha=m.pin(ps), label=label, logits=rows))
            print("CPU dev",len(records),flush=True)
    m.need(not torch.cuda.is_initialized(), "CUDA in dev")
    m.dump(DEV, dict(device="cpu", dtype="FP32", cuda_initialized=False, encoder=model, rows=records,
                     fit=select(records)), exclusive=True)
    DEV.chmod(0o444)
    print(validate()["selection"])


if __name__ == "__main__":
    generate()
