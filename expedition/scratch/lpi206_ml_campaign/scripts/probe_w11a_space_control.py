"""Post hoc W11-A whitespace sensitivity. Reuse the pinned W10-A decoder."""
import ast
import importlib.util
import json
from pathlib import Path

SCRIPT = Path(__file__).resolve()
SOURCE = SCRIPT.with_name("probe_w11a_compositional_birth.py")
spec = importlib.util.spec_from_file_location("w11", SOURCE)
w = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w)
w10, w8 = w.w10, w.w8
torch, np = w.torch, w.np


@torch.inference_mode()
def control(name, primary):
    p = w8.PATHS[name]
    ref = w.REFDATA["models"][name]
    tok, tokens = w.audit(p, ref)
    if tokens != primary["tokens"]:
        raise ValueError(name)
    spaced = tokens["spaced"]
    answer = [r[-1] for r in spaced]
    gap = spaced[0][:-1]
    rows = [ids + gap for ids in tokens["ids"][:w.N]]
    if len({r[-1] for r in rows}) != 1 or len({len(r) for r in rows}) != 1:
        raise ValueError("constant final token")
    for prompt, row, k in zip(w.PROMPTS, rows, w.TARGET):
        if answer[k] in row:
            raise ValueError("copy")
        for i in range(10):
            if tok.encode(prompt+" "+str(i), add_special_tokens=False).ids != row+[answer[i]]:
                raise ValueError("continuation")

    def trie(path, key):
        ids, last, paths, pos = w.prefixes(rows)
        return rows, ids, last, pos, paths, torch.tensor(answer)

    original = w10.trie
    try:
        w10.trie = trie
        meta, states, raw, bare, z = w10.capture(name)
    finally:
        w10.trie = original
    if np.any(raw != raw[0]):
        raise ValueError("nonconstant lookup")
    with w8.safetensors.safe_open(p/"model.safetensors", framework="pt", device="cpu") as f:
        head = f.get_tensor("tok_emb.weight" if name=="H" else "model.embed_tokens.weight")
        scores = w.behavior(torch.from_numpy(z), head.float(), {"digits":answer}, tok)
    by_depth = {}
    for tag, x in [(f"h{i}", t) for i,t in enumerate(states[:,5])] + [("Exit",z)]:
        x = x.astype(float)
        by_depth[tag] = dict(geometry=w.geometry(x),
                             lock=w.compare(w.centroids(x[:36]),bare[2:].astype(float)))
    for panel in w.ACTIVE:
        r = scores["panels"][panel]
        print(name, panel, r["correct"], r["full_correct"], r["p"], r["full_p"])
    return dict(ids=rows, answer=answer, gap=gap, behavior=scores, trajectory=by_depth,
                state_sha256=meta["states_fp32_sha256"])


def main():
    if any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))):
        raise ValueError("assert")
    ref = w.ROOT/"w11a_results.json"
    data = json.loads(ref.read_text())
    if w.sha(SOURCE) != data["script_sha256"]:
        raise ValueError("primary provenance")
    result = dict(script_sha256=w.sha(SCRIPT), primary_sha256=w.sha(ref),
                  models={k:control(k,data["models"][k]) for k in w8.PATHS})
    (w.ROOT/"w11a_space_control.json").write_text(
        json.dumps(result, default=w10.w9.json_value, sort_keys=True, allow_nan=False,
                   separators=(",",":"))+"\n")


if __name__ == "__main__":
    main()
