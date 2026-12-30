"""Check held-out windows reserved for the two designs outside the pilot."""
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pilot_stage1 as p


def grams(row):
    return {row[i:i + 64] for i in range(len(row) - 63)}


def verify():
    seen = set()

    def register(rows):
        tokens = set()
        for row in rows:
            tokens.update(grams(row))
        p.require(seen.isdisjoint(tokens), "64-byte overlap")
        seen.update(tokens)

    register(p.dataset(p.read_plan("train")))
    snapshot = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/"
                    "snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306")
    data = dict(base_A=str(snapshot), sha256={}, arms={"A": {}, "C": {}}, intersection_64grams=0)
    for f in ("tokenizer.json", "LICENSE", "config.json", "model.safetensors"):
        with (snapshot / f).open("rb") as stream:
            data["sha256"][f] = hashlib.file_digest(stream, "sha256").hexdigest()
    p.require(data["sha256"]["model.safetensors"] ==
              "dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee", "base drift")
    for key in p.LOCKS:
        plan = p.read_plan(key)
        rows = p.dataset(dict(plan, count=480))
        register(rows[:256])
        local = set().union(*(grams(row) for row in rows[:256]))
        kept = []
        for i, row in enumerate(rows[256:], 256):
            tokens = grams(row)
            if local.isdisjoint(tokens):
                local.update(tokens)
                kept.append(i)
        p.require(len(kept) >= 192, "insufficient unique windows")
        for arm, start in (("A", 0), ("C", 96)):
            indices = kept[start:start + 96]
            block = [rows[i] for i in indices]
            register(block)
            obj = dict(artifact=plan["sha256"], root=plan["root"], input_plan=p.LOCKS[key],
                       indices=indices, count=96, study=arm + "-" + plan["study"],
                       selected=p.digest(b"".join(block)), seed=plan["seed"] + 256 + start)
            obj["lock"] = p.digest(p.canonical(obj).encode())
            data["arms"][arm][key] = obj
    return data


if __name__ == "__main__":
    print(p.canonical(verify()))
