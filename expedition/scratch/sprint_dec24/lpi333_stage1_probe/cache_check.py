"""Read only config/tokenizer metadata and safetensors headers of official Qwen2.5 snapshots."""
import hashlib
import json
from pathlib import Path

HUB = Path.home() / ".cache/huggingface/hub"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def snapshot(path):
    def read(name):
        return json.loads((path / name).read_bytes())
    config = read("config.json")
    tok = read("tokenizer.json")
    vocab = read("vocab.json")
    require(vocab == tok["model"]["vocab"], "inconsistent BPE")
    ids = {i: token for token, i in vocab.items()}
    require(len(ids) == len(vocab), "duplicate ID")
    for item in tok["added_tokens"]:
        require(ids.setdefault(item["id"], item["content"]) == item["content"], "ID collision")
    require(sorted(ids) == list(range(len(ids))), "ID gap")
    files = ("tokenizer.json", "merges.txt", "vocab.json", "tokenizer_config.json", "config.json")
    hashes = {f: hashlib.sha256((path / f).read_bytes()).hexdigest() for f in files}
    weights = {}
    index = path / "model.safetensors.index.json"
    lookup = read(index.name)["weight_map"] if index.exists() else None
    shards = sorted(set(lookup.values())) if lookup else ["model.safetensors"]
    sizes = {}
    for name in shards:
        require(Path(name).name == name, "shard name")
        file = path / name
        sizes[name] = file.stat().st_size
        with file.open("rb", buffering=0) as handle:
            n = int.from_bytes(handle.read(8), "little")
            require(0 < n <= 16000000, "header size")
            header = json.loads(handle.read(n))
        header.pop("__metadata__", None)
        end = 0
        for key, item in sorted(header.items(), key=lambda kv: kv[1]["data_offsets"]):
            start, stop = item["data_offsets"]
            require(start == end < stop and key not in weights, "offsets or duplicate")
            require(lookup is None or lookup[key] == name, "wrong shard")
            weights[key] = item
            end = stop
        require(end + n + 8 == sizes[name], "truncated or trailing data")
    require(lookup is None or lookup.keys() == weights.keys(), "index mismatch")
    emb = weights["model.embed_tokens.weight"]
    require(emb["shape"] == [config["vocab_size"], config["hidden_size"]], "embedding shape")
    require(len(ids) <= config["vocab_size"], "embedding rows")
    for layer in range(config["num_hidden_layers"]):
        for mod in ("self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj",
                    "self_attn.o_proj", "mlp.gate_proj", "mlp.up_proj", "mlp.down_proj"):
            require(f"model.layers.{layer}.{mod}.weight" in weights, "missing matrix")
    return dict(snapshot=path.name, base=len(vocab), ids=len(ids), added=len(tok["added_tokens"]),
                sha256=hashes, embedding=emb, shards=sizes, tensors=len(weights),
                config={k: config[k] for k in ("num_hidden_layers", "num_attention_heads",
                                               "num_key_value_heads", "tie_word_embeddings",
                                               "eos_token_id", "bos_token_id")})


def main():
    results = {}
    for suffix in ("0.5B", "1.5B", "1.5B-Instruct", "3B"):
        folder = HUB / ("models--Qwen--Qwen2.5-" + suffix) / "snapshots"
        paths = sorted(folder.glob("*/tokenizer.json"))
        require(len(paths) == 1, "expected one cached snapshot for " + suffix)
        results[suffix] = snapshot(paths[0].parent)
    for file in ("tokenizer.json", "merges.txt", "vocab.json"):
        require(len({r["sha256"][file] for r in results.values()}) == 1, file)
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
