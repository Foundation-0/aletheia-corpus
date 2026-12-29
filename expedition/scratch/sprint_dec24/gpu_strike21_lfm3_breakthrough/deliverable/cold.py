import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from transformers import AutoConfig
from common import SOURCE, KEYS, RES, TMP, OLD, read, run, check, fingerprint
from runtime import load_packed
from score import hidden, score

WIN = TMP / "candidate.safetensors"


def packed(p):
    cfg = AutoConfig.from_pretrained(
        SOURCE, local_files_only=True, trust_remote_code=False
    )
    info = read(RES / "storage.json")
    if p == WIN and info["shared_table_replaced"]:
        from importlib.util import spec_from_file_location, module_from_spec

        loader = TMP / "loader.py"
        fingerprint(loader, info["loader_sha256"])
        spec = spec_from_file_location("shared_table", loader)
        module = module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        return module.load_packed(cfg, p).cuda()
    return load_packed(cfg, p).cuda()


def reload():
    fingerprint(WIN, read(RES / "storage.json")["winner_sha256"])
    fingerprint(OLD / "data.json", read(RES / "overlap.json")["data_sha256"])
    labels = read(OLD / "data.json")["eval"]
    arm = read(RES / "storage.json")["arm"]
    warm = read(RES / (arm + ".json"))
    m = packed(WIN)
    results = {}
    for k in KEYS:
        y = torch.tensor(labels[k])
        r = score(m.lm_head, hidden(m, y), None, y, k, reload=True, prefix=arm)
        check(
            r["max_abs_logit_diff"] == 0
            and all(r[f] == warm[k][f] for f in ("blocks", "sha256", "targets")),
            k,
        )
        print(k, r["max_abs_logit_diff"], len(r["blocks"]))
        results[k] = r
    return results


if __name__ == "__main__":
    from freeze import verify

    verify()
    stage = sys.argv[1]
    if stage == "reload":
        run(stage, reload)
    else:
        from decode import trial

        _, i, arm = stage.split("_")
        run(stage, lambda: trial(arm, int(i)))
