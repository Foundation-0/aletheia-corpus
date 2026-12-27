"""Fill only missing PTQ@128 predictions against existing FP32 receipts."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from evaluate import Model, ROOT, require, digest, execute, torch, evaluate, quantized, add_non_state
from replay import read


@torch.no_grad()
def supplement(monitor):
    r = read(source + ".eval.json")
    path = Path(dest) / (source + ".pt")
    require(path.resolve().parent.parent == Path("/tmp") and
            r["source"] == source and r["arm"] == "qwen4_hd" and
            digest(path.read_bytes()) == r["weights_sha256"], "supplement binding")
    model = Model(r["arm"], r["seed"])
    model.load_state_dict(torch.load(path, map_location="cpu", weights_only=True))
    model.cuda().eval()
    ptq = {}
    for mode, existing in r["ptq"].items():
        require("128" not in existing, "already scored")
        record, _ = evaluate(quantized(model, mode), r["seed"], lengths=(128,))
        add_non_state(record)
        ptq[mode] = record["128"]
        monitor.check()
    return dict(source=source, steps=r["steps"], weights_sha256=r["weights_sha256"], ptq=ptq)


if __name__ == "__main__":
    tag, source, dest = sys.argv[1:]
    require(tag == source + ".ptq128", "supplement tag")
    execute(tag, supplement)
