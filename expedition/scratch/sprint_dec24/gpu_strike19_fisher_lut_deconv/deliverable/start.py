import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from safetensors.torch import save_file

from common import (
    BASE,
    HERE,
    RES,
    TMP,
    calibration,
    controls,
    fingerprint,
    install,
    path,
    read,
    run,
    slots,
    store,
    student,
    teacher,
    val,
)
from preflight import SOURCE, sha


def start():
    pins = read(HERE / "pins.json")
    fingerprint(BASE, pins["base"])
    for name, k in controls.items():
        fingerprint(path(name), pins["controls"][k])
    for k in ["config.json", "model.safetensors", "tokenizer.json"]:
        fingerprint(SOURCE / k, read(RES / "preflight.json")["files"][k]["sha256"])
    y, x = calibration()
    t = teacher().cuda()
    h = t.model(x, use_cache=False).last_hidden_state
    save_file({"hidden": h.cpu()}, str(TMP / "cal_hidden.safetensors"))
    del t
    torch.cuda.empty_cache()
    m = student()
    a, s = slots("A"), slots("S1")
    curve = {}
    for g in (1.0, 0.8, 0.65):
        d = {
            k: (v.float() + g * (s[k].float() - v.float())).to(v.dtype)
            for k, v in a.items()
        }
        install(m, d)
        curve[g] = val(m, x, h, 56)
        print(g, curve[g])
    best = min(curve, key=curve.get)
    store(
        "S_damp",
        {
            k: (v.float() + best * (s[k].float() - v.float())).to(v.dtype)
            for k, v in a.items()
        },
    )
    install(m, s)
    return dict(
        curve=curve,
        gamma=best,
        S1_hyper=val(m, x, h, 48),
        pins=pins,
        hidden_sha256=sha(TMP / "cal_hidden.safetensors"),
    )


if __name__ == "__main__":
    run("start", start)
