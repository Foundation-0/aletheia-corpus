"""Local-only packaging. Require the complete recalculated gates before creating the folder."""

from pathlib import Path
import sys, shutil

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *
from audit import audit

DEST = H / "hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv"


def fixtures(a):
    import torch

    data = read(TMP / "data.json")
    sample = {}
    for k, y in data["eval"].items():
        if k == "long":
            y = y[:1]
        ids = [[2] + s[:-1] for s in y]
        n = len(ids) * len(ids[0])
        slices = []
        with (TMP / (k + ".logits")).open("rb") as f:
            for i in range(n // 128):
                buf = bytearray(f.read(128 * 262144 * 2))
                check(
                    digest(buf) == a["arms"][a["winner"]][k]["logit_sha256_128"][i],
                    "raw logit buffer",
                )
                slices.append(
                    torch.frombuffer(buf, dtype=torch.bfloat16)
                    .reshape(128, -1)[:, :16]
                    .float()
                    .tolist()
                )
        sample[k] = dict(
            ids=ids,
            sha256=a["arms"][a["winner"]][k]["logit_sha256_128"][: n // 128],
            slice=slices,
        )
    return dict(model_sha256=a["model_sha256"], fixtures=sample)


def stage():
    a = audit()
    check(
        a == read(RES / "audit.json") and a["eligible_for_staging"],
        "failed preregistered gate",
    )
    check(not DEST.exists() and not DEST.is_symlink(), "stage occupied")
    check(sha(TMP / "winner" / FILE) == a["model_sha256"], "source")
    fixture = fixtures(a)
    DEST.mkdir()
    for name in (
        "LICENSE",
        "NOTICE",
        "NOTICE_UPSTREAM_LICENSE.txt",
        "tokenizer.json",
        "tokenizer_config.json",
        "chat_template.jinja",
        "config.json",
        "generation_config.json",
        "gemma4_lut4.py",
    ):
        shutil.copyfile(A / name, DEST / name)
    shutil.copyfile(TMP / "winner" / FILE, DEST / FILE)
    m = read(A / "quant_manifest.json")
    m.update(
        parent_sha256=m["model_sha256"],
        model_sha256=a["model_sha256"],
        calibration="Group scales and final RMSNorm, 16384 calibration targets including validation. Projection indices, signed codes, embeddings and runtime unchanged.",
    )
    save(DEST / "quant_manifest.json", m)
    save(DEST / "verification.json", fixture)
    shutil.copyfile(HERE / "model_card.md", DEST / "README.md")
    shutil.copyfile(HERE / "package_cpu.py", DEST / "test_cpu.py")
    shutil.copyfile(HERE / "package_gpu.py", DEST / "verify_gpu.py")
    save(
        DEST / "measurements.json",
        dict(
            model_sha256=a["model_sha256"],
            decode=a["speed"],
            scores={
                name: {
                    k: {
                        field: v
                        for field, v in row[k].items()
                        if field
                        in (
                            "targets",
                            "kl",
                            "ppl",
                            "top1_pct",
                            "wins",
                            "exact16",
                            "windows",
                        )
                    }
                    for k in ("wiki", "long", "math", "arc")
                }
                for name, row in [
                    ("original", a["arms"]["A"]),
                    ("calibrated", a["arms"][a["winner"]]),
                ]
            },
            trials=[read(p)["result"] for p in sorted(RES.glob("decode_*.json"))],
        ),
    )


if __name__ == "__main__":
    stage()
