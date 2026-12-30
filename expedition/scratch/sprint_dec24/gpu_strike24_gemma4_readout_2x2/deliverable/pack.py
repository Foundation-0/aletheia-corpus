"""Materialize the chosen checkpoint exclusively in external scratch."""

import sys, shutil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lock import *

OUT = TMP / "candidate"
SIDE = "centroids.f16"


def pack():
    check(not FREEZE.exists(),"sealed")
    sel = read(RES/"selection.json")
    tag = sel["BEST"]
    check_state(sel, tag)
    from engine import slots, torch, safe_open

    torch.set_num_threads(3)
    state = slots(tag)
    tables = {k: state.pop(k) for k in sorted(list(state)) if k.endswith(".lut")}
    inv = inventory()
    check(
        set(state) == {NORM} | {v["key"] for v in inv["projections"].values()},
        "active keys",
    )
    if tables:
        check(
            set(tables)
            == {
                k + ".lut"
                for k, v in inv["projections"].items()
                if v["codec"] == "LUT4"
            },
            "table keys",
        )
    kind = sel["primary"] if tag == "plus_R" else tag
    OUT.mkdir(exist_ok=True)
    if kind.startswith("LUT_global"):
        table = next(iter(tables.values()))
        check(all(torch.equal(v, table) for v in tables.values()), "global")
        state["lut4.levels"] = table
    if kind.startswith("LUT_per_proj"):
        raw = torch.stack(list(tables.values())).numpy().tobytes()
        check(len(raw) == 3040, "sidecar")
        (OUT / SIDE).write_bytes(raw)
    for name in ["config.json", "gemma4_lut4.py"]:
        shutil.copyfile(A / name, OUT / name)
    source = A / FILE
    check(sha(source) == manifest["model_sha256"], "source")
    dest = OUT / FILE
    subprocess.run(["cp", "--reflink=auto", source, dest], check=True)
    off, h = header(dest)
    with dest.open("r+b") as f:
        for k, v in state.items():
            start, end = h[k]["data_offsets"]
            raw = v.contiguous().view(torch.uint8).numpy().tobytes()
            check(v.isfinite().all() and len(raw) == end - start, "slot")
            f.seek(off + start)
            f.write(raw)
    frozen = 0
    with (
        safe_open(source, framework="pt") as before,
        safe_open(dest, framework="pt") as after,
    ):
        for key in before.keys():
            expected = state[key] if key in state else before.get_tensor(key)
            frozen += int(key not in state)
            actual = after.get_tensor(key)
            check(
                actual.dtype == expected.dtype
                and torch.equal(
                    actual.reshape(-1).view(torch.uint8),
                    expected.reshape(-1).view(torch.uint8),
                ),
                key,
            )
    with source.open("rb") as a, dest.open("rb") as b:
        check(a.read(off) == b.read(off), "raw header")
    check(dest.stat().st_size == 6476741268, "size")
    proof = dict(
        winner=tag,
        kind=kind,
        sha256=sha(dest),
        loader=sha(OUT / "gemma4_lut4.py"),
        frozen=frozen,
        header_identical=True,
        bytes=dest.stat().st_size,
        extra_flops=0,
        extra_bytes=(OUT / SIDE).stat().st_size if (OUT / SIDE).exists() else 0,
        sidecar_sha256=sha(OUT / SIDE) if (OUT / SIDE).exists() else None,
    )
    save(RES / "storage.json", proof)
    print(proof)


if __name__ == "__main__":
    pack()
