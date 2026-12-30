"""Portable release boundaries and deterministic receipt checks."""

import sys, os
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0, str(Path.cwd()))
from checks55 import *

FLAGS = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
SCRIPTS = ["verify_study55.py", "mutate_study55.py"]
ENV = dict(CUDA_VISIBLE_DEVICES="", LC_ALL="C", PYTHONDONTWRITEBYTECODE="1", WEIGHTS="0")
REPORT = "ASTRA55_GPU_REPORT.md"


def check_environment():
    check(sys.flags.isolated and sys.dont_write_bytecode, "use -I -B")
    check(not {"torch", "numpy", "scipy"}.intersection(sys.modules), "stdlib only")
    for f in Path(".").glob("*.py"):
        tree = ast.parse(f.read_bytes())
        check(all(not isinstance(n, ast.Assert) for n in ast.walk(tree)), "bare assertion")


def exposed():
    return sorted(
        str(p)
        for p in Path(".").rglob("*")
        if p.is_file()
        and not set(p.parts) & {".cache", "__pycache__", "build", ".git", ".ruff_cache"}
        and p.suffix != ".log"
        and not p.name.startswith("BRIEF_")
        and str(p) != "SHA256SUMS"
    )


def make_sums():
    return "".join(digest(f) + "  " + f + "\n" for f in exposed())


def seal_release():
    Path("SHA256SUMS").write_text(make_sums())


def validate_release():
    check(
        not any(
            p.name == "__pycache__" or p.suffix == ".pyc"
            for p in Path(".").rglob("*")
            if ".git" not in p.parts
        ),
        "bytecode in release",
    )
    check(Path("SHA256SUMS").read_text() == make_sums(), "manifest coverage or SHA256")
    for f in exposed():
        p = Path(f)
        check(not p.is_symlink() and p.suffix not in (".so", ".pyc", ".o", ".a"), "portable artifact " + f)
        data = p.read_bytes()
        if f.endswith(".gz"):
            data = gzip.decompress(data)
        check(b"/" + b"home/" not in data and b"../" + b"astra" not in data, "nonportable path " + f)
    cleaned()


def check_r4(d):
    check(d["environment"] == ENV and sorted(d["scripts"]) == sorted(SCRIPTS), "R4 environment")
    for f in SCRIPTS:
        runs = d["scripts"][f]
        check([r["flags"] for r in runs] == FLAGS and len({r["stdout"] for r in runs}) == 1, "R4 parity")
        for r in runs:
            check(
                r["exit"] == 0
                and r["stderr_bytes"] == 0
                and r["stdout"]
                and r["stdout_sha256"] == sha(r["stdout"].encode()),
                "R4 capture",
            )
    return 3


def verify_mutations(m):
    check(
        m["survivors"] == m["crashes"] == []
        and m["count"] == len(m["killed"]) == len(set(m["killed"])) == sum(m["counts"].values()) >= 1000,
        "mutation counts",
    )
    check(dict(Counter(z.split("/")[0] for z in m["killed"])) == m["counts"], "mutation classes")
    check(
        set(m["counts"]) == set("leakage seal calibration frozen ledger telemetry table routing".split()),
        "mutation coverage",
    )
    return m["count"]


def summary(gates, part):
    rows = [r for r in gates if r["bank"] == BANK[part]]
    return {
        k: "PASS" if all(r["result"] == "PASS" for r in rows if r["gate"] == k) else "FAIL"
        for k in dict.fromkeys(r["gate"] for r in rows)
    }


FINAL_FILES = {"R4_PARITY.json", "STANDALONE.json", "GATE_CRITERIA.csv", "GATES.csv", REPORT}


def clone_commands():
    return [["sha256sum", "-c", "SHA256SUMS"]] + [
        ["python3", *flags, name] for name in SCRIPTS for flags in FLAGS
    ]


def read_receipt():
    d = obj("STANDALONE.json")
    check(d["removed"] is d["isolated_home"] is d["read_only"] is True, "clone isolation")
    check(d["commands"] == [" ".join(c) for c in clone_commands()], "clone commands")
    check(d["exit"] == [0] * 7 and d["stderr_bytes"] == [0] * 7, "clone status")
    check(d["verified_files"] == len(set(exposed()) - FINAL_FILES), "pre-receipt file count")
    r4 = obj("R4_PARITY.json")
    check(
        d["stdout_sha256"] == [r["stdout_sha256"] for f in SCRIPTS for r in r4["scripts"][f]], "clone output"
    )
    return d


def local_check():
    rows = cpu_model_check()
    check(
        tokenizer_subset() == json.loads(gzip.decompress(Path("inputs/bpe.gz").read_bytes())),
        "BPE provenance",
    )
    return dict(
        models=rows,
        tokenizer_subset=digest("inputs/bpe.gz"),
        files_verified=6,
        argv=["--check-local-weights"],
    )


def check_local_receipt(d):
    info = obj("MODELS.json")["models"]
    check(
        d
        == dict(
            models=[
                dict(
                    model=m,
                    parameters=1543714304,
                    sha256=info[m]["fingerprint"],
                    snapshot=info[m]["revision"],
                )
                for m in MODELS
            ],
            tokenizer_subset=digest("inputs/bpe.gz"),
            files_verified=6,
            argv=["--check-local-weights"],
        ),
        "local audit receipt",
    )


COMPRESSED = {"PREDICTIONS", "E2E_OUTPUTS", "MARGINS"}


def table_file(name):
    return Path(name + (".csv.gz" if name in COMPRESSED else ".csv"))


def save_table(name, rows):
    raw = csv_bytes(rows)
    table_file(name).write_bytes(gzip.compress(raw, mtime=0) if name in COMPRESSED else raw)


def check_tables(tables):
    for name, rows in tables.items():
        data = table_file(name).read_bytes()
        verify_table(name, gzip.decompress(data) if name in COMPRESSED else data, rows)
    check({p for p in Path(".").glob("*.csv*")} == {table_file(name) for name in tables}, "table coverage")
