"""Independent CPU audit. The release mode additionally requires R4 and the complete manifest."""

import sys, os, ast

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit70 import *


def verify_core():
    for p in ROOT.glob("*.py"):
        need(
            not any(
                isinstance(n, ast.Assert) for n in ast.walk(ast.parse(p.read_text()))
            ),
            "bare assert " + p.name,
        )
    tear = load(ROOT / "GPU_TEARDOWN.json")
    audit_lock(tear)
    outputs = restore("OUTPUTS.json.gz")
    rows = csvrows("QUERIES.csv")
    scale = csvrows("SCALING_512K.csv")
    live = load(ROOT / "LIVE.json")
    timings = check_grid(outputs, rows, live)
    check_tables(rows)
    hw = csvrows("HARDWARE.csv")
    check_hardware(
        restore("NVML.json.gz"), timings, hw, load(ROOT / "BOARD_TOTAL.json")
    )
    check_scaling(rows, scale, hw, live)
    verdict = load(ROOT / "STAGE1_VERDICT.json")
    check_verdict(verdict, rows, scale, tear)
    return (
        f"PASS {len(outputs)} streams {len(rows)} arm rows {len(timings)} metered intervals {verdict['decision']} "
        + pin(verdict)
    )


def release_files():
    return sorted(
        p.name
        for p in ROOT.iterdir()
        if p.is_file() and p.name not in ["SHA256SUMS.txt", "astra70_prov_graph.log"]
    )


def check_mutations(m):
    same(m["survivors"], [], "survivors")
    same(m["killed"], m["attempted"], "killed")
    same(len(m["results"]), m["attempted"], "count")
    need(
        m["killed"] >= 120 and len({q["id"] for q in m["results"]}) == m["killed"],
        "mutation population",
    )
    need(
        all(q["changed"] and q["reason"] and q["killed"] and q["before"] != q["after"] for q in m["results"]),
        "nonvacuous mutations",
    )
    same(m["registered"], DESIGN, "mutation seal")


MODES = ["-I -B", "-I -O -B", "-I -B -W error"]


def check_parity(parity, expected):
    same(len(parity), 6, "parity runs")
    for file in ["mutate_astra70.py", "verify_astra70.py"]:
        group = [r for r in parity if r["file"] == file]
        same([r["mode"] for r in group], MODES, "parity modes")
        need(all(r["exit"] == r["stderr_bytes"] == 0 for r in group), "R4 exits")
        same(
            {r["stdout_sha256"] for r in group},
            {hashlib.sha256((expected[file] + "\n").encode()).hexdigest()},
            "R4 outputs",
        )


def verify_release(line):
    m = load(ROOT / "MUTATIONS.json")
    check_mutations(m)
    check_parity(
        load(ROOT / "R4_PARITY.json"),
        {
            "verify_astra70.py": line,
            "mutate_astra70.py": f"PASS {m['killed']}/{m['attempted']} " + pin(m),
        },
    )
    draft = (ROOT / "KERNELS_103_INVERSION_DRAFT.md").read_text()
    need(
        not re.search(
            r"ASTRA|/home/|/mnt/|[–—]|OOD-58|DOC-FRAME|\bT[123]\b|\bP[12]\b",
            draft,
            re.I,
        ),
        "draft hygiene",
    )
    need(
        (ROOT / "ASTRA70_PROV_GRAPH_LAZY_ADJUDICATION_REPORT.md").stat().st_size > 2000,
        "report missing",
    )
    manifest = (ROOT / "SHA256SUMS.txt").read_text()
    same(
        manifest,
        "".join(sha(ROOT / name) + "  " + name + "\n" for name in release_files()),
        "SHA256SUMS",
    )
    need(not any(p.is_symlink() for p in ROOT.iterdir()), "release symlink")


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--core"]), "arguments")
    result = verify_core()
    if len(sys.argv) == 1:
        verify_release(result)
    print(result)
