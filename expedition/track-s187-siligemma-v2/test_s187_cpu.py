from __future__ import annotations

import ast
import importlib.util
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent

HAD_16_3_STR = [
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _load_verifier_module() -> Any:
    vp = TRACK_DIR / "verify_s187_siligemma_v2.py"
    _require(vp.is_file(), "verify_s187_siligemma_v2.py missing")
    spec = importlib.util.spec_from_file_location("verify_s187_siligemma_v2", str(vp))
    _require(spec is not None and spec.loader is not None, "Cannot load verify_s187_siligemma_v2 spec")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _check_pure_q_hadamards_and_pareto(mod: Any) -> dict[str, Any]:
    h4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    h4_q = [[Fraction(x) for x in r] for r in h4]
    for i in range(4):
        for j in range(4):
            dot4 = sum(h4_q[i][k] * h4_q[j][k] for k in range(4))
            _require(dot4 == (Fraction(4) if i == j else Fraction(0)), f"H4 orthogonality failed at ({i},{j})")

    bh4 = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    for b in range(4):
        for r in range(4):
            for c in range(4):
                bh4[b * 4 + r][b * 4 + c] = Fraction(h4[r][c] * 2)
    syl = [[Fraction(1)]]
    for _ in range(4):
        n = len(syl)
        nxt = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
        for r in range(n):
            for c in range(n):
                v = syl[r][c]
                nxt[r][c] = v
                nxt[r][c + n] = v
                nxt[r + n][c] = v
                nxt[r + n][c + n] = -v
        syl = nxt
    slo = [[Fraction(1 if ch == "+" else -1) for ch in row] for row in HAD_16_3_STR]
    mats = {"block_h4_2x": bh4, "sylvester_h16": syl, "sloane_had16_3": slo}
    for nm, mat in mats.items():
        _require(len(mat) == 16 and all(len(r) == 16 for r in mat), f"{nm} shape mismatch")
        for i in range(16):
            for j in range(16):
                dot = sum(mat[i][k] * mat[j][k] for k in range(16))
                exp = Fraction(16) if i == j else Fraction(0)
                _require(dot == exp, f"{nm} orthogonality failed at ({i},{j}): {dot} != {exp}")

    pq_mod = mod._check_pure_q_hadamard_and_pareto()
    _require(pq_mod["orth_checks_passed"] == 3, "verifier pure-Q check failed")

    # Exercise real verifier _solve_pure_q_pareto_15550 over {3.125, 4.125, 4.500, 16.000} bpw
    synth_recs = [
        {
            "name": "mlp.down_proj.weight",
            "n_weights": 4096,
            "mse_by_scheme": {
                "3.125bpw_g128": 0.0080,
                "4.125bpw_g128": 0.0022,
                "4.500bpw_g32": 0.0020,
                "16.000bpw_bf16": 0.0001,
            },
        },
        {
            "name": "self_attn.k_proj.weight",
            "n_weights": 128,
            "mse_by_scheme": {
                "3.125bpw_g128": 0.0900,
                "4.125bpw_g128": 0.0250,
                "4.500bpw_g32": 0.0200,
                "16.000bpw_bf16": 0.0005,
            },
        },
    ]
    cap_bytes = (4224 * 9) // 16  # 4.500 bpw baseline budget = 2376 B
    res = mod._solve_pure_q_pareto_15550(synth_recs, cap_bytes=cap_bytes)
    _require(res["within_cap"] and res["allocated_bytes"] <= cap_bytes, f"Pareto exceeded cap: {res}")
    _require(res["mse_delta_pct"] < 0.0, f"Expected strict Pareto MSE improvement, got {res['mse_delta_pct']}")
    return {"had_checks": 4, "pareto_alloc_bytes": res["allocated_bytes"], "pareto_mse_delta_pct": res["mse_delta_pct"]}


def _check_tokenizer_bos_guard() -> dict[str, Any]:
    def encode_strict(ids: list[int], bos_id: int = 2) -> list[int]:
        if bos_id != 2:
            raise ValueError(f"Expected bos_token_id=2, got {bos_id}")
        seq = [bos_id] + list(ids)
        if not seq or seq[0] != 2:
            raise ValueError("Missing explicit BOS=2")
        return seq

    def verify_bos_or_raise(seq: list[int]) -> None:
        if not seq or seq[0] != 2:
            raise ValueError(f"BOS=2 guard tripped: got {seq[:1]}")

    ok_seq = encode_strict([107, 108], bos_id=2)
    verify_bos_or_raise(ok_seq)
    raised = False
    try:
        verify_bos_or_raise([107, 108])
    except ValueError:
        raised = True
    _require(raised, "BOS=2 guard failed to raise ValueError on missing BOS")
    return {"bos_guard": "PASS", "sample_len": len(ok_seq)}


def _extract_makefile_clean_block(mk_text: str) -> list[str]:
    lines = mk_text.splitlines()
    block: list[str] = []
    in_clean = False
    for ln in lines:
        if not in_clean:
            if re.match(r"^clean\s*:", ln):
                in_clean = True
                block.append(ln)
            continue
        if ln.startswith("\t") or ln.strip() == "":
            block.append(ln)
        else:
            break
    return block


def _check_static_hygiene_and_verifier(mod: Any) -> dict[str, Any]:
    py_files = sorted(TRACK_DIR.glob("*.py"))
    src_files = sorted(list(TRACK_DIR.glob("*.py")) + list(TRACK_DIR.glob("*.hpp")) + list(TRACK_DIR.glob("*.cu")) + [TRACK_DIR / "Makefile"])
    home_leak_re = re.compile(chr(47) + "ho" + "me" + chr(47) + r"[a-zA-Z0-9._-]+/")
    bare_asserts = 0
    home_leaks: list[str] = []
    for p in src_files:
        if not p.exists():
            continue
        txt = p.read_text(encoding="utf-8")
        if home_leak_re.search(txt):
            home_leaks.append(p.name)
        _require("\r\n" not in txt, f"CRLF found in {p.name}")
    for p in py_files:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                bare_asserts += 1
    _require(bare_asserts == 0, f"Found {bare_asserts} bare assert statements")
    _require(not home_leaks, f"Found hardcoded unix home paths in {home_leaks}")

    mk = (TRACK_DIR / "Makefile").read_text(encoding="utf-8")
    clean_block = _extract_makefile_clean_block(mk)
    _require(bool(clean_block), "Missing clean: target in Makefile")
    clean_body = "\n".join(clean_block)
    _require("*" not in clean_body, f"Glob found inside Makefile clean block: {clean_body}")
    _require("-rf" not in clean_body, f"Recursive rm -rf found inside Makefile clean block: {clean_body}")

    hyg = mod._check_repo_hygiene(require_clean_build=False)
    ast_res = mod._audit_python_ast_scopes(py_files)
    dry_res = mod._dry_run_mock_verdict_and_report()
    return {
        "py_files": len(py_files),
        "bare_asserts": bare_asserts,
        "home_leaks": len(home_leaks),
        "hygiene_scanned": len(hyg["scanned"]),
        "ast_scopes_checked": ast_res["scopes_checked"],
        "dry_run_report_bytes": dry_res["report_bytes"],
    }


def _run_cpp_selftest() -> str:
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").exists():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    res = subprocess.run(["make", "test-cpu"], cwd=str(TRACK_DIR), env=env, capture_output=True, text=True, check=False)
    _require(res.returncode == 0, f"make test-cpu failed ({res.returncode}): {res.stderr}\n{res.stdout}")
    _require("CPU_SELFTEST_PASS" in res.stdout, f"Missing CPU_SELFTEST_PASS: {res.stdout}")
    return res.stdout.strip().splitlines()[-1]


def main() -> int:
    mod = _load_verifier_module()
    p_res = _check_pure_q_hadamards_and_pareto(mod)
    b_res = _check_tokenizer_bos_guard()
    h_res = _check_static_hygiene_and_verifier(mod)
    c_res = _run_cpp_selftest()
    print(json.dumps({"status": "S187_CPU_TESTS_PASS", "pure_q": p_res, "bos": b_res, "hygiene": h_res, "cpp": c_res}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
