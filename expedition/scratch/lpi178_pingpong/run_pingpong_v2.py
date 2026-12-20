#!/usr/bin/env python3
"""Flexible Multi-Architecture Ping-Pong Orchestrator (v2).

Supports arbitrary sequential + parallel (blinded fork-join) stage DAGs defined in a JSON plan:
  - linear: A -> B -> A -> B
  - rapid_volley: short frontier volleys interleaved with fast cheap falsifiers (DeepSeek 1214 / Mistral Nano)
  - asymmetric_triangle: Scout (GLM 5.3 / HY4) -> Leap (Fable 5.2) -> Adversary (Astra 6.3) -> Prover (Mistral/Opus) -> Verifier (DeepSeek 1214)
  - fork_join: [Model A || Model B blinded] -> Synthesis -> Lean Prover -> Audit
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import time
from pathlib import Path

EXT_RUNNER = Path.home() / ".gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py"


def build_stage_prompt(
    stage: dict,
    spec_text: str,
    workdir: Path,
    stage_dir: Path,
    branch: str,
    prior_outputs: dict[str, tuple[str, Path]],
) -> str:
    sid = stage["id"]
    role = stage["role"]
    instructions = stage["instructions"]
    visible = stage.get("sees", [])
    out_file = workdir / f"STAGE_{sid}.md"

    prior_lines = []
    for dep in visible:
        if dep in prior_outputs:
            label, p = prior_outputs[dep]
            prior_lines.append(f"- Stage `{dep}` ({label}): `{p}`")
    prior_block = "\n".join(prior_lines) if prior_lines else "(Blinded first stage — read only the Problem Specification and referenced repo artifacts; do NOT read sibling blinded outputs.)"

    return f"""# Multi-Architecture Ping-Pong — Stage `{sid}` ({role})

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `{workdir}`
- Target PR staging repo (only final formalizer/stager writes/commits here): `{stage_dir}`
- Target branch: `{branch}`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `{out_file}`!

## Visible Prior Stage Outputs
{prior_block}

## Problem Specification
{spec_text}

## Stage `{sid}` Instructions ({role})
{instructions}

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
"""


def run_stage(
    stage: dict,
    spec_text: str,
    workdir: Path,
    stage_dir: Path,
    branch: str,
    prior_outputs: dict[str, tuple[str, Path]],
) -> dict:
    sid = stage["id"]
    cli = stage["cli"]
    model = stage["model"]
    thinking = stage.get("thinking", "")
    scope = stage.get("scope", "")
    timeout_s = int(stage.get("timeout", 1800))
    pool_wait = int(stage.get("pool_wait", 3600))
    read_only = bool(stage.get("read_only", False))

    prompt_path = workdir / f"PROMPT_{sid}.md"
    log_path = workdir / f"stage_{sid}.log"
    out_path = workdir / f"STAGE_{sid}.md"
    prompt_path.write_text(
        build_stage_prompt(stage, spec_text, workdir, stage_dir, branch, prior_outputs),
        encoding="utf-8",
    )

    cmd = [
        sys.executable,
        "-I",
        "-B",
        str(EXT_RUNNER),
        "--cli",
        cli,
        "--model",
        model,
        "--prompt",
        str(prompt_path),
        "--log",
        str(log_path),
        "--receipt",
        str(out_path),
        "--cwd",
        str(Path.home() / "Projects/expedition"),
        "--timeout",
        str(timeout_s),
        "--pool-wait",
        str(pool_wait),
    ]
    if thinking:
        cmd.extend(["--thinking", thinking])
    if scope:
        cmd.extend(["--scope", scope])
    if read_only:
        cmd.append("--read-only")

    t0 = time.monotonic()
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    (workdir / f"stage_{sid}.launcher.txt").write_text(
        f"rc={proc.returncode} elapsed={dt:.1f}s\n--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}\n",
        encoding="utf-8",
    )
    ready = out_path.exists() and out_path.stat().st_size >= 400
    if not out_path.exists():
        out_path.write_text(
            f"(Stage {sid} {cli}/{model} exited rc={proc.returncode} in {dt:.1f}s without writing {out_path.name}; inspect {log_path.name})\n",
            encoding="utf-8",
        )
    ok = proc.returncode in (0, 4) or (proc.returncode in (3, 124) and ready)
    return {
        "id": sid,
        "role": stage["role"],
        "cli": cli,
        "model": model,
        "rc": proc.returncode,
        "elapsed_s": round(dt, 1),
        "ready": ready,
        "ok": ok,
        "out": str(out_path),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--plan", required=True, help="Path to JSON architecture plan")
    ap.add_argument("--start-step", type=int, default=0, help="0-indexed wave step to resume from")
    args = ap.parse_args()

    plan = json.loads(Path(args.plan).read_text(encoding="utf-8"))
    arch = plan["architecture"]
    name = plan["name"]
    workdir = Path(plan["workdir"])
    workdir.mkdir(parents=True, exist_ok=True)
    (workdir / "work").mkdir(exist_ok=True)
    stage_dir = Path(plan["stage_dir"])
    stage_dir.parent.mkdir(parents=True, exist_ok=True)
    branch = plan["branch"]
    spec_text = Path(plan["spec"]).read_text(encoding="utf-8")

    status_path = workdir / "PINGPONG_STATUS.json"
    prior_outputs: dict[str, tuple[str, Path]] = {}
    history: list[dict] = []
    if args.start_step > 0 and status_path.exists():
        try:
            old = json.loads(status_path.read_text(encoding="utf-8"))
            history = list(old.get("history", []))
        except Exception:
            history = []

    steps = plan["steps"]
    for idx, step in enumerate(steps):
        stages = step if isinstance(step, list) else [step]
        if idx < args.start_step:
            for st in stages:
                prior_outputs[st["id"]] = (f"{st['cli']}/{st['model']} [{st['role']}]", workdir / f"STAGE_{st['id']}.md")
            continue

        if len(stages) == 1:
            results = [run_stage(stages[0], spec_text, workdir, stage_dir, branch, prior_outputs)]
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=len(stages)) as ex:
                futs = [
                    ex.submit(run_stage, st, spec_text, workdir, stage_dir, branch, dict(prior_outputs))
                    for st in stages
                ]
                results = [f.result() for f in futs]

        failed = False
        for st, res in zip(stages, results):
            prior_outputs[st["id"]] = (f"{st['cli']}/{st['model']} [{st['role']}]", Path(res["out"]))
            history.append(res)
            print(
                f"[{name}/{arch}] step={idx} stage={res['id']} ({res['cli']}/{res['model']}) "
                f"rc={res['rc']} elapsed={res['elapsed_s']}s ready={res['ready']} ok={res['ok']}",
                flush=True,
            )
            if not res["ok"]:
                failed = True

        status_path.write_text(
            json.dumps({"name": name, "architecture": arch, "history": history}, indent=2),
            encoding="utf-8",
        )
        if failed:
            print(f"[{name}/{arch}] Stopping after step {idx} failure", flush=True)
            return 1

    print(f"[{name}/{arch}] All {len(steps)} steps completed cleanly.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
