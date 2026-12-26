#!/usr/bin/env python3
"""Live 4-round multi-model Ping-Pong orchestrator (LPI-178).

Alternates Model A (Rounds 1, 3) and Model B (Rounds 2, 4) over a shared
workspace and transcript, routing every external CLI turn through
ext_worker_run.py (preserving H4 enforcement and adaptive host admission).
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

EXT_RUNNER = Path.home() / ".gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py"


def build_round_prompt(
    round_num: int,
    role_label: str,
    partner_label: str,
    spec_text: str,
    workdir: Path,
    stage_dir: Path,
    branch: str,
    prev_rounds: list[tuple[int, str, Path]],
) -> str:
    transcript_refs = "\n".join(
        f"- Round {n} ({lbl}): `{p}`" for n, lbl, p in prev_rounds
    ) or "- (None yet — you are opening Round 1.)"
    out_md = workdir / f"ROUND{round_num}_{role_label}.md"

    if round_num == 1:
        instructions = f"""### Your Role: Round 1 (Model A — Initial Deep Attack & Bottleneck Isolation)
1. Read the problem specification carefully and inspect any relevant existing files in `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `Foundation-0/math0`.
2. Perform deep mathematical exploration (use Python exact `int`/`Fraction` experiments freely in `{workdir}/scratch_r1/` to test conjectures, locate exact formulas, and hunt counterexamples!).
3. Write a crisp, technically dense report to `{out_md}` containing:
   - Your sharpest target theorem / open-problem resolution strategy (exact formula / algebraic operator).
   - Full proof architecture broken into explicit lemmas.
   - **The exact sharpest bottleneck lemma(s) or potential gap(s)** you want your Round-2 partner ({partner_label}) to attack, stress-test, or unlock with an orthogonal perspective.
   - Any working prototype Lean 4.36.0 skeleton or exact Python evidence saved in `{workdir}/work/`.
4. Do NOT commit or push yet — focus on maximum mathematical depth and giving your partner concrete, falsifiable claims to push back on."""
    elif round_num == 2:
        instructions = f"""### Your Role: Round 2 (Model B — Adversarial Attack, Gap-Hunting & Orthogonal Unlock)
1. Read your partner's Round 1 output (`{prev_rounds[-1][2]}`) and any code/scripts in `{workdir}/work/`.
2. **Do NOT rubber-stamp Round 1!** Ruthlessly attack every step:
   - Test edge cases / boundary parameters with independent exact-`int`/`Fraction` Python scripts (`0` floats, `0` bare `assert`).
   - Identify any hidden assumption, missing case, weak bound, or false bedrock (apply SOP-27 recursive "Why?" peeling!).
   - Propose **an orthogonal operator, sharper closed form, or structural breakthrough** that either rescues a broken step, closes the bottleneck lemma, or upgrades the theorem into a strictly stronger exact iff / universal classification!
3. Write your full Round 2 response to `{out_md}` (and save any new counterexamples, witnesses, or Lean proof lemmas in `{workdir}/work/`) so your partner ({partner_label}) can synthesize and close everything in Round 3."""
    elif round_num == 3:
        instructions = f"""### Your Role: Round 3 (Model A — Synthesis, Complete Lean 4.36.0 Proof & Exact Python Verification)
1. Read ALL prior rounds ({transcript_refs}) and `{workdir}/work/`.
2. Explicitly credit which gaps or unlocks from Round 2 ({partner_label}) reshaped the proof, resolve every remaining obstruction, and **complete the full formalization**:
   - Write the complete Lean 4.36.0 proof (`-DwarningAsError=true`, `Init` only unless Mathlib/`abc-lean` is explicitly required by a verbatim Formal Conjectures statement; zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`).
   - Run `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`) and run BOTH `$HOME/.local/bin/leanchecker -v` and (for Pure-`Init` / fast modules) `$HOME/.local/bin/leanchecker --fresh` (exit 0).
   - Write the exact-arithmetic Python verifier (`int`/`Fraction` only, 0 `float`, 0 AST `Assert`, positive + negative boundary controls) and verify 3× byte-identical stdout under `-I -B`, `-I -O -B`, and `-I -B -W error`.
3. Stage the clean PR commit ON DISK at `{stage_dir}` on branch `{branch}` (`git clone --depth 1 https://github.com/Foundation-0/math0.git "{stage_dir}"`, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, clean British-English prose, zero personal paths, zero internal IDs, zero model/CLI/vendor names, zero `.olean`/`__pycache__`, **DO NOT push or open a PR**).
4. Write `{workdir}/PR_BODY.md`, `{workdir}/HEADLINER_ENTRY.json`, and your Round 3 report to `{out_md}`."""
    else:
        instructions = f"""### Your Role: Round 4 (Model B — Independent Final Audit, Polish, Verification & Combo Scorecard)
1. Read ALL prior rounds ({transcript_refs}) and inspect the staged PR at `{stage_dir}` (`branch {branch}`) and `{workdir}/PR_BODY.md`.
2. Independently re-verify EVERY SINGLE claim from scratch:
   - Re-compile the Lean 4.36.0 files with `-DwarningAsError=true` into a temp dir outside git (zero `.olean` inside `{stage_dir}`!).
   - Re-run `#print axioms` and `leanchecker -v` (and `--fresh` where feasible) — fix any gap, missed edge case, or prose/hygiene leak cleanly and amend/commit in `{stage_dir}` (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, **DO NOT push or open a PR!**).
   - Re-run the Python verifier in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical SHA-256 + 0 floats + 0 bare `assert`.
   - Scan `{stage_dir}` (new study dir) and `{workdir}/PR_BODY.md` for zero leaks (`[REDACTED_SECRET:unix_home_path]`, internal IDs, model/CLI/vendor names, `Co-Authored-By`).
3. Write:
   - `{out_md}` (final verification audit report),
   - `{workdir}/SUMMARY.md` (`<=25` lines: exact theorem(s) proved, suggested PR title, Lean theorem count, `leanchecker` receipt, SHA-256 hashes, commit SHA, branch name, and what the Ping-Pong combo uniquely unlocked!),
   - `{workdir}/COMBO_SCORECARD.json` with keys: `combo`, `problem`, `status` (`PASS`/`PARTIAL`/`OBSTRUCTED`), `rounds_completed`, `branch`, `commit_sha`, `lean_theorems`, `axioms_clean`, `python_r4_clean`, `key_pingpong_unlocks` (list of concrete catches/unlocks across rounds).
"""

    return f"""You are participating in a live 4-round multi-model mathematical Ping-Pong collaboration on `Foundation-0/math0`.

{spec_text}

### Shared Ping-Pong State
- Shared working directory: `{workdir}`
- Prior round logs:
{transcript_refs}
- Target on-disk PR staging directory (NEVER `/tmp`): `{stage_dir}`
- Target git branch: `{branch}`
- Write your round output file to: `{out_md}`

{instructions}
"""


def run_one_round(
    cli: str,
    model: str,
    thinking: str,
    scope: str,
    prompt_path: Path,
    log_path: Path,
    receipt_path: Path,
    timeout_s: int,
) -> tuple[int, float]:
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
        str(receipt_path),
        "--cwd",
        str(Path.home() / "Projects/expedition"),
        "--timeout",
        str(timeout_s),
        "--pool-wait",
        "3600",
    ]
    if thinking:
        cmd.extend(["--thinking", thinking])
    if scope:
        cmd.extend(["--scope", scope])
    t0 = time.monotonic()
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    (log_path.parent / f"{log_path.stem}.launcher.txt").write_text(
        f"rc={proc.returncode} elapsed={dt:.1f}s\n--- stdout ---\n{proc.stdout}\n--- stderr ---\n{proc.stderr}\n",
        encoding="utf-8",
    )
    return proc.returncode, dt


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--combo", required=True)
    ap.add_argument("--spec", required=True)
    ap.add_argument("--workdir", required=True)
    ap.add_argument("--stage-dir", required=True)
    ap.add_argument("--branch", required=True)
    ap.add_argument("--cli-a", required=True)
    ap.add_argument("--model-a", required=True)
    ap.add_argument("--thinking-a", default="high")
    ap.add_argument("--scope-a", default="pure-lean")
    ap.add_argument("--cli-b", required=True)
    ap.add_argument("--model-b", required=True)
    ap.add_argument("--thinking-b", default="high")
    ap.add_argument("--scope-b", default="pure-lean")
    ap.add_argument("--round-timeout", type=int, default=1800)
    ap.add_argument("--start-round", type=int, default=1)
    args = ap.parse_args()

    workdir = Path(args.workdir)
    workdir.mkdir(parents=True, exist_ok=True)
    (workdir / "work").mkdir(exist_ok=True)
    stage_dir = Path(args.stage_dir)
    stage_dir.parent.mkdir(parents=True, exist_ok=True)
    spec_text = Path(args.spec).read_text(encoding="utf-8")

    rounds_cfg = [
        (1, "A", "B", args.cli_a, args.model_a, args.thinking_a, args.scope_a),
        (2, "B", "A", args.cli_b, args.model_b, args.thinking_b, args.scope_b),
        (3, "A", "B", args.cli_a, args.model_a, args.thinking_a, args.scope_a),
        (4, "B", "A", args.cli_b, args.model_b, args.thinking_b, args.scope_b),
    ]
    prev_rounds: list[tuple[int, str, Path]] = []
    history = []
    status_path = workdir / "PINGPONG_STATUS.json"
    if args.start_round > 1 and status_path.exists():
        try:
            old = json.loads(status_path.read_text(encoding="utf-8"))
            history = [h for h in old.get("history", []) if int(h.get("round", 0)) < args.start_round]
        except Exception:
            history = []

    for rnum, rlbl, plbl, cli, model, thinking, scope in rounds_cfg:
        receipt_path = workdir / f"ROUND{rnum}_{rlbl}.md"
        if rnum < args.start_round:
            prev_rounds.append((rnum, f"{cli}/{model}", receipt_path))
            continue
        prompt_text = build_round_prompt(
            rnum, rlbl, plbl, spec_text, workdir, stage_dir, args.branch, prev_rounds
        )
        prompt_path = workdir / f"PROMPT_R{rnum}_{rlbl}.md"
        log_path = workdir / f"round{rnum}_{rlbl}.log"
        prompt_path.write_text(prompt_text, encoding="utf-8")
        rc, dt = run_one_round(
            cli, model, thinking, scope, prompt_path, log_path, receipt_path, args.round_timeout
        )
        # Note: ext_worker_run returns rc=4 if receipt file is missing even when CLI rc=0; check log if needed
        receipt_ready = receipt_path.exists() and receipt_path.stat().st_size >= 500
        if not receipt_path.exists():
            receipt_path.write_text(
                f"(Round {rnum} {cli}/{model} exited rc={rc} in {dt:.1f}s without writing {receipt_path.name}; inspect {log_path.name})\n",
                encoding="utf-8",
            )
        prev_rounds.append((rnum, f"{cli}/{model}", receipt_path))
        history.append(
            {"round": rnum, "cli": cli, "model": model, "rc": rc, "elapsed_s": round(dt, 1), "out": str(receipt_path)}
        )
        status_path.write_text(
            json.dumps({"combo": args.combo, "history": history}, indent=2), encoding="utf-8"
        )
        print(f"[{args.combo}] Round {rnum} ({cli}/{model}) rc={rc} elapsed={dt:.1f}s ready={receipt_ready}", flush=True)
        if rc not in (0, 4) and not (rc in (3, 124) and receipt_ready):
            print(f"[{args.combo}] Stopping early after Round {rnum} rc={rc}", flush=True)
            return rc

    print(f"[{args.combo}] All 4 Ping-Pong rounds completed cleanly.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
