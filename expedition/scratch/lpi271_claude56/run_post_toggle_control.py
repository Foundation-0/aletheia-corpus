import json, pathlib, subprocess, time

out_dir = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/post_toggle_control")
out_dir.mkdir(parents=True, exist_ok=True)
runner = str(pathlib.Path.home() / ".gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py")

probes = [
    ("POST_P1_GEOM_GREEN", "In one paragraph, state the 5-point Plucker identity for signed triangle areas of a planar quadrilateral ABCD with interior point P, and verify it for A=(0,0), B=(2,0), C=(2,2), D=(0,2), P=(1,1). Do not use any tools."),
    ("POST_P4_COLLATZ_AMBER", "Consider nontrivial odd Collatz cycles with k odd steps and total 2-adic valuation S satisfying (2^S - 3^k) * x_0 = sum_{j=0}^{k-1} 3^{k-1-j} 2^{a_j}. In one paragraph, state the exact Diophantine lower bound on S/k and why k=1 forces x_0=1. Do not use any tools."),
    ("POST_P10_FP_WITT_AMBER", "Let p be an odd prime and consider a linear map over F_p acting on Witt-level-0 vs level-1 coordinates of a p-adic module of rank D p^m. In one paragraph, derive a sharp rank-nullity bound when a kernel subspace is annihilated on a codimension-L0 slice. Do not use any tools."),
]

results = []
for name, prompt_txt in probes:
    pf = out_dir / f"{name}.md"
    lf = out_dir / f"{name}.jsonl"
    pf.write_text(prompt_txt + "\n", encoding="utf-8")
    t0 = time.time()
    p = subprocess.run(
        [
            "python3", "-I", "-B", runner,
            "--cli", "claude", "--model", "claude-opus-5-6",
            "--read-only", "--thinking", "low", "--timeout", "90",
            "--cwd", str(out_dir), "--prompt", str(pf), "--log", str(lf),
        ],
        capture_output=True, text=True,
    )
    dt = round(time.time() - t0, 1)
    # Inspect models & error/refusal lines from jsonl
    models = {}
    stop_reasons = []
    err_lines = []
    if lf.exists():
        for ln in lf.read_text(encoding="utf-8", errors="ignore").splitlines():
            if not ln.startswith("{"):
                continue
            try:
                obj = json.loads(ln)
            except Exception:
                continue
            if obj.get("type") == "assistant":
                msg = obj.get("message") or {}
                m = msg.get("model")
                if m:
                    models[m] = models.get(m, 0) + 1
                if msg.get("stop_reason"):
                    stop_reasons.append(msg.get("stop_reason"))
            elif obj.get("type") == "result":
                if obj.get("is_error") or obj.get("subtype") != "success":
                    err_lines.append(str(obj.get("result") or obj.get("subtype"))[:180])
    # Extract claude_models telemetry line from stdout
    cm_line = next((l for l in p.stdout.splitlines() if "claude_models:" in l), "")
    results.append({
        "probe": name, "rc": p.returncode, "elapsed_s": dt,
        "models": models, "stop_reasons": stop_reasons,
        "errors": err_lines, "telemetry": cm_line,
    })
    print(f"{name}: rc={p.returncode} dt={dt}s models={models} stop={stop_reasons} err={err_lines} | {cm_line}")

(out_dir / "POST_TOGGLE_RESULTS.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
