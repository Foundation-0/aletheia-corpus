#!/usr/bin/env python3
import base64
import json
import subprocess
from pathlib import Path

RAW = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b/raw")


def gh_api(ep):
    p = subprocess.run(["gh", "api", ep], capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr.strip(), "ep": ep}
    try:
        return json.loads(p.stdout)
    except Exception:
        return {"raw": p.stdout[:2000], "ep": ep}


def gh_file(repo, path, ref="HEAD"):
    res = gh_api(f"repos/{repo}/contents/{path}?ref={ref}")
    if isinstance(res, dict) and "content" in res:
        return base64.b64decode(res["content"]).decode("utf-8", errors="replace")
    return json.dumps(res)


def run_hf(args):
    p = subprocess.run(["hf"] + args, capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr.strip(), "args": args}
    try:
        return json.loads(p.stdout)
    except Exception:
        return p.stdout


def main():
    out = {}
    out["hf_aspect_ratio_scaling"] = {
        "models": run_hf(["models", "ls", "--author", "aspect-ratio-scaling", "--limit", "50", "--format", "json"]),
        "datasets": run_hf(["datasets", "ls", "--author", "aspect-ratio-scaling", "--limit", "50", "--format", "json"]),
    }
    out["hf_extra_authors"] = {
        "Superone77_models": run_hf(["models", "ls", "--author", "Superone77", "--limit", "30", "--format", "json"]),
        "Conzel_models": run_hf(["models", "ls", "--author", "Conzel", "--limit", "30", "--format", "json"]),
        "RecursiveSI_models": run_hf(["models", "ls", "--author", "RecursiveSI", "--limit", "20", "--format", "json"]),
        "lianghui_search": run_hf(["models", "ls", "--search", "MoDA", "--limit", "15", "--format", "json"]),
        "hustvl_spaces": run_hf(["spaces", "ls", "--author", "hustvl", "--limit", "30", "--format", "json"]),
        "wchai_spaces": run_hf(["spaces", "ls", "--author", "wchai", "--limit", "20", "--format", "json"]),
    }
    # DepthBench branches on actual owner repo
    db_cmps = {}
    for br in ["yangyi_mhc_init_gap8_pr", "yangyi_moda_cleanup_pr_v2", "keel-david-new", "experiments-attnres-david", "rwkv", "yangyi_hc_mhc_cleanup_pr", "yangyi_residual_environment_pr"]:
        c = gh_api(f"repos/keyu-wang-2002/DepthBench/compare/main...{br}")
        if isinstance(c, dict) and "commits" in c:
            db_cmps[br] = {
                "ahead_by": c.get("ahead_by"),
                "behind_by": c.get("behind_by"),
                "commits": [x["commit"]["message"].splitlines()[0] for x in c.get("commits", [])[-8:]],
                "files": [f["filename"] for f in c.get("files", [])[:25]],
            }
        else:
            db_cmps[br] = c
    out["keyu_depthbench_branches"] = db_cmps

    # fp4llmt bench/bench.py on custom_fp4
    out["fp4llmt_custom_fp4_bench"] = gh_file("Shiweiliuiiiiiii/fp4llmt", "bench/bench.py", ref="custom_fp4")
    # loom dual_axis_carry.py and attn_res.py
    out["loom_dual_axis_carry_py"] = gh_file("pixeli99/loom", "models/dual_axis_carry.py")
    out["loom_attn_res_py"] = gh_file("pixeli99/loom", "models/attn_res.py")
    # FlashLoop tree full python files
    fl_tree = gh_api("repos/Superone77/FlashLoop/git/trees/HEAD?recursive=1")
    out["flashloop_py_files"] = [x["path"] for x in fl_tree.get("tree", []) if x["path"].endswith((".py", ".cu", ".triton"))]
    # labs-molt tree full
    lm_tree = gh_api("repos/wenhaochai/labs-molt/git/trees/multi-agent-reward?recursive=1")
    out["labs_molt_files"] = [x["path"] for x in lm_tree.get("tree", [])] if isinstance(lm_tree, dict) else lm_tree
    # ZihanWang314/CoE branches compare
    coe_cmps = {}
    for br in ["convert_moe_to_coe", "quest_attn", "simple"]:
        c = gh_api(f"repos/ZihanWang314/CoE/compare/main...{br}")
        if isinstance(c, dict) and "commits" in c:
            coe_cmps[br] = {"ahead_by": c.get("ahead_by"), "commits": [x["commit"]["message"].splitlines()[0] for x in c.get("commits", [])[-8:]]}
        else:
            coe_cmps[br] = c
    out["coe_branches_cmp"] = coe_cmps

    # Frontier-CS open PR 168 & codex/number-loop-scoring on FrontierCS org
    out["frontiercs_number_loop"] = gh_api("repos/FrontierCS/Frontier-CS/compare/main...codex/number-loop-scoring")
    if isinstance(out["frontiercs_number_loop"], dict) and "files" in out["frontiercs_number_loop"]:
        out["frontiercs_number_loop"] = {
            "ahead_by": out["frontiercs_number_loop"].get("ahead_by"),
            "commits": [x["commit"]["message"].splitlines()[0] for x in out["frontiercs_number_loop"].get("commits", [])],
            "files": [f["filename"] for f in out["frontiercs_number_loop"].get("files", [])],
        }

    (RAW / "supplement_audit.json").write_text(json.dumps(out, indent=2))
    print("DONE supplement:", {k: len(v) if hasattr(v, "__len__") else type(v).__name__ for k, v in out.items()})


if __name__ == "__main__":
    main()
