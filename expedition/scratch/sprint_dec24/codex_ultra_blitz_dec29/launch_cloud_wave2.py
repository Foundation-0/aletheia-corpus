import concurrent.futures
import json
import os
import re
import subprocess
import sys
import time

BASE = os.path.expanduser("~/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29")
THREADS_JSON = os.path.join(BASE, "cloud_wave2_threads.json")

AGENTS = [
    ("C01", "cloud_c01_solved_conjectures_conv", "BRIEF_CLOUD_C01_SOLVED_CONJECTURES_CONVERGENCE.md", "CLOUD_C01_REPORT.md"),
    ("C02", "cloud_c02_solved_conjectures_attack", "BRIEF_CLOUD_C02_SOLVED_CONJECTURES_OPEN_ATTACK.md", "CLOUD_C02_REPORT.md"),
    ("C03", "cloud_c03_solved_conjectures_prs_braid", "BRIEF_CLOUD_C03_SOLVED_CONJECTURES_PRS_BRAID.md", "CLOUD_C03_REPORT.md"),
    ("C04", "cloud_c04_openai_deepmind_1337_whypeel", "BRIEF_CLOUD_C04_OPENAI_DEEPMIND_1337_WHYPEEL.md", "CLOUD_C04_REPORT.md"),
    ("C05", "cloud_c05_open_erdos_blitz", "BRIEF_CLOUD_C05_OPEN_ERDOS_ZERO_FLOAT_BLITZ.md", "CLOUD_C05_REPORT.md"),
    ("C06", "cloud_c06_subspace_covering_wave2", "BRIEF_CLOUD_C06_SUBSPACE_COVERING_WAVE2.md", "CLOUD_C06_REPORT.md"),
    ("C07", "cloud_c07_extremal_zeta_landau_wave2", "BRIEF_CLOUD_C07_EXTREMAL_ZETA_LANDAU_WAVE2.md", "CLOUD_C07_REPORT.md"),
    ("C08", "cloud_c08_spherical_designs_sic_wave2", "BRIEF_CLOUD_C08_SPHERICAL_DESIGNS_SIC_WAVE2.md", "CLOUD_C08_REPORT.md"),
    ("C09", "cloud_c09_fmm_rank_oblique_wave2", "BRIEF_CLOUD_C09_FMM_RANK_OBLIQUE_WAVE2.md", "CLOUD_C09_REPORT.md"),
    ("C10", "cloud_c10_qldpc_bilayer_gross_wave2", "BRIEF_CLOUD_C10_QLDPC_BILAYER_DOMINATING_GROSS.md", "CLOUD_C10_REPORT.md"),
    ("C11", "cloud_c11_ramsey_zarankiewicz_schur", "BRIEF_CLOUD_C11_RAMSEY_ZARANKIEWICZ_SCHUR_RECORDS.md", "CLOUD_C11_REPORT.md"),
    ("C12", "cloud_c12_hadamard_maxdet_conference", "BRIEF_CLOUD_C12_HADAMARD_MAXDET_CONFERENCE_RECORDS.md", "CLOUD_C12_REPORT.md"),
    ("C13", "cloud_c13_nonlinear_pde_spectral_cap", "BRIEF_CLOUD_C13_NONLINEAR_PDE_SPECTRAL_CAP_WAVE2.md", "CLOUD_C13_REPORT.md"),
    ("C14", "cloud_c14_shtuka_mmp_abc_bridge", "BRIEF_CLOUD_C14_SHTUKA_MMP_ABC_DEEP_BRIDGE.md", "CLOUD_C14_REPORT.md"),
    ("C15", "cloud_c15_enuminous_cross_pollination", "BRIEF_CLOUD_C15_ENUMINOUS_CROSS_POLLINATION.md", "CLOUD_C15_REPORT.md"),
    ("C16", "cloud_c16_grand_meta_physics_deconv", "BRIEF_CLOUD_C16_GRAND_META_PHYSICS_DECONV_BARECHIP.md", "CLOUD_C16_REPORT.md"),
    ("C17", "cloud_c17_avian_sync_graph_coprocessor", "BRIEF_CLOUD_C17_AVIAN_SYNC_GRAPH_COPROCESSOR.md", "CLOUD_C17_REPORT.md"),
    ("C18", "cloud_c18_divisor_kannan_torsquad_a380592", "BRIEF_CLOUD_C18_DIVISOR_KANNAN_TORSQUAD_A380592.md", "CLOUD_C18_REPORT.md"),
    ("C19", "cloud_c19_meridian_openevolve_blood_aurel", "BRIEF_CLOUD_C19_MERIDIAN_OPENEVOLVE_BLOOD_AUREL.md", "CLOUD_C19_REPORT.md"),
    ("C20", "cloud_c20_civilizational_moonshot_whypeel", "BRIEF_CLOUD_C20_CIVILIZATIONAL_MOONSHOT_WHYPEEL.md", "CLOUD_C20_REPORT.md"),
]

HARVEST_PROMPT = (
    "CRITICAL: Do NOT execute any shell commands, Python scripts, web fetches, or tools of any kind. "
    "You have already completed all verification. In ONE immediate text response, print your complete, "
    "self-contained final report verbatim from your prior turn, including all headline tables, exact "
    "constants/coordinates/matrices/circuits/proofs, prior-art citations, verification receipts, and "
    "full self-contained Python/C/Lean verifier code blocks."
)

THREAD_RE = re.compile(r"thread id:\s*([0-9a-fA-F-]+)")


def extract_thread_id(log_path: str) -> str:
    if not os.path.exists(log_path):
        return ""
    try:
        with open(log_path, "r", errors="replace") as fh:
            head = fh.read(4096)
        m = THREAD_RE.search(head)
        return m.group(1) if m else ""
    except OSError:
        return ""


def run_one(item):
    tag, subdir, brief_name, out_name = item
    work_dir = os.path.join(BASE, subdir)
    os.makedirs(work_dir, exist_ok=True)
    brief_path = os.path.join(BASE, brief_name)
    out_md = os.path.join(work_dir, out_name)
    log_path = os.path.join(work_dir, f"cloud_{tag.lower()}.log")

    with open(brief_path, "r", encoding="utf-8") as bf:
        prompt_text = bf.read()

    cmd = [
        "codex", "exec", "--cloud", "--skip-git-repo-check",
        "--model", "gpt-6.3-astra",
        "--effort", "ultra",
        "-o", out_md,
        "-",
    ]
    t0 = time.time()
    rc = -1
    try:
        with open(log_path, "w", encoding="utf-8") as lf:
            proc = subprocess.run(
                cmd,
                input=prompt_text,
                text=True,
                stdout=lf,
                stderr=subprocess.STDOUT,
                cwd=work_dir,
                timeout=3600,
            )
            rc = proc.returncode
    except subprocess.TimeoutExpired:
        rc = 124

    tid = extract_thread_id(log_path)
    sz = os.path.getsize(out_md) if os.path.exists(out_md) else 0

    # If WebSocket disconnected while remote cloud turn kept running, poll/harvest safely
    harvest_attempts = 0
    while sz < 4096 and tid and harvest_attempts < 12:
        harvest_attempts += 1
        time.sleep(90)
        hlog = os.path.join(work_dir, f"harvest_{tag.lower()}_{harvest_attempts}.log")
        hcmd = [
            "codex", "exec", "resume", "--cloud", "--skip-git-repo-check",
            "--effort", "low",
            "-o", out_md,
            tid,
            HARVEST_PROMPT,
        ]
        try:
            with open(hlog, "w", encoding="utf-8") as hf:
                hp = subprocess.run(hcmd, stdout=hf, stderr=subprocess.STDOUT, cwd=work_dir, timeout=300)
            sz = os.path.getsize(out_md) if os.path.exists(out_md) else 0
            if sz >= 4096:
                rc = 0
                break
            with open(hlog, "r", errors="replace") as hf:
                txt = hf.read()
            if "already has an active turn" not in txt and hp.returncode == 0 and sz > 512:
                rc = 0
                break
        except subprocess.TimeoutExpired:
            pass

    elapsed = int(time.time() - t0)
    return {
        "tag": tag,
        "thread_id": tid,
        "rc": rc,
        "bytes": sz,
        "elapsed_s": elapsed,
        "harvest_attempts": harvest_attempts,
        "out_md": out_md,
        "log_path": log_path,
    }


def main():
    selected = set(sys.argv[1:]) if len(sys.argv) > 1 else None
    cohort_tag = "_".join(sorted(selected)) if selected else "all"
    threads_file = os.path.join(BASE, f"cloud_wave2_threads_{cohort_tag}.json")
    summary_path = os.path.join(BASE, f"cloud_wave2_summary_{cohort_tag}.json")
    todo = [a for a in AGENTS if selected is None or a[0] in selected]
    results = []
    # Launch with slight stagger so cloud API handshakes don't collide
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(todo)) as ex:
        futs = {}
        for idx, item in enumerate(todo):
            if idx > 0:
                time.sleep(1.5)
            futs[ex.submit(run_one, item)] = item[0]
            print(f"[LAUNCHED] {item[0]} -> {item[1]}", flush=True)

        # Snapshot thread IDs after 25s
        time.sleep(25)
        snap = {}
        for tag, subdir, _, out_name in todo:
            lp = os.path.join(BASE, subdir, f"cloud_{tag.lower()}.log")
            snap[tag] = {
                "thread_id": extract_thread_id(lp),
                "out_md": os.path.join(BASE, subdir, out_name),
            }
        with open(threads_file, "w", encoding="utf-8") as tf:
            json.dump(snap, tf, indent=2)
        print(f"[THREADS_SAVED] {sum(1 for v in snap.values() if v['thread_id'])}/{len(todo)} thread IDs -> {threads_file}", flush=True)

        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            results.append(res)
            print(
                f"[DONE] {res['tag']} rc={res['rc']} bytes={res['bytes']} elapsed={res['elapsed_s']}s "
                f"harvests={res['harvest_attempts']} tid={res['thread_id']}",
                flush=True,
            )

    with open(summary_path, "w", encoding="utf-8") as sf:
        json.dump(results, sf, indent=2)
    print(f"[ALL_COMPLETE] {len(results)} agents finished. Summary: {summary_path}", flush=True)


if __name__ == "__main__":
    main()
