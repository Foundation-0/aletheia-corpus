import os
import subprocess
import concurrent.futures

BASE = os.path.expanduser("~/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29")

THREADS = [
    ("U1",  "6b33d88b-6560-83ea-8175-671fa6e57140", "cloud_u1_open_conjectures/CLOUD_U1_REPORT.md"),
    ("U2",  "6b33d898-974c-83e8-b399-5ec57819f159", "cloud_u2_fmm_records/CLOUD_U2_REPORT.md"),
    ("U3",  "6b33d8a7-74cc-83e9-8921-713d17a0b17d", "cloud_u3_qldpc_records/CLOUD_U3_REPORT.md"),
    ("U4",  "6b33d8a1-8280-83e8-acc9-aa130da7f174", "cloud_u4_shtuka_langlands/CLOUD_U4_REPORT.md"),
    ("U5",  "6b33d8a4-9420-83e8-8e28-b69f599bd169", "cloud_u5_sphere_packing/CLOUD_U5_REPORT.md"),
    ("U6",  "6b33d895-63d4-83e8-9645-969597f71154", "cloud_u6_pqc_zk_stark/CLOUD_U6_REPORT.md"),
    ("U8",  "6b33d8ad-b738-83e8-83ae-10e4585bb16b", "cloud_u8_equilibrium_physics/CLOUD_U8_REPORT.md"),
    ("U9B", "6b33d9eb-a190-83e9-b261-a63a1c91a15f", "cloud_u9b_symplectic_pde/CLOUD_U9B_REPORT.md"),
    ("U10", "6b33d977-4008-83e8-9ff6-5a15b7ec3178", "cloud_u10_complexity_barriers/CLOUD_U10_REPORT.md"),
    ("U11", "6b33d979-42fc-83e8-b86b-cfb4a8f58166", "cloud_u11_explicit_number_theory/CLOUD_U11_REPORT.md"),
    ("U12", "6b33d97a-4e38-83ea-9e95-43e0240f2164", "cloud_u12_bio_toric_diffusion/CLOUD_U12_REPORT.md"),
    ("U13", "6b33d9e4-1b5c-83e8-8056-26de282d7145", "cloud_u13_laver_self_distributive/CLOUD_U13_REPORT.md"),
    ("U14", "6b33d9ef-59b0-83e9-89c2-313b3f10f148", "cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md"),
    ("U16", "6b33dcaf-2174-83ea-ac8d-39eb9445a16a", "cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md"),
]

PROMPT = (
    "CRITICAL: Do NOT execute any shell commands, Python scripts, web fetches, or tools of any kind. "
    "You have already completed all verification. In ONE immediate text response, print your complete, "
    "self-contained final report verbatim from your prior turn, including all headline tables, exact "
    "constants/coordinates/matrices/circuits/proofs, prior-art citations, verification receipts, and "
    "full self-contained Python/C/Lean verifier code blocks."
)

def harvest_one(item):
    tag, uid, rel = item
    out_md = os.path.join(BASE, rel)
    if os.path.exists(out_md) and os.path.getsize(out_md) > 4096:
        return f"{tag}: ALREADY_HARVESTED ({os.path.getsize(out_md)} B)"
    log_path = os.path.join(os.path.dirname(out_md), f"harvest_{tag.lower()}.log")
    cmd = [
        "codex", "exec", "resume", "--cloud", "--skip-git-repo-check",
        "--effort", "low",
        "-o", out_md, uid, PROMPT
    ]
    try:
        with open(log_path, "w") as lf:
            p = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT, timeout=240)
        sz = os.path.getsize(out_md) if os.path.exists(out_md) else 0
        with open(log_path, "r", errors="replace") as lf:
            lines = [ln.strip() for ln in lf.read().splitlines() if ln.strip()]
        tail = lines[-1][:110] if lines else "empty"
        return f"{tag}: rc={p.returncode} bytes={sz} tail={tail}"
    except subprocess.TimeoutExpired:
        sz = os.path.getsize(out_md) if os.path.exists(out_md) else 0
        return f"{tag}: TIMEOUT_240S bytes={sz}"

if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(max_workers=13) as ex:
        for res in ex.map(harvest_one, THREADS):
            print(res, flush=True)
