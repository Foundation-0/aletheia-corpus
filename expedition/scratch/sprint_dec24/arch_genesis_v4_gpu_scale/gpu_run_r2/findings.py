"""Report exact accuracy numerators with shared denominators, seed 370 then 371."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import ROOT, read, digest, require, SEEDS, LENGTHS

summary = read("SUMMARY_R2.json")
sha = digest((ROOT / "SUMMARY_R2.json").read_bytes())
require([line.split()[0] for line in (ROOT / "parity.sha256").read_text().splitlines()] == [sha]*3,
        "parity receipts")
arms = ("cdqi", "qwen4_hd", "no_csot", "no_delay", "llama_rope", "alibi")
results = summary["results"]
gates = summary["gates"]
energy = summary["energy"]


def pair(arm, fn):
    return " / ".join(str(fn(results[str(s)][arm])) for s in SEEDS)


def table(items):
    print("| " + " | ".join(items) + " |")


def fit(r):
    t = r["train"]
    if not r["fit"]:
        return "miss"
    return f'{t["steps_to_90pct"]} · {t["tokens_to_90pct"]:,} · {r["ratio_to_cdqi"]:.3f}×'


def accuracy(r, n):
    d = r["dense"][str(n)]
    return f'{round(d["non_state_macro"]*2304)} · {round(d["macro"]*6144)}'


def drops(r, n):
    return " · ".join(f'{r["ptq"][mode][n]["drop_pp"]:+.4f}' for mode in ("W4-H64", "IH-4"))


def wd(r, n):
    v = r["wd"][n]
    return f'{v["pruned"]}/{v["clusters"]} ({v["pruned_pct"]:.3f}%) · {v["speedup"]:.3f}×'


print(f'# CDQI 1M R2 — {summary["status"]} ({sum(gates.values())}/9 gates passed)')
print("Passed " + ", ".join(k for k, ok in gates.items() if ok) + ". Failed " +
      ", ".join(k for k, ok in gates.items() if not ok) + ".")
print("Seeds 370 / 371. Fit is the first full ≥90% non-state panel at 128, confirmed on consecutive panels. RoPE and ALiBi missed at 8,192 steps (16,777,216 tokens), so their scores are diagnostic.")
print("Exact accuracy pairs give non-state numerator out of 2,304 · four-task numerator out of 6,144. Only 128 was used for selection.")
print()
table(["Arm", "First step · tokens · ratio to CDQI"] + [str(n) for n in LENGTHS])
table(["---"]*6)
for arm in arms:
    table([arm, pair(arm, fit)] + [pair(arm, lambda r: accuracy(r, n)) for n in LENGTHS])
print()
print("At 2048 Qwen retained 92.97% / 89.32% induction and 88.67% / 79.51% non-state. CDQI reached 98.22% / 99.70% non-state. Qwen required 2.40× / 6.62× as many tokens to fit. CDQI’s four-task leads of 7.60 / 14.65 pp missed the 10 pp requirement on seed 370.")
print("At 2048 CDQI scored 98.83% / 100% on overwrite against 66.80% / 33.59% without CSOT. Qwen was stronger than the no-CSOT control on overwrite in both seeds.")
print("Q15.16 shows injected down-projection stress overflows out of 640 rows and peak absolute value in raw Q16 units (divide by 65,536). PTQ shows dense minus quantized four-task accuracy in pp. Negative values are gains.")
print()
table(["Arm", "Rows · peak Q16", "128 W4-H64 · IH-4", "2048 W4-H64 · IH-4", "PCA WD 1024", "PCA WD 4096"])
table(["---"]*6)
for arm in arms:
    table([arm, pair(arm, lambda r: f'{r["ane"]["overflow_rows"]} · {r["ane"]["peak_q16"]}'),
           pair(arm, lambda r: drops(r, "128")), pair(arm, lambda r: drops(r, "2048"))] +
          [pair(arm, lambda r: wd(r, n)) if results["370"][arm]["wd"] else "—" for n in ("1024","4096")])
print()
audits = [v for group in results.values() for r in group.values() for v in (r["wd"] or {}).values()]
print(f'Key-only PCA WD-CSD on primary arms, 32 queries per seed and prefix. Pruned clusters and dense/sparse time exclude index build. Across {sum(v["queries"] for v in audits)} queries, {sum(v["violations"] for v in audits)} bound violations, {sum(v["flips"] for v in audits)} argmax flips (both ALiBi 370 at 1024), max logit error {max(v["max_logit_error"] for v in audits):.7g}.')
print("CDQI pruned more than Qwen but decoded more slowly than dense. It avoided Qwen’s injected stress overflows and had smaller 2048 drops for both PTQ methods on both seeds. Stress does not establish runtime overflow.")
print(f'Selected training and evaluation NVML readings were {energy["energy_wh_run"]:.5f} Wh, {energy["nvml_avg_power_w"]:.3f} W, {energy["peak_vram_mib"]:.2f} MiB peak, {energy["POST_EXIT_VRAM_MIB"]} MiB maximum post-exit. UNCONTROLLED_LAPTOP_NOT_CLAIMED.')
print("ALiBi 370 retained 512 bytes before training exit. No retraining. The Qwen receipts were reused with separate quantized-only 128 predictions. Four tuning checkpoints are outside the selected twelve.")
print(f'R4 matched in three modes, zero bare assertions. SUMMARY_R2.json SHA-256 `{sha}`. Verified with `sha256sum -c SHA256SUMS_R2` in gpu_run_r2.')
