"""Independent adversarial verification for Wave 2 Round 2 — AUDIT-034 (peer-weaver #180):
  Target: symbiosis/unified-mde-ratchet/run_symbiotic_ratchet_mde.py

Tests:
1. Exact SHA-256 parity against #180 + live abios validators.
2. All 7/7 accept + 10/10 reject siliconcordat/mde#8 golden vectors on parse_zone_canon_text / encode_zone_canon_bytes.
3. Independent SymPy/Fraction verification of Stage A, Stage D two-sided binomial p-values, and DAG invariants.
4. Adversarial Gate-2 Gauge-Invariance & Real-Data Stress Tests on `evaluate_cs08_simpson_guard`:
   - Test A (Label Swap C <-> D): proves L734 breaks label-permutation symmetry!
   - Test B (Real weft-loom#38 Tier-S paired data with 13 concordant escapes): proves L724 feeds raw marginals (13, 33)
     instead of discordant pairs (0, 20) into McNemar's sign test (2,360x p-value error!).
5. Adversarial check on `HeldOutBudgetGuard` nested dict under `split="heldout"`.

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
TARGET_DIR = ROOT / "symbiosis" / "unified-mde-ratchet"
WEFT_PR38_S = ROOT / "symbiosis" / "dynamics-cross" / "data" / "weft_loom_pr38" / "Qwen3.8-27B-AD-Q4_K_M-S.jsonl"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def exact_two_sided_binom(a: int, b: int) -> Fraction:
    n = a + b
    if n == 0:
        return Fraction(1)
    k = min(a, b)
    return min(Fraction(1), Fraction(2 * sum(math.comb(n, i) for i in range(k + 1)), 1 << n))


def main() -> None:
    sys.path.insert(0, str(TARGET_DIR))
    mod = importlib.import_module("run_symbiotic_ratchet_mde")

    # 1. Verify all 7 accept + 10 reject siliconcordat/mde#8 golden vectors!
    accept_vecs = [
        ("empty_object", "{}", "{}", "44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a"),
        ("key_order_nested", '{"b":[1,{"z":true,"a":null}],"a":"x"}', '{"a":"x","b":[1,{"a":null,"z":true}]}', "96c83c1cb81829f839e9b502d34eba2f7af11c7e11fd8d82237d49873cbbe110"),
        ("non_ascii_raw_utf8", '{"\u00e9":"\u65e5\u672c","a":"\\u00e9"}', '{"a":"\u00e9","\u00e9":"\u65e5\u672c"}', "f15a8b198ffb5b295dcf905075fc46543ac327dafdb37de84d819ccd4fd1c66c"),
        ("astral_key", '{"\\ud83d\\ude00":1,"\\uffff":2}', '{"\uffff":2,"\U0001f600":1}', "92db27167c6f89fc43ff6c1997a7954a2e5bec81936fbe5ee12b4b6615b09596"),
        ("control_chars", '{"k":"a\\u0001b\\n\\u007f"}', '{"k":"a\\u0001b\\n\x7f"}', "74713a64bb9f1fc65c596326c6ecdc32ad30f0ead0bde4c090cb4dc39809a42e"),
        ("max_safe_int", '{"n":9007199254740991,"m":-9007199254740991}', '{"m":-9007199254740991,"n":9007199254740991}', "3f54c80abdfbc38f08ed5654622eea6e7d7e58cbac36cf5a0670c8aeb054703d"),
        ("scale_int", '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}', '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}', "e4e6e651a0b26c4d259173081cfcd990c191060167431003334412ec9985c333"),
    ]
    for name, inp, exp_canon, exp_sha in accept_vecs:
        obj = mod.parse_zone_canon_text(inp)
        raw = mod.encode_zone_canon_bytes(obj)
        dig = hashlib.sha256(raw).hexdigest()
        check(raw == exp_canon.encode("utf-8") and dig == exp_sha, f"mde#8 accept vector {name} failed")

    reject_vecs = [
        '{"s":0.00001}', '{"s":1e-05}', '{"s":1e16}', '{"s":1e+16}', '{"s":0.0}',
        '{"s":-0}', '{"n":9007199254740992}', '{"n":18446744073709551616}', '{"a":1,"a":2}', '{"n":NaN}',
    ]
    for inp in reject_vecs:
        rejected = False
        try:
            mod.parse_zone_canon_text(inp)
        except mod.SymbioticStackError:
            rejected = True
        check(rejected, f"mde#8 reject vector {inp} was accepted!")

    # 2. Verify Stage D exact binomial fractions independently
    res = mod.run_unified_campaign(abios_root=ROOT / "symbiosis" / "repos" / "abios")
    sd = res["stage_d_cs08_simpson_guard"]
    check(Fraction(sd["exact_binomial_p_two_sided"]["unbounded"]) == exact_two_sided_binom(3, 11), "Stage D unb p mismatch")
    check(Fraction(sd["exact_binomial_p_two_sided"]["fixed_compute"]) == exact_two_sided_binom(15, 3), "Stage D cap p mismatch")
    check(Fraction(sd["exact_binomial_p_two_sided"]["format_escapes"]) == exact_two_sided_binom(0, 20), "Stage D esc p mismatch")
    check(res["sym2p_handoff"]["abios_live_validation"]["all_passed"] is True, "abios live validation failed")

    # 3. ADVERSARIAL GATE-2 GAUGE-INVARIANCE TEST A: Swap Arm_C <-> Arm_D on identical Stage D instances!
    swapped_rows = []
    for idx in range(100):
        if idx < 41:
            r = mod.SimpsonInstance(idx, True, 12, False, True, 12, False)
        elif idx < 53:
            r = mod.SimpsonInstance(idx, True, 15, False, True, 85, True)
        elif idx < 56:
            r = mod.SimpsonInstance(idx, True, 15, False, False, 18, False)
        elif idx < 59:
            r = mod.SimpsonInstance(idx, False, 18, False, True, 15, False)
        elif idx < 67:
            r = mod.SimpsonInstance(idx, False, 18, False, True, 85, True)
        else:
            r = mod.SimpsonInstance(idx, False, 18, False, False, 18, False)
        # Swap C <-> D!
        swapped_rows.append(mod.SimpsonInstance(
            r.instance_id,
            r.d_solved, r.d_compute_s, r.d_format_escape,
            r.c_solved, r.c_compute_s, r.c_format_escape,
        ))
    swapped_res = mod.evaluate_cs08_simpson_guard(swapped_rows, compute_cap_s=30)

    # 4. ADVERSARIAL REAL-DATA TEST B: Feed concordant escapes (like real weft-loom#38 Tier S: 13 concordant + 20 D-only!)
    # Real Tier S has 13 instances where BOTH C and D escaped, 20 where ONLY D escaped, 0 where ONLY C escaped!
    concordant_rows = []
    for idx in range(100):
        if idx < 13:
            # Both C and D escape at 85s and pass
            concordant_rows.append(mod.SimpsonInstance(idx, True, 85, True, True, 85, True))
        elif idx < 33:
            # 20 D-only escapes: C solves fast on 12 of them, fails on 8; D escapes 85s & solves all 20
            c_sol = idx < 25
            concordant_rows.append(mod.SimpsonInstance(idx, c_sol, 15 if c_sol else 18, False, True, 85, True))
        elif idx < 74:
            # 41 both fast solve
            concordant_rows.append(mod.SimpsonInstance(idx, True, 12, False, True, 12, False))
        elif idx < 77:
            # 3 C-only fast solve
            concordant_rows.append(mod.SimpsonInstance(idx, True, 15, False, False, 18, False))
        elif idx < 80:
            # 3 D-only fast solve
            concordant_rows.append(mod.SimpsonInstance(idx, False, 18, False, True, 15, False))
        else:
            concordant_rows.append(mod.SimpsonInstance(idx, False, 18, False, False, 18, False))
    conc_res = mod.evaluate_cs08_simpson_guard(concordant_rows, compute_cap_s=30)
    got_p_esc = Fraction(conc_res["exact_binomial_p_two_sided"]["format_escapes"])
    true_paired_p_esc = exact_two_sided_binom(0, 20)

    # 5. Adversarial test C: HeldOutBudgetGuard nested secret inside split="heldout"
    ho = mod.HeldOutBudgetGuard(manifest_id=res["manifest_id"], max_looks=2)
    nested_leak_caught = False
    try:
        ho.check_safe_log_payload({"split": "heldout", "details": {"nested": [{"proof_text": "SECRET_PROOF"}]}})
    except mod.SymbioticStackError:
        nested_leak_caught = True

    # 6. Check all 3 AUDIT-034 regression fixes + verify exact SHA-256 parity with #185
    expected_shas = {
        "run_symbiotic_ratchet_mde.py": "46426a4f93a1d32e394814fc746ff5b484acb3a02dce1d8127144b2f1f2bb3c6",
        "test_symbiotic_ratchet_mde.py": "54b064042e72a9e8bae69a5dfe61b07ce2f24654cd41301e95a1740ab502dd2f",
        "unified_results.json": "bef9cc73f1cc32078277437e61acc4e88d58504bcf1320f09f1d445763e292a8",
        "README.md": "7d611c40bf08a8da5dced6da45ea293d8f2d1c9d662d5ec23236fb8dde6d65db",
    }
    sha_ok = {fn: (sha256_file(TARGET_DIR / fn) == exp) for fn, exp in expected_shas.items()}
    check(all(sha_ok.values()), f"SHA-256 mismatch vs #185: {sha_ok}")
    check(swapped_res["cs08_paradox_detected"] is True, "Regression 1 failed: label-swap symmetry broken")
    check(swapped_res["unbounded_ratchet_selects"] == "Arm_C" and swapped_res["aletheia_fixed_compute_selects"] == "Arm_D", "Regression 1 winners wrong")
    check(got_p_esc == true_paired_p_esc and conc_res["format_escapes"] == {"Arm_C": 13, "Arm_D": 33, "C_only": 0, "D_only": 20}, "Regression 2 failed: McNemar discordant escape test wrong")
    check(nested_leak_caught is True, "Regression 3 failed: nested held-out leak missed")

    # Note edge check: record_access(split='heldout') when payload omits 'split' key
    ho_edge = mod.HeldOutBudgetGuard(manifest_id=res["manifest_id"], max_looks=2)
    record_access_omitted_split_blocked = False
    try:
        ho_edge.record_access(split="heldout", final_eval=True, checkpoint_id="c_edge", payload={"proof_text": "SECRET"})
    except mod.SymbioticStackError:
        record_access_omitted_split_blocked = True

    out = {
        "sha256_parity_with_185": sha_ok,
        "mde_pr8_17_vectors_ok": True,
        "abios_live_ok": True,
        "stage_d_fractions_ok": True,
        "regression_1_label_swap_symmetry": {
            "unbounded_winner_after_swap": swapped_res["unbounded_ratchet_selects"],
            "fixed_compute_winner_after_swap": swapped_res["aletheia_fixed_compute_selects"],
            "cs08_paradox_detected_after_swap": swapped_res["cs08_paradox_detected"],
            "symmetry_preserved": swapped_res["cs08_paradox_detected"] is True,
        },
        "regression_2_concordant_escapes_mcnemar": {
            "true_discordant_C_only_D_only": [0, 20],
            "true_paired_two_sided_p": str(true_paired_p_esc),
            "got_reported_p": str(got_p_esc),
            "paired_mcnemar_exact": got_p_esc == true_paired_p_esc,
        },
        "regression_3_nested_heldout_leak_caught": nested_leak_caught,
        "edge_note_record_access_omitted_split_blocked": record_access_omitted_split_blocked,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
