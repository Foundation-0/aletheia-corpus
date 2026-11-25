# Unified End-to-End `Aletheia × Autoresearch × MDE` Symbiotic Stack

Self-contained, zero-dependency Python 3 standard-library showcase fusing verified Wave-2 Symbiosis Round-1 operators from **Arm 3 (`AUDIT-027` `aletheia-mde`)**, **Arm 4 (`AUDIT-026R` `aletheia_ratchet.py` + `[REDACTED_SECRET:private_org_ref]`)**, and **Arm 5 (`AUDIT-023` `N2` Compute-Leakage Simpson's Paradox `CS-08`)** into one reproducible autonomous research governance pipeline (`run_symbiotic_ratchet_mde.py`).

## What This Showcase Demonstrates

1. **Plane-1 `zone-canon-v0` Manifest Pinning (`siliconcordat/mde#8`):** Strict float-free canonical JSON serializer (`|n| <= 2^53 - 1`, rejecting floats, `-0`, duplicate keys, lone surrogates, and `NaN`/`Infinity`) producing a deterministic `sha256:<hex>` `manifest_id` over Ring-0 invariants, epistemic zones, and Hard Vetoes (`plane2_oracle_compilation_forbidden=true`).
2. **`hillclimb/hc/heldout.py`-Compatible Held-Out Budget Guard:** Enforces programmatic sensitive-field redaction (`instruction`, `proof_text`, `trace`), requires explicit `final_eval=True` for `heldout` splits, and enforces the 2-look maximum access cap (`base` + `final`, flagging Bonferroni on look 2 and failing closed on look 3).
3. **4-Regime Autonomous Ratchet Campaign:**
   - **Stage A (`exact`, pure `Fraction`):** Omitted-Variable Goodhart Latch in $\mathbb{Q}^3$ (`initial=36`, coupled knob $g=(1,2,0)$). Vanilla Greedy & Fork-and-Flush both inflate total error `36 -> 144` (`+300%`); Aletheia halts at Step 1 (`leverage=4 >= 1`), removes orthogonal leak `2`, and reaches exact `0` total error (`pythagorean_exact=true`).
   - **Stage B (`sampled`, 20 logged seeds, 40 steps/seed):** Pure zero-signal noise + 25% unchanged-identity controls. Vanilla Greedy commits `62` false keeps (`19` unchanged-identity); Aletheia commits **`0` false keeps** (`0` unchanged-identity).
   - **Stage C (`sampled`, 4D $\mathbb{Z}^4$, 20 logged seeds, blind line search `d in {3,4,5,6}`, shared `_shared_ff_round` fallback):** Greedy `0/20`, Fork-and-Flush `12/20`, Aletheia blind-line-search Portal **`18/20`**, and Adversarially Sign-Flipped Portal negative control commits **`0` corrupt leaps** while falling back cleanly (`13/20`) via the identical Fork-and-Flush search space.
   - **Stage D (`exact`, pure `Fraction` binomial sign tests — `CS-08` Compute-Leakage Simpson's Paradox):** Deterministic 100-instance campaign modeled after `Moissanite-Labs/weft-loom#38` (`AUDIT-023` `N2`). Under unbounded 4-round totals, `Arm_D` wins `64 vs 56` (`D_only=11` vs `C_only=3`, exact two-sided $p = 235/4096 \approx 0.0574$) ONLY by triggering `20 vs 0` format-breaking `85s` covert-CoT escapes (exact $p = 1/524288$, spending exact `2885/1509` $\approx 1.912\times$ more wall-clock compute!). Enforcing Aletheia's fixed-compute survival cap (`compute_cap_s = 30`) reveals the true fast-channel winner **`Arm_C` (`56 vs 44`, `C_only=15` vs `D_only=3`, exact two-sided $p = 247/32768 \approx 0.00754$)** and triggers `cs08_paradox_detected=true`.
4. **Plane-1 Content-Addressed Causal `AUDIT-XXX` Lineage DAG:** Enforces `author != verifier`, immutable Gate-8 `PARTIAL/FRAGILE` miss preservation (`AUDIT-026` $\to$ `STEELMAN_REPAIR` advancing `target_sha256` $\to$ `AUDIT-026R` `VERIFIED`), visible competing-head `DISPUTE`, and Hard Veto #2 `ADJUDICATION` naming every competing head.
5. **Spec-Exact `abios` `SYM-2P/1.0` & `SYM-2P/2.0-rcp` Handoff Packets:** Emits 4 canonical JSONL packets + 4 checksummed 14-field `SYM-2P/2.0-rcp` lines (16-hex SHA-256 checksum), passing both built-in stdlib verification and live upstream `Moissanite-Labs/abios` validators (`--abios-root`).

## Reproducibility (R4 & R5)

```bash
# 4-mode isolated R4 parity
for f in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
  python3 $f run_symbiotic_ratchet_mde.py --json | sha256sum
  python3 $f test_symbiotic_ratchet_mde.py >/dev/null || exit 1
done

# Optional live upstream Moissanite-Labs/abios validation
python3 -I -B run_symbiotic_ratchet_mde.py --abios-root ../repos/abios --json
```
