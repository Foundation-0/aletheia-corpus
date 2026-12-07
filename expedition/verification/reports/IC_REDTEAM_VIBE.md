# External Acquisition IC Red-Team Report — Reviewer 2b (`vibe` / `mistral-large-4-0`)

- **Date (UTC):** `2026-12-04T15:53:24Z`
- **External Provenance (`SOP-11`, Recorded Outside Prompt):** CLI `vibe` (`3.1.4`), model `mistral-large-4-0` (Mistral Large 4 architecture; 0 Gemini, 0 Claude; brief-designated fallback while `grok-4.7` ran long), invoked via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` in isolated read-only snapshot dir.
- **Reviewed Dossier:** `scratch/NEO_LAB_IC_DOSSIER.md` (`sha256: a0d77d9059abb513d0e3146a580aca42f00049ae82ece101d8654ee92a0738df`)
- **Prompt Blindness:** Verified `0` model/vendor/CLI/internal-ID leaks in prompt.

---

# RED-TEAM MEMO — Neo-Lab IC Technical Due Diligence
**Reviewer:** VP Research & Corp-Dev TDD (adversarial) | **Date:** Dec 4, 2026 | **Scope:** Read-only kill/escalate adjudication, 7-day / $415.40 budget

---

## (a) Brutal Kills (Fails 5-Minute Technical Due Diligence)

| Candidate | Verdict | Exact Kill Reason |
|---|---|---|
| **Grand Unification `DetHolo-Loom`** | **KILLED (over-scoped)** | Composing M5⊗M1⊗M3 into one vertical stack in 7 days is scope sprawl by construction. It would ship a thin composite of three partially-proven modules instead of one undeniable artifact. Under a $415.40 / 7-day constraint, unification is a showcase-lock liability, not an asset. Kill as a pitch; harvest its parts. |
| **`M2` — `GaugeThermostat`** | **KILLED** | Its own probe falsified the core hypothesis: real H200 L20 is Hermitian-negative, not skew-rotated; `W(M)`/`d_∞` overlap adversaries AND false-accepts at 100%. What remains (full-dim `eff_rank`/`gs_stab` + QR-hook LoRA monitoring) is a monitoring dashboard, not an acquisition primitive — exactly the "post-hoc dashboard" category the 2026 tape rejects. |
| **`M4` — `Chiral-VLM` as an acquisition thesis** | **KILLED as standalone; salvage as a feature** | The `3^t mod P` chiral digest + TV hysteresis + HMAC hard-kill is concise, already at 100% frame-swap catch, and trivially re-derivable once seen — no moat. Static single-frame injection still rests on probabilistic VLM weights (92.19%), beneath the algebraic boundary. Not a $B asset; a hardening feature. |
| **`M6` — `Hodge-MoE`** | **KILLED for this cycle (hardware-blocked)** | The payoff requires multi-node EP ≥ 16–256 IB+NVLink clusters. Budget holds single-node `sm_120` only ($89.72 Brev); no `sm_100`/B200 multi-node. We could only show simulation + single-GPU PDHG latency — unverifiable theater in live diligence. |
| **Full master-weight-free `NVFP4` training via Cayley-in-E2M1** | **KILLED (structurally proved)** | Direct E2M1 quantization of Cayley rotations causes diffusive random-walk drift off SO(d) (`‖QQᵀ−I‖_F/√d = 0.278–0.335`, 0/5 W). Memory-hiding audit shows EF8 wins only via +178% shadow bits. The viable path (frozen NVFP4 + Q1.30 LoRA + int64 outer) is M1, not this. |
| **Rescuing L20 `signed_cone_cos` via `W(M)`/`d_∞`** | **KILLED** | Falsified on real silicon; do not spend GPU dollars here. |

**Grand Unification vs. Focused Wedge adjudication:** Under 7 days / $415.40, the **Focused Wedge wins decisively**. Diligence math: one end-to-end proven artifact beats three 60%-proven ones; buyers (NVIDIA, DeepMind) pay for demonstrated bit-exact parity on real `sm_120`, not integration narratives.

**Expiring Dec-9 Meta `$93.37` adjudication:** **Use-or-lose trap, not a strategic asset.** It is a 5-day fuse on fine-tuning credits, not durable capability. Spend it only if it converts M4's residual gaps (92.19% → ≥98% injection catch) into a demo for the #1 pick's multimodal firewall story; otherwise it expires worthless. Do not anchor the investment thesis to it.

---

## (b) #1 Highest-Probability Acquisition Breakthrough & #2 Runner-Up (7-Day Executable)

**#1 — `M5` (`DetReduce-KV` + `DetMoLA-sm120`): bit-exact RL rollout–trainer parity + zero-spill long-context attention.**
- **Why it wins:** W4 is the dossier's self-declared "Sleeper #1," and `MoLT` is the sharpest live stress case (268× sub-roofline, 256–1,024 reg spills, recurrent 1-ULP Split-KV drift). The team already holds the antidote: 1/20-digest `int64` tree reduction (0 ULP), Lean-proved zero-spill `bent_4` at 946.4–946.9 GB/s, and V720 0%-FN pruning live-verified. This is the only candidate with a falsifiable, hardware-backed, already-partially-proven kill shot against a named 2026 baseline.
- **Target acquirers:** NVIDIA (native NVFP4/cross-SKU kernels, W1), Thinking Machines, AI labs doing long-context RLVR (rollout–trainer parity is the tax on every RL run).
- **Why they buy vs. build:** TBIK/Detent leave MoE/EP, NVFP4 micro-scales, and ≥4× KV compression unsolved; in-house parity fixes take quarters and break under Split-KV ordering — Neo-Lab already has 0-ULP receipts.
- **Dollar allocation:** Brev `$60` sm_120 parity matrix (B∈{1,8,32}, Split-KV {1,4,16,64}, T∈{8K,32K,128K}); Baseten `$25` gVisor Oracle-Lock certified runs; Modal `$14.34` one surgical H200/B200 parity check; Meta `$93.37` only if folded into the multimodal demo; Nebius `$0` (standby); `$0` Lean/CPU for all proofs first. Total ≤ $415.40.

**#2 Runner-Up — `M1` (`SiliCert`): bit-exact NVFP4 + int64 outer Split-K + Frozen-NVFP4/Q1.30 Cayley–Stiefel LoRA.**
- **Why runner-up:** Quantization ΔNLL receipts are already brutal (−98.5% NVFP4_g16 on Gemma-4-31B), and the master-free path is honestly killed, leaving a clean, defensible frozen-base + adapter story with formal PTX soundness.
- **Target acquirers:** NVIDIA (W1 native NVFP4), silicon vendors needing training-side NVFP4 without BF16 master HBM bloat.
- **Risk to manage:** must differentiate sharply from QLoRA — the bit-exact Split-K epilogue + Lean-proved zero-spill PTX is the differentiator.
- **Dollar allocation:** Brev `$29.72` remaining sm_120 runs; rest of pools as in #1; Lean/CPU free.

---

## (c) The 3 Undeniable Killer Proof-Points

1. **Formal certificate:** Pure-`Init` Lean 4.36.0 theorem (0 `sorry`, 0 `Classical.choice`, axiom set ⊆ {propext, Quot.sound}) proving associativity + no-overflow of the 2-pass exact global-max `int64` O(log|G|) butterfly Split-KV reduction for N ≤ 1M, plus `MoLT` Props 1–2 — closing the order-invariance break that online rescaling provably introduces.
   - **Silicon metric:** 0 ULP drift across Split-K {1,4,16,64} × B {1,8,32} × T {8K,32K,128K} on live `sm_120`, 0 B spill, ≤1.03–1.10× BF16 FlashDecoding, ≥3× MoLT at T=16K–32K.
   - **Falsification baseline:** beat `MoLT` `decoding.py` (15.16 ms/tok, 268× sub-roofline) and `Detent` 1.04–1.17× overhead; **kill condition:** any persistent >0-ULP drift or >1.10× slowdown at T=128K.
2. **Formal certificate:** Lean→`sm_120` PTX bisimulation for zero-spill `bent_4`/`D*`/`U_64` fused with native FP4 MMA, with exact-ℚ IEEE-754/FP4 error envelope (not floats-as-reals).
   - **Silicon metric:** 946+ GB/s sustained, 14 ptxas regs, 0 B spill, >85% cuBLASLt SOL, ΔNLL −98.5% NVFP4_g16 class result on Gemma-4-31B.
   - **Falsification baseline:** NVIDIA `2509.25149` / Quartet II / ECO lack unified sm_100+sm_120 single-source kernels; **kill condition:** any silent BF16 fallback or master-weight HBM bloat detected in profiling.
3. **Formal certificate:** `import all` zero-Choice audit + gVisor Oracle-Lock receipt chain for the certified RLVR loop (tamper-proof, O_NOFOLLOW, 0.45s boot).
   - **Silicon/ops metric:** CISPO keep-set retention 100% vs 88.9% flat, collapse caught pre-eval, pass@1 26.6% on Pure-`Init` Lean 4.36.0.
   - **Falsification baseline:** W3 support-contraction/entropy-collapse literature (2504.13837, 2505.22617); **kill condition:** any verifier-hacking escape or oracle-free collapse reproduction under the locked harness.

---

## (d) Sharpest Blind Spot / Missing Counterexample

**The `ptxas → SASS` TCB hole on the #1 pick.** Every Lean proof terminates at PTX; the compiler's PTX→SASS lowering on `sm_120` is only empirically audited (`cuobjdump`/`compute-sanitizer`). A single miscompiled SASS instruction that preserves PTX-level semantics but perturbs register allocation or FP4 rounding would invalidate the 0-ULP claim precisely where it matters — and `lemma`'s precedent (proves ℝ-equality, executes FP32, admits NaNs anyway) shows how easily this class of gap hides. **Missing counterexample not yet run:** an adversarial Split-KV batch permutation specifically constructed to exploit 2-pass max ordering at N near 1M with heavy-tailed `int64` magnitudes (the Dec-4 probe used random permutations of 32×64; it did not stress the N≤1M overflow boundary or adversarial rather than random orderings). Live diligence should demand both before any term sheet.
