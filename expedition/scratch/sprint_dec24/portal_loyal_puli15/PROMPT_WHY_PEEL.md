# SOP-25 x SOP-27 Recursive Why-Peel & Exact Rational Verification — Loyal Puli 1.5 (`loyal.ai/puli1.5`)

You are executing a rigorous, zero-fluff **SOP-25 Expectation-Mismatch Inversion × SOP-27 Retrodictive Why-Peel** with the mandatory **T1–T4 False-Bedrock Sieve** on the already-excavated Loyal Puli 1.5 (`LoyalAI/Loyal-Puli-1.5-30B`) artifacts in this directory (`FINDINGS.md`, `PULI15_EXCAVATION_REPORT.md`, `raw_t0/`, `depth1/`, `depth2/`, `interpose/`).

## Deliverables (write in this working directory)
1. **`verify_puli15_bitbudget.py`** (zero-shared-code exact `fractions.Fraction` / `int` verifier, ZERO floats for bit-accounting & IEEE-754 FP16 bit-slip check, ZERO bare `assert`s — use explicit `if ...: raise AssertionError(...)`):
   - Exactly verify the published `codec.py` bit-budget:
     - `128` base-3 trits packed 5/byte (`ceil(128/5) = 26` bytes? Or exact layout from `depth1/`/`raw_t0/`!) + 1-byte `log2` scale `2^((b-128)/24)` + `8 x 2-bit` gain LUT `{0.62, 0.86, 1.12, 1.48}` -> exact rational `bits/weight` and exact total bytes for the `24.99B` ternary matrices + 4-bit K/V & `lm_head` + 3-bit embeddings + BF16 norms.
   - Exactly verify the **Metal FP16 bit-slip trick** (`mask 0xC000` / `0xC000C000` on IEEE-754 binary16 bit patterns!): verify over ALL 4 2-bit input codes `{00, 01, 10, 11}` what exact binary16 float value is produced by bit-masking/shifting into sign+exponent bits without `int->fp16` conversion, and document any NaN/Inf/signed-zero/magnitude quirks!
   - Run 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) and verify identical stdout SHA-256 across all 3 runs (`rc=0`).
2. **`SOP27_WHY_PEEL_PULI15.md`** (concise, razor-sharp, Law-4 honest):
   - **Stage A -> B Bare Operator Decomposition:** Strip all product branding ("Puli 1.5", "Underdog Bench") to bare operators:
     - `OP-1`: Base-3 `5-trits/byte` (`log2(3^5)/8`) + micro-block `2-bit` multiplicative gain LUT (`16-elem` sub-blocks inside `128-elem` `log2`-scaled blocks).
     - `OP-2`: Activation-side normalized `512x512` Hadamard + learned per-channel diagonal `z = H(x * d)` (isometry + diagonal preconditioner before ternarization).
     - `OP-3`: Low-rank additive residual `W_eff = W_tern + B @ A` (separating top-$r$ singular subspace from ternary bulk).
     - `OP-4`: Heterogeneous sensitivity bit-allocation (ternary bulk vs 4-bit K/V & `lm_head` vs 3-bit embed vs BF16 norms).
     - `OP-5`: IEEE-754 bit-level sign/exponent injection (`0xC000C000` Metal bit-slip) eliminating integer-to-float decode latency.
   - **Mandatory T1–T4 False-Bedrock Sieve** applied specifically to the TWO major surprises/anomalies in `PULI15_EXCAVATION_REPORT.md`:
     - **Surprise A:** Claimed `90%` retention at `1.79 bits/w` with `NO` training recipe disclosed (`sustain_0006` checkpoint) AND Terminal-Bench run **unpacked at 16-bit on vLLM** while claiming packed-kernel parity from only 2 prompts.
     - **Surprise B:** Why `MuSR` dropped to `83%` (`65.5`) while `Underdog Tool Bench` retained `99%` (`91.0` vs `92.0`) — multi-step logical chain fragility vs shallow schema/tool-call routing under ternary quantization + `4-bit K/V` protection.
     - Explicitly label each layer **T1 (prototype/bug/pipeline split)**, **T2 (basis/metric/representation swap)**, **T3 (dual/quotient/inversion flip)**, **T4 (true-bedrock certificate OR `FALSE_BEDROCK_SUSPECT` + open boundary)**.
   - **Concrete Actionable Engineering Transfers (ranked by EV/cost):**
     1. **For Apple Silicon M1 Max (`orda-aska` / `Moissanite-Labs/kernels#52`):** Exact Metal FP16 bit-slip + `5-trits/byte` + `512x512` FWHT diagonal rotation benchmark proposal (including the packed-vs-unpacked parity gate Loyal omitted!).
     2. **For our RTX 3080 / `SphereMap-v2` / `SiliQuant` / `Spark-X2.6-4B` & `Nemotron-3.5-8B`:** Exact analysis of whether `8x2-bit` sub-block multiplicative gain LUT (`+0.125 bpw`) + `W_eff = W_q + B @ A` low-rank residual improves PTQ **without** private QAT, OR whether the gain requires QAT (state a falsifiable Stage-1 kill gate!).
3. **`FINDINGS_WHY_PEEL.md`** (`<=20` lines): ultra-compact summary with exact numbers, `3x R4` SHA-256, T1–T4 verdict, and top-2 immediately testable experiments.

Do NOT modify any git repo or push anything. Keep output clean, zero `/home/` paths in deliverables, zero internal IDs outside local scratch references.
