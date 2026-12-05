# Brief: Exact-Operator Transfer from `ahrazzle/soko` (Portal 474) — Pure-`Init` Lean `4.36.0` Proofs + `-20%` Ternary `Packed24` LUT Probe (`$0`)

## Objective
Operationalize the #1 and #2 exact-operator transfers uncovered in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOKO_PORTAL_EXCAVATION.md` (`ahrazzle/soko`, `main @ 0e3b454d64`) under Laws 2–5 and SOP-22:
Stage everything cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/` (do NOT mutate `ahrazzle/soko` or `Moissanite-Labs/sili-vertical` or `Foundation-0/aletheia-frontier-specs` directly before blinded audit!).

## Exact Deliverables
1. **Pure-`Init` Lean `4.36.0` Formal Proofs (`[]` Zero Axioms, `0` Mathlib, `0` `sorry`, `leanchecker RC=0`):**
   Stage under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/lean4/` (`lakefile.toml` with `0` external packages, `VerifyAxioms.lean` verifying `[]` axioms on EVERY theorem!):
   - **Theorem Family A (`Packed24` Ternary 5-Trit/Byte Bijection & `-20%` Density Theorem):**
     - Define exact base-3 encoding `pack5 : Trit -> Trit -> Trit -> Trit -> Trit -> Fin 243` (fitting in `UInt8`, `243 <= 256` with `13` unused sentinel codes `243..255`!) and exact `unpack5 : Fin 243 -> Trit × Trit × Trit × Trit × Trit`.
     - Prove **full bijectivity** (`unpack5 (pack5 t0 t1 t2 t3 t4) = (t0, t1, t2, t3, t4)` AND `pack5 ... (unpack5 b) = b` for ALL `t_i : Trit` and ALL `b : Fin 243`)!
     - Prove exact **bit-width dominance** over 2-bit/trit packing: `8` bits per `5` trits (`1.60` bits/trit) vs `10` bits per `5` trits (`2.00` bits/trit) = exact `1/5` (`-20%`) byte reduction for every block of `5k` ternary weights (and exact `<= 4` byte-padding bound for arbitrary length `N`)!
     - Prove **sentinel-code disjointness**: invalid byte values `b >= 243` are strictly disjoint from valid packed payloads (`fail-closed` corrupt-stream detection, `13/256` free out-of-band sentinel tags for zero-run / block-header markers!).
   - **Theorem Family B (`soko` Flow-Cut & Conservation Soundness — First In-Repo Formal Proofs for `ahrazzle/soko`):**
     - Read the exact definitions of `BedrockConserved` and Picard–Queyranne `sink_minimal` cut from `scratch/SOKO_PORTAL_EXCAVATION.md` (and read-only `ahrazzle/soko` source if cloned locally, or clean snapshot deleted before exit!).
     - Prove **general parametric soundness**:
       1. Every `s-t` cut capacity upper-bounds maximum flow (`weak duality` over exact integer flow tables on arbitrary finite graphs/capacities) and equality certifies optimality (`zero residual augmenting path -> max flow = min cut`).
       2. Conservation invariant soundness: if a nonnegative integer potential / token count `Phi(s)` is conserved or non-increasing across every legal transition `s -> s'` (`Phi(s') <= Phi(s)`), any target state `t` with `Phi(t) > Phi(s_0)` is **provably unreachable** in any finite path (`induction` on path length — general parametric theorem!).
       3. Picard–Queyranne `sink_minimal` cut closure: the intersection/union lattice property of minimum `s-t` cuts guarantees a unique sink-minimal minimum cut!
2. **Stage-1 Exact-$\mathbb{Q}$ & C11 Ternary `Packed24` LUT Kernel Probe (`SiliQuant` / `sili-vertical` Transfer):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/verify_packed24_ternary.py` (exact-$\mathbb{Q}$ / `int` only, `0` float/Div/Pow/assert, `5x -I -B` bit-exact, real R5 negative controls: sentinel byte `243..255` rejection, corrupted LUT entry, wrong scale, non-ternary weight `{2}` rejection!) verifying:
     - Exact bit-for-bit dot-product equivalence between naive `{-1, 0, +1}` GEMV and **5-trit/byte `Packed24` 243-entry LUT GEMV** across random ternary weight matrices (e.g., `1.58-bit` BitNet / `SiliQuant` ternary layers) with exact **`-20.0%` (`4/5`) weight-memory reduction** vs 2-bit packing!
   - Write a small standalone C11 AVX2/scalar `Packed24` ternary LUT micro-kernel `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/soko_packed24_transfer/packed24_lut.c` compiled with `-O3 -Wall -Wextra -Werror` AND **`-fsanitize=address,undefined -fno-sanitize-recover=all` (`ASan+UBSan PASS`, `0` stderr, delete binary before exit so `ELF=0`!)** benchmarking exact throughput & verifying bit-exact parity against scalar reference!

## Mandatory Verification (`$0`, `ELF=0`, `PYCACHE=0`, `0` Leaks)
- Lean `4.36.0`: `lake build` (`RC=0`, `0` warnings), `VerifyAxioms.lean` outputs `[]` (ZERO axioms!) on EVERY theorem, live `leanchecker` (`RC=0`), `0` `sorry`/`unsafe`/`opaque`/`import Lean*`.
- Python: `5x -I -B` bit-exact SHA-256, `-O` & `-W error` PASS, real R5 negative controls PASS.
- C11: `-fsanitize=address,undefined -fno-sanitize-recover=all` `PASS` (`0` stderr), then **remove compiled binary** before exit (`ELF=0`!).
- Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on scripts, Lean files, and receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOKO_PACKED24_TRANSFER_RECEIPT.md`.
- In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (Lean theorem count + `[]` + `leanchecker RC=0`, exact `Packed24` `-20%` & C11 throughput/ASan result, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
