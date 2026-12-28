You are conducting an independent, blinded adversarial audit of a unified CUDA/Metal kernel deliverable with C++17 reference implementations, adversarial tamper tests, and Lean 4.37.1 proofs.

### Target Deliverable (READ-ONLY — do NOT modify the source tree!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/deliverable`

### Rules
- Copy the deliverable into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/local47_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT run GPU execution (compile-only CUDA check via `nvcc` is fine).
- Keep all commands bounded; clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/local47_audit/` (`chmod -R u+w` first) before finishing.
- Write your concise, brutally honest verdict (`<=45` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/AUDIT_FLASH_LOCAL47_VERDICT.md`

### Mandatory 7-Gate Adversarial Checklist
1. **Manifest & File Integrity:** Verify `sha256sum -c SHA256SUMS` (`44/44 OK`? exact file count, zero unlisted files, zero `__pycache__`/`.o`/ELF binaries). Run a **case-insensitive** leak scan across all files for: `sprint_dec|local4[0-9]|local5[0-9]|lpi-|exp-q|sop-|cs-|track s|/home/|\.html|co-authored-by`. Note any match with exact file:line!
2. **Clean Rebuild & Exact Numerical Replay:** Run `reproduce.sh` (with `CUDA_VISIBLE_DEVICES=""`) in the isolated copy. Verify C++17 optimized + ASan/UBSan builds pass, projection error bounds, signed-attention error bounds, 32-bank conflict counts, and `nvcc` SM 86 & SM 90 compile-only checks exit 0. Also check Python scripts under `-I -B`, `-I -O -B`, and `-I -B -W error` (R4 parity!).
3. **Adversarial Tamper & Negative Tests:** Inspect test code for **zero bare `assert`** statements and verify malformed packets / bit flips / invalid inputs / proof mutations genuinely fail with non-zero exit / explicit exceptions. Also run at least one independent mutation check yourself (e.g. corrupt a single byte in a packet or C++ constant and confirm failure!).
4. **Lean 4.37.1 Fresh Replay & Axiom Audit:** Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Certified` (or exact module name(s)) in the isolated copy. Confirm toolchain `v4.37.1`, `Init`-only (zero Mathlib), `0 sorry`, `0 axiom`, exact theorem count (`43`), and `#print axioms` shows only standard kernel axioms (`propext`/`Classical.choice`/`Quot.sound` or none).
5. **Mathematical & Claims Honesty (Law 4):** Check that README / docs honestly disclose what ran vs what did NOT run (e.g. CPU/compile-only vs real RTX/Metal hardware timing still pending, no model weights downloaded, synthetic/fixture parity scope). Flag any overstated claim!
6. **Prose & Privacy Gate (`apros`):** Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" <file> --dupes --strict` on EVERY `.md` file in the deliverable. Require `0` failures and `0` warnings.
7. **Ship-Readiness & CodeQL Pre-Check:** Scan all `.hpp`/`.cpp`/`.cu` files for potential `cpp/int-overflow` static-analysis hazards (e.g., `int * int` implicitly widened to `size_t` / `std::size_t` in vector allocations or buffer indexing!) so our downstream PR passes CodeQL on the first run! Report exact file:line of any hazard or confirm clean.

End with `## OVERALL VERDICT: PASS (7/7)` or `## OVERALL VERDICT: FAIL (<N>/7)` listing exact blockers.
