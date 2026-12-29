# Independent Blinded Verification Audit: `OreStrong` (`arXiv:2612.15484` Conjecture 1.1 Study)

## Role & Strict Blinded Independence
You are an independent adversarial verifier conducting a 7-gate audit of a Lean 4.37.1 (`Init`-only) pure-mathematics study located at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/deliverable/`

Do NOT edit anything inside `deliverable/`. Work in an isolated snapshot under `$HOME/.cache/aletheia-snaps/orestrong_audit/` and delete that snapshot completely (`chmod -R u+w` then `rm -rf` + `rmdir`) before finishing.

## 7 Mandatory Verification Gates
1. **Gate 1 — Integrity, Provenance & Hygiene Scan:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` (confirm exact file count and 100% `OK`, and confirm no unlisted stray files or `.lake/` directory exist inside `deliverable/`).
   - Scan all source/docs in `deliverable/` for forbidden tokens: `sorry`, `admit`, `axiom `, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `Classical`, `Mathlib`, `[REDACTED_SECRET:unix_home_path]`, `aletheia`, internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `Co-Authored-By`), and non-empty `packages` in `lakefile.toml`/`lakefile.lean`/`lake-manifest.json`.
2. **Gate 2 — Cold Isolated Build, Axiom Audit & Fresh Kernel Verification:**
   - Copy `deliverable/` into `$HOME/.cache/aletheia-snaps/orestrong_audit/check/`.
   - Confirm Lean toolchain is `4.37.1` (`lean --version`) and `lake-manifest.json` has zero external packages (`"packages": []`).
   - Run each of the following three checks inside the isolated copy, wrapped with the host guard Lean pool (retry calmly if exit code 2 indicates transient heavy/lean pool contention):
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake build --wfail
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake env lean AxiomAudit.lean
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake env "$HOME/.local/bin/leanchecker" --fresh OreStrong
     ```
   - Verify EVERY check exits with RC=0, and confirm from `AxiomAudit.lean` output AND from inspecting `AxiomAudit.lean` itself that ONLY `[propext, Quot.sound]` (zero `Classical.choice`, zero `Lean.ofReduceBool`) are used across ALL main theorems (specifically verify `L_exact`, `noncomplete_extremal_all_theta`, `strong_coloring_pullback`, `IsCover.oreBound`, `IsCover.oreBound_of_connected`, `oreBound_needs_surj`, `summary`, `summary_universal`).
3. **Gate 3 — Adversarial Definition & Anti-Vacuity Audit (CRITICAL):**
   - Read every `.lean` module in `deliverable/` (`Basic.lean`, `Pigeon.lean`, `Graphs.lean`, `Complete.lean`, `Extremal.lean`, `Adjacency.lean`, `Cover.lean`, `Blowup.lean`, `Universal.lean`, `Summary.lean`, `AxiomAudit.lean`).
   - Check carefully for ANY subtle encoding loophole, vacuity, or mismatch with standard graph theory:
     - Does `StrongColorable` faithfully capture strong edge-coloring (adjacent edges AND edges joined by an edge receive distinct colors)?
     - Does `ore` faithfully capture $\theta(G) = \max_{uv \in E(G)} (d(u) + d(v))$?
     - Does `Connected` faithfully force a single connected component on `IsVertex G`?
     - Does `IsCompleteBipartite` quantify over all 2-colorings (so `¬ IsCompleteBipartite (L a b c d)` genuinely rules out $L(a,b,c,d)$ being isomorphic to any $K_{p,q}$)?
     - Does `IsCover` faithfully capture a local-isomorphism graph covering map?
     - Does `oreBound_needs_surj` genuinely witness a simple finite graph covering where `OreBound H` holds and `¬ OreBound G` holds (e.g., $C_5 \to C_5 \sqcup K_{1,4}$)?
     - Does `noncomplete_extremal_all_theta` genuinely instantiate `a, b, c, d ≥ 1` for EVERY `θ ≥ 4` (check boundary cases `θ = 4, 5, 6, 7` explicitly!)?
4. **Gate 4 — Independent Zero-Shared-Code Python Oracle Cross-Check:**
   - Write a tiny independent Python script (`PYTHONDONTWRITEBYTECODE=1`) inside `$HOME/.cache/aletheia-snaps/orestrong_audit/` that constructs $L(a,b,c,d)$ ($C_8$ blow-up with weights $(a,b,c,d,a,b,c,d)$) from scratch and checks for `θ = 4..12` (and multiple asymmetric `(a,b,c,d)`):
     - vertex count `2(a+b+c+d)`, edge count `2(a+c)(b+d)`, simplicity, bipartiteness, connectedness, NOT complete bipartite, exact Ore-degree `a+b+c+d` on EVERY edge,
     - exact strong chromatic index `(a+c)(b+d)` (explicit valid strong coloring AND proof/check that no 3 edges are pairwise strongly independent -> max color class size <= 2 -> `χ'_s >= |E|/2 = (a+c)(b+d)`),
     - independent check of the counterexample $C_5 \to C_5 \sqcup K_{1,4}$ (`θ(H)=5, χ'_s(H)=5 ≤ 6` vs `θ(G)=4, χ'_s(G)=5 > 4`).
   - Also check any computational verification artifacts inside `deliverable/` (if `n ≤ 15` search script/results are included or cited in `README.md`, audit their exact numbers against source files in `../work/`).
5. **Gate 5 — Claim-by-Claim Reconciliation & Law-4 Scope Honesty:**
   - Check EVERY numerical claim, theorem name, constant/theorem count, and scope statement in `deliverable/README.md` against the actual files and build output.
   - Verify `README.md` explicitly and honestly states that Conjecture 1.1 of `arXiv:2612.15484` remains OPEN (zero overclaim!).
6. **Gate 6 — External Writing Quality (`apros --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (and any other markdown docs in `deliverable/`). Confirm `0 failure(s), 0 warning(s)`.
7. **Gate 7 — Clean Teardown & Post-Audit Integrity:**
   - Delete `$HOME/.cache/aletheia-snaps/orestrong_audit/` completely (`chmod -R u+w` + `rm -rf`).
   - Re-run `sha256sum -c SHA256SUMS` inside `deliverable/` to confirm `deliverable/` was not mutated in any way.

## Output
Write a concise, evidence-backed audit report (<= 80 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_n2_frontier/BLINDED_AUDIT_ORESTRONG_UNIVERSAL.md`
Include a 7-row Gate table, explicit anti-vacuity verdict on every core Lean definition, independent Python oracle check results, any minor issues/notes (even if PASS), and a clear top-line `VERDICT: PASS` or `VERDICT: FAIL`.
