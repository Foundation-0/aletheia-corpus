# Independent Read-Only Re-Audit: Complete Multipartite Generic $d$-Rigidity ($2 \le d \le 16$)

You are conducting a strict, independent, read-only re-audit of a revised mathematical manuscript (`MANUSCRIPT.md`) and exact-arithmetic verification package in the current working directory.

An earlier independent audit confirmed Theorems 1–3, all `1,110/1,110` rigid bases, all `1,015` exception deficits, exhaustive windows $d \le 14$, and headline ranks (`184/185`, `389/390`, `439/440`, `487/488`), but returned `PASS_WITH_FIXES` due to 7 blockers and 5 warnings:
1. **Blocker 1:** Theorem 4 field quantifier over subfields $F \subseteq \mathbb{R}$.
2. **Blocker 2:** Two- and three-direction wedge span statements (`\Lambda_A \otimes \Lambda_B` and `K_{10,6,4}` / 9-graph Split table).
3. **Blocker 3:** Split-Q gap identity under truncated binomial $D(x) = \binom{x}{2}_+$ (e.g., `K_{18,11,8,2}`).
4. **Blocker 4:** Missing reduced / singleton-stripping hypotheses in Theorem 2 (`n_i \le m`) and first failure dimensions (`d=14` with singletons vs `d=15` reduced).
5. **Blocker 5:** Verifier previously accepted malformed negative-index certificates.
6. **Blocker 6:** Verifier previously accepted incomplete 4-part wedge span claims.
7. **Blocker 7:** `R4_PARITY.json` source hashes had to match the files on disk (`run_r4.py --check`).
8. **Warnings 1–5:** Truncated binomial notation, Lemma E stopping/pruning (`find_bases`), non-tautological checks, mutation coverage (`151/151`), and exact documentation.

## Your Re-Audit Scope (Read-Only; Do Not Modify Any Files)
1. **Mathematical Verification (`MANUSCRIPT.md`):**
   - Check Blockers 1–4 and Warnings 1–2 rigorously in `MANUSCRIPT.md` (Theorem 4 field quantifier & $\mathbb{Q}$ counterexample, 2/3-direction wedge spans, Proposition 5 truncated Split-Q gap identity, reduced/singleton hypotheses for $d=14$ vs $d=15,16$, Lemma E stopping/pruning).
2. **Independent Execution & Adversarial Verification (stdout/tmp only, zero writes in CWD):**
   - Run `sha256sum -c SHA256SUMS.txt` and `python3 -I -B run_r4.py --check`.
   - Independently execute `verify_mprig.py` in `-I -B`, `-I -O -B`, and `-I -B -W error` modes and confirm byte-identical stdout matching `verify_mprig.out.txt` and `R4_PARITY.json` (`14,907` checks, `0` failures, `0` stderr, `0` floats, `0` bare `assert`s).
   - Replay the earlier adversarial attacks (negative-index certificates, incomplete 4-part wedge span) PLUS at least 5 fresh adversarial mutations via stdin/temp copy outside CWD to test whether `verify_mprig.py` fails closed!
   - Spot-check `mutate_mprig.py` (`151/151` killed) and `classify_mprig.py` vs `MPRIG_DATA.json`.

## Required Output Format
End with a clear verdict line:
- `**VERDICT: PASS**` — if ALL 7 blockers and 5 warnings are rigorously resolved and fail-closed with zero remaining blockers, OR
- `**VERDICT: PASS_WITH_FIXES**` / `**VERDICT: FAIL**` — listing every remaining blocker with exact file/line evidence.
