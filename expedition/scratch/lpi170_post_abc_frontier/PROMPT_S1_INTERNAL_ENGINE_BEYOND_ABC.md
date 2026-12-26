# S1 — Bypassing Black-Box `abc`: Triple-Exponential Tower Collapse & Direct $k$-Term / Subspace / Skolem Lift of the Internal Engine

We have already verified and improved `lsernau/abc-lean` to $\exp(2^{2^{\lfloor 23n/2\rfloor + 84}})$ in `Foundation-0/math0#199` (`studies/abc-improved/`). Now stop treating `abc` as a black box.

**Primary Sources to Inspect Locally:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (full upstream Lean sources + compiled Mathlib `v4.36.0` `.olean`s)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/` (our sharpened `studies/abc-improved/` work)

**Ambitious Two-Part Mandate (Drop Classical Blindfolds + Strict Formal Rigor):**
1. **Part A — Exact Dissection of the Triple-Exponential Tower (SOP-27 T1–T4 Peel):**
   - Trace the exact line-by-line exponent growth in `abc-lean` / `studies/abc-improved/` that forces $\exp(2^{2^{O(n)}})$ (Strassen finite-profile duality `rel_of_forall_lt` + Cantor `+1/4 mod 1` diagonal sorting + `HasFullNorm` Haar digit filtration).
   - Separate **prototype/proof-engineering bloat** (T1) from **structural necessity** (T4):
     - Can we **collapse the tower by a full exponential level** (triple-exp → double-exp, or dramatically tighten the tower exponent/base beyond `23n/2 + 84`), OR prove an exact mathematical obstruction showing precisely which step forces double/triple-exponential growth?
     - If a genuine tightening or level-collapse holds, write and verify the exact Lean 4 proof (or tight explicit arithmetic lemma) immediately!
2. **Part B — Direct Application of the Internal Engine Beyond 3-Term `abc` ($k$-Term Subspace / Vojta / S-Unit / Effective Diophantine):**
   - Classical number theory treats $a+b=c$ (`abc`), $a_1+\dots+a_k=0$ ($k$-term $S$-unit / Subspace Theorem), and linear recurrences (Skolem) as distinct heavy towers (Arakelov / Schmidt / Baker).
   - Test directly whether `HasFullNorm.inner_digitPoint_info` + finite-profile Strassen duality + Cantor diagonal rigidity lift **without going through the black-box `abc` statement** to:
     - **(i) $k$-Term Generalized $abc$ / Effective $S$-Unit Equations** ($a_1 + \dots + a_k = 0$, no vanishing subsums), OR
     - **(ii) Direct Effective Power-Sum / Pillai / Hall / Brocard–Ramanujan Rigidities** bypassing the triple-exponential `abc` wrapper!
   - **Hard Deliverable:** Formalize and kernel-verify (`lean` + `leanchecker -v` + `#print axioms`) at least ONE genuinely new Lean 4 theorem in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/InternalEngineBeyondAbc.lean` — either a new tower-sharpening / level-collapse theorem, a direct $k$-term / Subspace-style lift of the internal engine, OR a sharp minimal formal obstruction theorem isolating the exact missing axiom!

Lean v4.36.0 toolchain recipe (if compiling Lean):
  BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
  PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
  export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
  OUT="/tmp/lpi170_s1_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
  export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
  Compile via "$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean> and verify via "$LEAN_SYSROOT/bin/leanchecker" -v <Mod>.
  Clean up "$OUT" when finished. ZERO sorry/admit/axiom/native_decide/unsafe; ONLY [propext, Classical.choice, Quot.sound].

**Outputs (MUST WRITE BOTH):**
- Full report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S1_INTERNAL_ENGINE_REPORT.md`
- Compact summary (`<= 25 lines`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S1_SUMMARY.md`
- Verified Lean file (if compiled): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/InternalEngineBeyondAbc.lean`
Do NOT push or modify any git repository.
