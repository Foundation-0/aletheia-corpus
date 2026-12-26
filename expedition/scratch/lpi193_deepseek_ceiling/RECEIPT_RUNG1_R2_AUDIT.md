Audit complete. All 8 files read in full; line numbers pinned via targeted probes (shell access was denied, so no build/run was possible — this is a static audit).

---

# Audit Report: `vpvnp-3cnf-hc-projection-bss-wall`

**Scope note:** Static, read-only audit. I could not run `lake build` or the Python script (shell denied); theorem-count and axiom-use figures in the README are internally consistent (68+14+28+12+15 = 137; 52+36+23+26 = 137) but not independently re-verified.

**What is proved is mathematically sound (verified by close reading):**
- `splitCNF_eval_lift` (Bounded3CNF.lean:962-976) is a genuine equality; implication-cycle clauses correctly evaluate true under lifted assignments; `splitCNF_eval_copyConstant` is honestly restricted to copy-constant assignments.
- `isHamCycle_eq_true_iff`, K3/K4 exact cycle polynomials: edge enumeration and the six K4 cycles check out by hand.
- Char-2: `neg_eq_self_of_char2` proof valid; `perm2/det2`, `perm3/det3` signs correct; `Int` witnesses (2≠0, 6≠0) give non-vacuity at n=2,3.
- BSS wall: `frontier_preservation` / `no_local_transport_above_four_thirds` proofs check out; the `Nat` subtraction `3*P - 4*Q` is guarded by `hgt : 4*Q < 3*P` with `omega` side conditions — no truncation pitfall. Constants (1/1600², its third, 4/3>1) are elementary and correctly stated.

**Formal hygiene: clean.** Zero `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`implemented_by` in all files (read in full). Only proof-producing `decide`/`omega`/`grind`. Python verifier uses `require`→`RuntimeError`, no bare `assert` (safe under `-O`), exact `int`/`Fraction` only.

**README faithfulness: honest.** It explicitly disclaims the CNF→HC reduction, the unproved splitting converse, and any `VP≠VNP`/`P≠NP` claim. No overclaiming found.

**Blockers — the commissioned audit subject is absent (vacuous vs. its namesake):**
1. `VPVNP/HamiltonianProjection.lean:9` — "No reduction from CNF formulas to Hamiltonian cycles is formalized here." The bidirectional 3-CNF→directed-HC p-projection does not exist: no clause gadgets, no variable gadgets, no graph construction, hence **no reverse direction (cycle-to-assignment soundness) anywhere** in the package.
2. `VPVNP/Bounded3CNF.lean:18-20` and `:982-985` — the only projection-adjacent converse (copy-constancy of satisfying assignments; `weightedPoly` preservation under `splitCNF`) is explicitly "not proved here"/"not formalized in this package"; checked only empirically on 4 finite formulas (`scripts/verify_vpvnp_bss.py:332-373`, copy-constant check at `:363-365`).
3. `VPVNP/Char2Preservation.lean:225-234` — `perm = det` proved only for explicit 2×2/3×3 polynomials; **no cycle-cover identity connects perm/det to `hcPolyOn`** or to any HC projection.
4. `scripts/verify_vpvnp_bss.py:441` — the "CNF→HC" check builds the graph as the union of the very cycles (`cyc_a`, `cyc_b`) it then evaluates at `:450`: a circular self-check, not independent ground truth for a reduction.

**Conclusion:** Everything actually formalized is sound and the README is faithful, but the package is vacuous with respect to its namesake deliverable (directory `...3cnf-hc-projection`, lakefile `vpvnp-projection`): the bidirectional projection, its reverse direction, and the char-2↔HC connection the audit was commissioned to verify are entirely absent from the Lean development.

VERDICT=FAIL — blockers: VPVNP/HamiltonianProjection.lean:9 (no CNF→HC reduction, no reverse direction); VPVNP/Bounded3CNF.lean:18-20,982-985 (splitting converse unproved in Lean); VPVNP/Char2Preservation.lean:225-234 (perm=det not connected to any cycle-cover/HC identity); scripts/verify_vpvnp_bss.py:441,450 (circular CNF→HC self-check)
