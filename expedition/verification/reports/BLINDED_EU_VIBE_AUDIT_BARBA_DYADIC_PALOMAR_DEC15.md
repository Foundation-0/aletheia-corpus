# Blinded External Read-Only Sharpness & Hygiene Audit — `Foundation-0/barba-dyadic`

- **Date (UTC):** `2026-12-15`
- **Mission:** `EXP-PALOMAR-SUB2-BARBA-DYADIC-1` (`PQ-03` Tier-1 Zero-Bridge Pilot)
- **Reviewer Engine (recorded in report only; omitted from blinded prompt):** EU `vibe` CLI (`mistral-large-4-0`, `--thinking low`, `--read-only`, `timeout=360s`, `rc=0`, `elapsed=186.6s`)
- **Snapshot Scope:** Read-only snapshot (`chmod -R a-w`, excluding `.lake/` and `.git/`) of `Foundation-0/barba-dyadic` (`40` text files, `26` Lean `v4.36.0` `module` files)
- **Verdict:** **`PASS_WITH_MINOR_NOTES`** (`0` blocking issues, `3` non-blocking polish items)

---

## Independent Reviewer Findings (Verbatim Extract)

### 1. Statement Sharpness & Zero Vacuity — clean

All 17 theorems in `Challenge.lean` (lines 107–212) inspected binder-by-binder:

- **No vacuous or over-strong hypotheses.** `upper` (l.107) needs only `8 ≤ n`, `4 ∣ n`, `Realizes n m`; `completion`/`rigidity`/`unique_completion` (l.113/120/135) take exactly the extremal-frame hypothesis `IsPackedFrame (n+1) n X`, which is satisfiable (e.g. `n = 12`). `necessary_square` (l.145) uses `Realizes n (n+1)` non-vacuously. No unused binders found; `unique_completion`'s `hu` is load-bearing.
- **`unique_completion` (l.135–143)** is a genuine `↔`: `IsBarbaMatrix n (u·X) e` iff `(u, e) = (s₁·rowSwitch, s₂·rowParity)` on `i < n+1` for two *independent* signs `s₁, s₂` — exact two-global-sign uniqueness, as claimed.
- **Sharpness is genuine.** `sharp_four` (l.170) gives `M(4) = 8`, violating both `M(n) ≤ n+1` (would force `≤ 5`) and `M(2^t) = 2^t` at `t = 2` (would force `4`); `boundary_obstruction` (l.175) additionally exhibits a `5×4` packed frame with *no* row-switched completion despite `HasBarba 4` — so both thresholds `n ≥ 8` and `t ≥ 3` are tight, and completion itself fails at `n = 4`.
- **Edge cases:** `boundaryMatrix` (l.101–103) is a total `Nat → Nat → Int` by fall-through `| _, _ => 1`. `design_realizes` (l.184) at `q = 0` yields `Realizes 0 1` (trivially true, harmless); the `Sharp` conclusion is properly guarded by `2 ≤ q`. `m = 0`/`n = 0` make row conditions vacuous in the harmless direction. Out-of-range indices on `Nat → Nat → Int` are excluded by the `i < m`, `j < n` guards everywhere.
- Minor prose note only: the `IsPackedFrame` docstring (l.55–56) says "pairwise distinct row inner products in {-2,…,2}" — the def only enforces `dot² ≤ 4`; the parenthetical equivalence is exact, the word "distinct" is loose.

### 2. Definition Trust Gap — clean

- `Challenge.lean`: zero `import` lines, `module`-only, 216 lines (≤300), 11,077 bytes (≤32 KiB), all 17 theorems `:= by sorry`, no `set_option`/`axiom`. Verified mechanically: first 104 lines are **byte-identical** to `BarbaDyadic/Defs.lean` (whose `end BarbaDyadic` is at line 105); everything after is `theorem` declarations only.
- `BarbaDyadic/Bridge.lean`: the `Nat`-indexed ↔ list-enumerated translation is sound. `rangeList` has proved length/membership/bijection lemmas (`rangeList_length`, `mem_rangeList_of_lt`, `lt_of_mem_rangeList`, l.30–57); the reverse direction's `optLookup` defaults to `1` out-of-range, but all uses are guarded by `i < length` via `hr.symm ▸ hi`, so no semantic mismatch. `realizes_iff`, `sharp_iff`, `hasBarba_iff` (l.140–215) give exact equivalences.

### 3. Prose-vs-Type Precision — clean, two drift notes

- README/yaml counts match the code: 17 theorems, 216 lines, witnesses `n ∈ {12, 24, 112, 264, 760}` ↔ `q ∈ {2, 3, 7, 11, 19}`; `verify.py` enumerates exactly 16 primes `q ≡ 3 (mod 4) ≤ 127`; `rigidity_tests.py` uses 14 LP widths (`8…1984`), the `n = 4` census tally `{(…,False): 48, (…,True): 8}` = 56 codes / 48 unswitchable, and the `n = 8` census vector `[1, 91, …, 0]` matches README verbatim.
- All four unformalised bridges (code dictionary, Barba's real determinant bound, Krawtchouk LP, extended Paley replay) have explicit scope boundaries in both `README.md` ("What Is Formalised vs. What Sits Outside Lean") and `formalization.yaml` `status.scope`/`fidelity.divergences`. Priority disclaimer present (`formalization.yaml` `sources[0].note`).
- Drift notes (non-blocking): README hardcodes "530 declarations", "389" mutations, "2,909,868" pairs; `scripts/check.sh` computes these dynamically, so the prose numbers are unenforced and could drift from a future build.

### 4. Axiom & Kernel Discipline — clean

- `comparator.json` `permitted_axioms: []` aligns with `formalization.yaml` (`axioms: []`, `sorry_count: 0`) and the zero-axiom prose.
- `scripts/check.sh` stage 3 (l.139–193) performs genuine kernel comparison: `ciC.type != ciS.type` and `ciC.levelParams != ciS.levelParams` via `Lean.Expr` equality across all 17 comparator theorems plus transitive `BarbaDyadic.*` dependencies (also checking `value?`); no regex shortcuts, no hardcoded counts. Stage 4 (l.196–228) audits **every** local declaration under `BarbaDyadic.`/`BarbaFrame.`/`CoreInit.`/`BarbaDyadicBridge.` with `collectAxioms`, requiring literal `[]`.

### 5. Metadata & Prior-Art Honesty — clean, one flag

- `formalization.yaml` is v0.4-schema, human-only authorship ("Ahraz Arifuddin"), `review.status: "self-assessed"`, arXiv `math.CO`. References are accurate: Barba 1933 (`Giorn. Mat. Battaglini` 71, 70–86), Sylvester 1867 (`Phil. Mag.` (4) 34, 461–475), Best–Brouwer–MacWilliams–Odlyzko–Sloane 1978 (`IEEE IT` 24(1), 81–93, DOI `10.1109/TIT.1978.1055827`), Brouwer 1983 (MC Report `ZW 202/83`).
- Flag (minor): MSC list includes `68V20` (reviewer questioned whether `68V` exists in MSC2020).

### 6. Repository & Verification Hygiene — clean

- No bare `assert`, no `random`/seed anywhere in `verification/verify.py` or `verification/rigidity_tests.py` (both use `require`/`need` raising exceptions); no host paths or internal IDs; the only hash-like string is the intentional provenance link to `Foundation-0/ground0` at a pinned commit in `README.md:95` and `formalization.yaml` `related_formalizations`. `set_option` appears only in `check.sh`'s own enforcement lines and in disclosure prose — none in `Challenge.lean`/`Solution.lean`, and the scoped allowlist (`genInjectivity`/`genSizeOf`/`maxHeartbeats … in`) is enforced at `check.sh:73–75`.

---

## Disposition of Polish Notes

| # | Item | Disposition | Action Taken |
|---|---|---|---|
| 1 | `IsPackedFrame` docstring ("pairwise distinct row inner products") | **ACCEPTED & FIXED** | Reworded identically in `Challenge.lean:54-55` and `BarbaDyadic/Defs.lean:54-55` to `"inner products of distinct rows in {-2, -1, 0, 1, 2} (equivalently ⟨X i, X k⟩² ≤ 4 for i ≠ k)"`. |
| 2 | `README.md` dynamic counts (`530 declarations`, `389` mutations, `2,909,868` pairs) | **ACCEPTED & CLARIFIED** | Qualified declaration count in `README.md:26` as `(530 local declarations checked on Lean v4.36.0)`; `389` mutations and `2,909,868` explicit pairs are deterministic invariants of the committed `verification/certificate.json` verified on every run. |
| 3 | MSC2020 code `68V20` | **VERIFIED FALSE POSITIVE — KEPT** | Confirmed against MSC2020 and `palomar-registry.org`: `68V` (*Computer science support for mathematical research and practice*) was newly introduced in MSC2020 (absent in MSC2010), and `68V20` is *Formalization of mathematics in connection with theorem provers*. Retained verbatim. |
