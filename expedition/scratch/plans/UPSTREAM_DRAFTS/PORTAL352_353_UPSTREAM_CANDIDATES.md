# Staged Upstream Candidates — Portals 352 & 353 (`SOP-23`, DISK ONLY — NEVER POSTED)

- **Status:** STAGED ON DISK ONLY (`0` issues/PRs posted upstream).
- **Public Verification:** Both repos verified `private: false`, `Apache-2.0` (`2026-12-02` UTC).
- **Hygiene:** Zero internal tracking IDs, zero raw host paths, zero secrets.

---

## Portal 352 — `AxiomMath/LeanEval-solutions`

**Staged candidates:** **None.**
Independent static audit of `HEAD` (`0d9be0a3aaad5d3c5479e7ea883224f9e040e07c`) verified `0` real code `sorry` occurrences outside the `16` intentional `Challenge/*/{Clean,Fast}.lean` benchmark stubs (`46/46` non-Challenge search hits are comment-only), `0` `native_decide` calls (`4/4` hits are doc comments explicitly prohibiting `native_decide`), `0` custom `axiom` declarations, and `0` `implemented_by`/`ofReduceBool`/`trustCompiler` escapes.

---

## Portal 353 — `0thernes/erdos-142-atlas` (`HEAD` `a740261f4749ca3ad85f6b8181aa8536285c6fd6`)

All 4 candidates below were verified live against `HEAD` using Python 3.12+ and Lean `v4.35.0`.

### Candidate 1 (Bug, Live-Reproduced): Relative `--table` Path Silently Skips `check_manifest` in `replay-2026-12-01/verify.py`
- **File:** `grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py:11,113-118`
- **Defect:** Line 11 defines `HERE = Path(__file__).resolve().parent` (absolute), while line 116 checks `if args.table == HERE / "cases.tsv": check_manifest(...)`. Invoking the script with a relative path pointing to the exact same committed file (`python3 -B grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py --table grok-dossier/lab/verified_sat/replay-2026-12-01/cases.tsv`) evaluates `args.table == HERE / "cases.tsv"` to `False` and **silently bypasses `run.json` manifest verification**.
- **Live Reproduction:** Corrupting `run.json["cases_tsv_sha256"]` to `"0"*64` in an isolated copy yields `rc=1` (`ValueError: Published cases_tsv_sha256 differs...`) with no `--table` flag, but `rc=0` when passing `--table verified_sat/replay-2026-12-01/cases.tsv`.
- **Minimal Fix:**
  ```python
  if args.table.resolve() == (HERE / "cases.tsv").resolve():
  ```

### Candidate 2 (Hardening): Missing `cnf_sha256_match`/`drup_sha256_match` and Strict `type(...) is int` Checks in `replay-2026-12-01/verify.py`
- **File:** `grok-dossier/lab/verified_sat/replay-2026-12-01/verify.py:23-27,76-93`
- **Defect:**
  1. Unlike `grok-dossier/lab/verified_sat/lrat_replay.py` (which enforces `row.get("cnf_sha256_match") is True` and `row.get("drup_sha256_match") is True`), `verify.py` line 90 only checks `prior["cake_lpr"]` and `prior["drat_trim"]`, never verifying `prior.get("cnf_sha256_match") is True` or `prior.get("drup_sha256_match") is True`.
  2. `check_witness` checks `type(x) is not int` on elements of `witness`, but does not reject JSON booleans (`isinstance(True, int)`) on `row["N"]`, `row["claimed_r"]`, `prior["claimed_r"]`, `prior["threshold"]`, or `prior["lrat_bytes"]`.
- **Minimal Fix:** Enforce `prior.get("cnf_sha256_match") is True and prior.get("drup_sha256_match") is True` and `type(v) is int` on all integer receipt fields (matching `lrat_replay.py`).

### Candidate 3 (Formalization Strengthening, Live-Verified in Lean 4.35.0): Bridge Theorem `g2_sat_iff_le_r` Connecting `G2SequentialCounter.g2_model_iff` to `Erdos142Patched.r k n`
- **File:** `lean/G2SequentialCounter.lean` (importing `IntervalMaximum`)
- **Gap:** `G2SequentialCounter.g2_model_iff` proves equivalence for a fixed bit-vector `bits : Nat → Bool`, stopping one step short of the extremal characterization `(∃ bits aux, ...) ↔ t ≤ Erdos142Patched.r k n`.
- **Live-Verified Pure-`Init` Patch (`Lean v4.35.0`, `0` `sorry`, axioms `[propext, Classical.choice, Quot.sound]`):**
  ```lean
  theorem selected_nodup (bits : Nat → Bool) (n : Nat) : (selected bits n).Nodup :=
    List.Pairwise.filter _ List.nodup_range

  theorem selected_lt (bits : Nat → Bool) (n : Nat) : ∀ x ∈ selected bits n, x < n :=
    fun _ hx => List.mem_range.mp (List.mem_filter.mp hx).1

  theorem g2_sat_iff_le_r {k n t : Nat} (hk : 2 ≤ k) (ht : 1 ≤ t) (hn : t ≤ n) :
      (∃ bits aux, Erdos142Sat.satisfies (selected bits n) (Erdos142Sat.rows k n) ∧
        satisfies bits aux (clauses n t)) ↔ t ≤ Erdos142Patched.r k n := by
    constructor
    · rintro ⟨bits, aux, hap, hcard⟩
      have ⟨hfree, hlen⟩ := (g2_model_iff bits hk ht hn).mp ⟨aux, hap, hcard⟩
      have hle := Erdos142Patched.interval_length_le_r k n (selected bits n)
        ⟨selected_nodup bits n, selected_lt bits n, hfree⟩
      omega
    · intro htr
      obtain ⟨S, ⟨hnodup, hlt, hfree⟩, hlen⟩ :=
        Erdos142Patched.interval_r_attained (by omega : 1 ≤ k) n
      let bits : Nat → Bool := fun p => match p with | 0 => false | a + 1 => S.contains a
      have hmem : ∀ x, x ∈ selected bits n ↔ x ∈ S := by
        intro x
        simp only [selected, bits, List.mem_filter, List.mem_range, List.contains_iff_mem]
        exact ⟨fun h => h.2, fun hx => ⟨hlt x hx, hx⟩⟩
      have hfree' : Erdos142Patched.APFreeList k (selected bits n) :=
        fun a d hd hall => hfree a d hd (fun i hi => (hmem _).mp (hall i hi))
      have hlen_eq : (selected bits n).length = S.length :=
        ((List.perm_ext_iff_of_nodup (selected_nodup bits n) hnodup).mpr hmem).length_eq
      have ⟨aux, hsat⟩ := (g2_model_iff bits hk ht hn).mpr ⟨hfree', by omega⟩
      exact ⟨bits, aux, hsat⟩
  ```

### Candidate 4 (Reproducibility & Coverage): `grok-dossier/lab/g1_consistency.py` Path Resolution, Base Checks & `D<=51` Coverage
- **File:** `grok-dossier/lab/g1_consistency.py`
- **Findings:**
  1. Uses bare CWD-relative paths (`open(f"bA00300{a}.txt")`, `open("g1_consistency.json", "w")`) and unclosed file handles, failing if run from the repository root (`Path(__file__).resolve().parent` fixes CWD dependence).
  2. `d.setdefault(0, 0)` does not flag a corrupted `0` row; base identities ($r_k(0)=0$, $r_k(n)=n$ for $1\le n<k$, $r_k(k)=k-1$) and $\beta_k(D)$ monotonicity ($\beta_k(D)\le \beta_k(D-1)$) are not asserted.
  3. Hardcoded `beta[3]` table covers only `D=1..13`, whereas `bA003002.txt` (`N<=211`) and `papers/suite/p1/src/06_records.md` Table 1 now give exact $\beta_3(D)$ through `D=51` (independent check confirms **51/51** sandwich checks pass for `D=1..51`, `L=3..103`).
