# Independent check of the Lean proof, and a sceptical reading of the statement (2026-12-23)

*These are reports on versions of 23 December 2026. For the present version see the main README. Sections 4 to 6 (older conditional theorems) are not in this repository; some file names below refer to working files that are not here either.*

## Result

0. **The final theorem is unconditional, and two checkers that do not use Lean's kernel accept its complete proof** (run 5, section 1.3, state after build 230): `mandelbrot_locallyConnected`, in `notes-review/tests/FinalStatement.lean`, stated with Mathlib's words only and without hypotheses. The axioms are exactly `propext`, `Classical.choice`, `Quot.sound`. Items 1 to 4 and sections 1 to 5 were written before, for the conditional theorems; where they speak of a remaining hypothesis, they are about those.
1. **Two checkers that do not use Lean's kernel accept the complete proofs**, Mathlib, Tau Ceti and the ported code included, of
   `MLC.mlc₈₁`, `MLC.mlc_of_dudko_lyubich`, `MLC.mlc_iff`, `MLC.Bd.mlc_three`, `MLC.mlc₈₀`, `MLC.mlc₇₉`. The axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.
   **Run 3, on the state of build 157 (2026-12-23, section 1.1),** repeats this for `mlc₈₁`, `mlc_of_dudko_lyubich`, `mlc_iff` and adds `mlc_of_rigid`, `mlc_one_bound`, `Ck.mlc_of_thmB`, `Ck.feig_iff`, `Pc.no_interior`.
   **Run 4, on the state after build 215 (2026-12-23, section 1.2),** is about the parts of the proof of `∀ b, Wr.DLFib b`: `Ct.countGoal_53`, `Nc.al`, `Wd.growth`, `Fl.stageEx`, `Re.end_holds`, `Wd.dlfib_of_middle`, `Re.partB'_of_deliver`. It does not contain the top theorems.
2. **The statement says what it should.** `mlc_of_dudko_lyubich` can be written with Mathlib's words only (section 2.1); this version was compiled. No local instance, notation, macro or attribute changes its meaning.
3. *(Before run 5.)* **What remains assumed** is one hypothesis: [Dudko-Lyubich 2026, Theorem B] (`mlc_of_dudko_lyubich`), or the part `∀ b, Wr.DLSat b` of it (`mlc₈₁`). This is a CONDITIONAL proof of MLC. The text of the paper was not available for sections 1 to 4; section 5 compares it, and 5.5 follows its Theorem B one step back.
4. No `sorry` in compiled code. An earlier version of this report said that five ported Carleson files contain statements with `sorry`. That was wrong: all of them are inside comments (section 3).

## 1. The check of the proofs

The toolchain's `leanexport` (lean4export 3.1.0) wrote the theorems with everything they depend on into one file. The checkers read only this file.

| | run 1: `mlc_three`, `mlc₇₉`, `mlc₈₀`, `Bd.mlc_uniq` | run 2: `mlc₈₁`, `mlc_of_dudko_lyubich`, `mlc_iff`, `mlc_three`, `mlc₇₉`, `mlc₈₀` |
|---|---|---|
| export | 2.27 GB, 109 s, peak 3.9 GB | 2.29 GB, 81 s, peak 4.7 GB |
| `nanoda` 0.4.17 | "Checked 143370 declarations with no errors", 205 s, 2.4 GB | "Checked 143597 declarations with no errors", 200 s, 2.3 GB |
| `con-ron --verified` | "accepted 138736 declarations", 229 s, 4.7 GB | "accepted 138949 declarations", 415 s (1 thread), 4.6 GB |

The two totals differ because the programs count inductive types differently.

* Content of run 2: 113 929 theorems, 22 752 definitions, 2 246 inductive blocks. About 26 900 theorems, definitions and inductive blocks are ours, 2 331 from Tau Ceti, 1 658 from NoWanderingDomains, 381 from Carleson, the rest from Lean and Mathlib.
* **Axioms.** The export contains three axiom records, the ones above, and no `sorryAx`. `nanoda` was set to stop at any other axiom. `#print axioms` in Lean gives the same three.
* `nanoda` is an independent checker written in Rust. `con-ron` is, by its own help text, a port of `con-leche`, whose soundness ("no accepted environment contains a proof of `False`") is a theorem in Lean; I did not examine that claim.
* **Negative controls.** In a small export (`mem_M_iff`, 14 603 declarations) I replaced the proof of the theorem by the proof of another one. Both checkers rejected it: `def_eq` assertion in `nanoda`, "type mismatch in declaration" in `con-ron`. The unchanged file was accepted.
* **The right theorems were exported.** `leanexport` prints a panic but still exits with code 0 when a name does not exist, and `con-ron` then accepts an empty file. So I looked up the names in the export and decoded the types of `mlc₈₁` and `mlc_of_dudko_lyubich` from the export file itself; they are the expected ones.
* **Sources and compiled files agree**, as far as lake's hashes tell: `lake build --no-build MLC` reports "All targets up-to-date".
* All runs had a hard limit of 5 GB and no swap, one at a time, low priority, in the slice of `check.sh`. Nothing was killed. The export files are deleted.

**Not done**
* `lean4lean` could not be used: the binary in the toolchain was built for 4.35.0-nightly and refuses our compiled files ("incompatible header"). `leanchecker` (Lean's own kernel) was not run on our modules, since the two runs above are stronger for these theorems.
* Declarations that the six theorems do not use were not checked by the independent checkers, only by Lean when it compiled them.
* The exporter is trusted to the extent that a wrong export would have to be a correct proof of the same statement.
* The compiled Mathlib files were not rebuilt from source. Their proofs are checked; that their DEFINITIONS are those of Mathlib I checked by printing only the ones the statement uses directly (2.2).

To repeat, with the memory cap of `check.sh` around each command and the output outside `/tmp`:
```
lake env leanexport MLC.LyTop MLC.PbTop -- MLC.mlc₈₁ MLC.mlc_of_dudko_lyubich MLC.mlc_iff > top.ndjson     # look for PANIC on stderr
nanoda_bin config.json      # permitted_axioms: the three; unpermitted_axiom_hard_error, nat_extension, string_extension: true
con-ron --jobs=1 --verified top.ndjson
```

### 1.1 Run 3: the state of build 157 (2026-12-23, 12:01 to 12:37 EST)

Root module `MLC` (before: `LyTop`, `PbTop`). Theorems: `MLC.mlc₈₁`, `MLC.mlc_of_rigid`, `MLC.mlc_one_bound`, `MLC.mlc_iff`, `MLC.mlc_of_dudko_lyubich`, `MLC.Ck.mlc_of_thmB`, `MLC.Ck.feig_iff`, `MLC.Pc.no_interior`. Same programs and limits as before.

| step | exact output | time, peak memory |
|---|---|---|
| `./check.sh --build --no-build MLC` | `All targets up-to-date (21751 jobs).` | |
| `leanexport` | exit 0, nothing on stderr, 2 286 199 258 bytes | 109 s, 5.0 GB (at the limit, not killed) |
| `nanoda` 0.4.17 | `Checked 143374 declarations with no errors` | 186 s, 2.2 GB |
| `con-ron --jobs=1 --verified` | `con-ron: accepted 138752 declarations (--verified)` | 370 s, 4.4 GB |

sha256 of the export: `1d944f7f534ec137156249ea6974790b8cc68ec3ec8e74fb71b6e5c5a7035d86`.
* **Content**, counted in the file: 113 748 theorems, 22 749 definitions, 2 233 inductive blocks, 19 opaque constants, 3 axioms: `propext`, `Quot.sound`, `Classical.choice`. `nanoda` prints the same three. No axiom or theorem has `sorry` in its name.
* **All eight names are in the export**, and I decoded their types from it: they are the expected statements. The last record of the file is complete.
* `nanoda` ran twice on this file. The first time I had given no output file for its printer, and it added `1 pretty printer errors: ["Unable to print axioms"]` to "no typechecker errors". The table shows the second run, with an output file.

**Negative controls.** The unchanged small export was accepted by both (`Checked 14603 declarations`; `accepted 13476 declarations`). All changed inputs were rejected:

| change | `nanoda` | `con-ron --verified` |
|---|---|---|
| small export: `mem_M_iff` gets the proof of `not_mem_M_of_escape` | `assertion failed: self.def_eq(u, v)`, exit 101 | `rejected: type mismatch in declaration [at thm MLC.mem_M_iff, fold position 13506]`, exit 1 |
| small export, `Classical.choice` not permitted | `export file declares unpermitted axiom "Classical.choice"`, exit 1 | (no such option used) |
| **full** export: `Pc.no_interior` gets the proof of `Pc.wander` | the same assertion, exit 101 | `rejected: … [at thm MLC.Pc.no_interior, fold position 138781]`, exit 1 |
| **full** export: `mlc₈₁` stated WITHOUT its hypothesis, proof unchanged | the same assertion, exit 101 | `rejected: … [at thm MLC.mlc₈₁, fold position 138695]`, exit 1 |

`nanoda` does not name the declaration at which it stops.

*Not in run 3:* `Bd.mlc_three`, `mlc₈₀`, `mlc₇₉` (run 2 has them), and everything the eight theorems do not use. The points under "Not done" above apply here too. Scripts, configurations and outputs: `~/.cache/mlc-scratch/check/` (`job.sh`, `step1.sh`, `step2.sh`, `ins.py`, `step2.log`, `nanoda-full3b.*`); the export files are deleted.

### 1.2 Run 4: the parts of `DLFib`, after build 215 (2026-12-23, 15:04 to 15:43 EST)

Root module `MLC`. Theorems: `MLC.Ct.countGoal_53`, `MLC.Nc.al`, `MLC.Wd.growth`, `MLC.Fl.stageEx`, `MLC.Re.end_holds`, `MLC.Wd.dlfib_of_middle`, `MLC.Re.partB'_of_deliver`. Same programs and limits as before.

| step | exact output | time, peak memory |
|---|---|---|
| `./check.sh --build --no-build MLC` (15:04:00) | `All targets up-to-date (22307 jobs).` | |
| `leanexport` | exit 0, nothing on stderr, 2 419 488 642 bytes | 79 s, 5.0 GB (at the limit, not killed) |
| `nanoda` 0.4.17 | `Checked 147394 declarations with no errors` | 183 s, 2.4 GB |
| `con-ron --jobs=1 --verified` | `con-ron: accepted 142593 declarations (--verified)` | 386 s, 4.6 GB |

sha256 of the export: `444ffa6601a2f25877df9bb5daa492da5510690a7220250dd584c9eb6dfb04cf`.
* **Content**, counted in the file: 116 910 theorems, 23 337 definitions, 2 323 inductive blocks, 20 opaque constants, 3 axioms: `propext`, `Quot.sound`, `Classical.choice`. No axiom or theorem has `sorry` in its name. The last record is complete.
* **All seven names are in the export.** Types decoded from it: `CountGoal 53`, `Wd.AL`, `Wd.Growth`, `Wd.StageEx`, `Re.End`; `Growth → StageEx → CountGoal 53 → AL → WaveBd → PartB' → ∀ b, Wr.DLFib b`; `Re.Deliver → PBw.PartB'`.
* The definitions `Growth`, `StageEx`, `CountGoal`, `AL`, `WaveBd`, `PartB'`, `DLFib`, `End`, `Deliver`, `Cmp` were printed by `nanoda` from the export and compared by eye with the sources. They agree, with one wrong display: in `WaveBd` the printer shows `(U C L Y : Nat → Set Complex)`. In the export `C` and `L` have the type `ℕ → ZMod p → Set ℂ`, as in the source (decoded with `dec.py`; Lean also accepts the source text of `WaveBd` by `rfl`). So this is an error of the printer; I did not look for its cause. For the structures `Side` and `Cmb.Ok` it prints only the type, so their fields were not compared.

**What this means.** With these seven theorems `∀ b, Wr.DLFib b` rests on two open statements: `Wd.WaveBd` and `Re.Deliver`. The other four hypotheses of `dlfib_of_middle` are proved, and `PartB'` follows from `Deliver`. The composition itself was not among the exported theorems.

**Negative controls.** The unchanged small export was accepted by both (`Checked 14603 declarations with no errors`; `accepted 13476 declarations`). All changed inputs were rejected:

| change | `nanoda` | `con-ron --verified` |
|---|---|---|
| small export: `mem_M_iff` gets the proof of `not_mem_M_of_escape` | `assertion failed: self.def_eq(u, v)`, exit 101 | `rejected: type mismatch in declaration [at thm MLC.mem_M_iff, fold position 13506]`, exit 1 |
| small export, `Classical.choice` not permitted | `export file declares unpermitted axiom "Classical.choice"`, exit 1 | (no such option used) |
| **full** export: `Re.end_holds` gets the proof of `Pc.no_interior_ren` | the same assertion, exit 101 | `rejected: … [at thm MLC.Re.end_holds, fold position 142430]`, exit 1 |
| **full** export: `Re.partB'_of_deliver` stated WITHOUT its hypothesis, proof unchanged | the same assertion, exit 101 | `rejected: … [at thm MLC.Re.partB'_of_deliver, fold position 142622]`, exit 1 |

* **A trap.** `nanoda` ran twice. The first time all its jobs, controls included, stopped at once with exit 1 and `Failed to open pretty printer destination file`: the file in `pp_output_path` must exist before. An exit code different from 0 is therefore not yet a rejection; read the message. The tables show the second run, on the same export (same sha256). `con-ron` was not affected.

*Not in run 4:* the top theorems (runs 2 and 3 have them, for older states) and everything the seven theorems do not use. The points under "Not done" above apply here too. Scripts, configurations and outputs: `~/.cache/mlc-scratch/check/` (`step1-4.sh`, `step2-4.sh`, `step3-4.sh`, their `.log` files, `dec.py`, `inspect4.txt`, `nanoda-pp-nanoda-full4.txt`); the export files are deleted.

### 1.3 Run 5: the whole theorem, after build 230 (2026-12-23, 16:07 to 16:54 EST)

Module `FinalStatement` (a copy of `notes-review/tests/FinalStatement.lean`, sha256 `1787386e…8a5`, compiled outside the project folder; it imports `Mathlib` and `MLC.Main`). Theorems: `mandelbrot_locallyConnected`, `mandelbrot_locallyConnected_metric`. The first one is
```lean
theorem mandelbrot_locallyConnected : LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}
```

| step | exact output | time | real memory (peak with page cache) |
|---|---|---|---|
| `./check.sh --build --no-build MLC` | `All targets up-to-date (22485 jobs).` | | |
| `leanexport` | exit 0, nothing on stderr, 2 597 716 856 bytes | 87 s | 2515 MB (5009 MB) |
| `nanoda` 0.4.17 | `Checked 152336 declarations with no errors` | 226 s | 2485 MB (2492 MB) |
| `con-ron --jobs=1 --verified` | `con-ron: accepted 147386 declarations (--verified)` | 457 s | 4957 MB (5034 MB) |

sha256 of the export: `c3d28179ecc1e43ca2afdaa693bccfec4feb8411537837dde6ad965fede7f8c8`. Limits as before: 5 GB (5120 MB), no swap, one job at a time. The limit was never hit, nothing was killed. **`con-ron` comes close to the limit:** 4957 MB here, 4998 MB in one control.
* **Content**, counted in the file: 121 136 theorems, 23 830 definitions, 2 397 inductive blocks, 20 opaque constants, 3 axioms: `propext`, `Quot.sound`, `Classical.choice`. No axiom or theorem has `sorry` in its name. `#print axioms` gives the same three for both theorems.
* **The statement was compared by a program, not only by eye.** `StatementRef.lean` imports Mathlib only and contains the statement as a definition; its text was checked to be the text in `FinalStatement.lean`. It was exported too. In the two exports the statements are equal, and so are all 2 383 constants on which the statement depends (types, values of definitions, whole inductive blocks; of theorems only the types). None of them is a constant of MLC. Ignored: names and kinds of binders, reducibility hints.
* The same for `MLC.mlc_unconditional` against `LocallyConnectedSpace M` with the source text of `f` and `M`: equal, with all 2 385 constants, `MLC.f` and `MLC.M` among them.
* Controls of this comparison: with `z ^ 3 + c` for `z ^ 2 + c` it reports a difference, in `MLC.f`; for a theorem with another conclusion (`IsClosed M`) it reports a difference.
* The type of `mandelbrot_locallyConnected_metric` was decoded from the export and read; it was not compared with a reference.

**Negative controls**, all on the full export:

| change | `nanoda` | `con-ron --verified` |
|---|---|---|
| `mandelbrot_locallyConnected` gets the proof of `MLC.Re.end_holds` | `assertion failed: self.def_eq(u, v)`, exit 101 | `rejected: type mismatch in declaration [at thm mandelbrot_locallyConnected, fold position 147413]`, exit 1 |
| `MLC.Wz.case2` gets the proof of `MLC.Wz.arcs_case` | the same assertion, exit 101 | `rejected: … [at thm MLC.Wz.case2, fold position 147410]`, exit 1 |
| one of `propext`, `Classical.choice`, `Quot.sound` not permitted (three runs) | `export file declares unpermitted axiom "…"`, exit 1 | (no such option used) |

* **One control was badly chosen and was repeated.** First the script gave `mandelbrot_locallyConnected` the proof of the theorem just before it. That is `MLC.mlc_unconditional`, which has the same statement after unfolding `M`. So the changed file was still correct, and both checkers rightly accepted it. The table shows the repetition with a proof of something else.
* **How to read "5.0 GB" for `leanexport` in runs 3 and 4:** that number includes the page cache, which the kernel can drop. In this run the exporter itself needed about 2.5 GB.

*Not covered:* the points under "Not done" in section 1 (the exporter, the compiled Mathlib files) apply here too. Declarations that the two theorems do not use are not checked by this run. Scripts: `notes-review/tests/referee/final/` (`prep.sh`, `run.sh`, `w1b.sh`, `job5.sh`, `cmp.py`, `ins.py`, `StatementRef.lean`; they work in `~/.cache/mlc-scratch/check/`); outputs there, logs `final/final.log`, `final/w1b.log`. The export files are not kept.

## 2. The statement, read as a hostile referee

### 2.1 In Mathlib's words
This compiles, with proof term `MLC.mlc_of_dudko_lyubich thmB`:
```lean
example
    (thmB : ∀ c : {c : ℂ // Bornology.IsBounded (range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0)}, ∀ b : ℕ,
      let F : ℂ → ℂ := fun z => z ^ 2 + (c : ℂ)
      let R : Set ℕ := {p | 1 < p ∧ ∃ U V : Set ℂ, ∃ β : ℂ, IsOpen U ∧ IsOpen V ∧ IsSimplyConnected U ∧ IsSimplyConnected V ∧
        IsCompact (closure U) ∧ closure U ⊆ V ∧ MapsTo F^[p] U V ∧ (∀ A ⊆ V, IsCompact A → IsCompact (U ∩ F^[p] ⁻¹' A)) ∧
        (0 : ℂ) ∈ U ∧ (∀ z ∈ U, deriv F^[p] z = 0 → z = 0) ∧ (∀ v ∈ V, (U ∩ F^[p] ⁻¹' {v}).encard ≤ 2) ∧
        (let K := {z | ∀ n : ℕ, (F^[p])^[n] z ∈ U}
         IsConnected K ∧ β ∈ K ∧ F^[p] β = β ∧ IsConnected (K \ {β}) ∧
          ∀ i k, i < k → k < p → ∀ z ∈ F^[i] '' K ∩ F^[k] '' K, z = F^[i] β ∧ z = F^[k] β)}
      (∀ m ∈ insert 1 R, ∃ m' ∈ R, m < m' ∧ m' ≤ b * m) → ∀ U ∈ nhds c, ∃ V ∈ nhds c, V ⊆ U ∧ IsConnected V) :
    LocallyConnectedSpace {c : ℂ // Bornology.IsBounded (range fun n : ℕ => (fun z : ℂ => z ^ 2 + c)^[n] 0)}
```
A program that follows all constants of the STATEMENT finds 3 271 of them; the ones that are not from Lean or Mathlib are `f`, `M`, `Renorm` (with one small proof), `renPeriods`, `FeigType`, `LCAt`. Nothing from `ported/` or Tau Ceti occurs in it.

### 2.2 The conclusion
* `M` is the set of `c` with bounded orbit of `0` under `z ↦ z² + c`. `mem_M_iff`: the same as `|f_c^n(0)| ≤ 2` for all `n`; the theorem was also compiled with this set. Tests: `0, -2 ∈ M`, `1 ∉ M`.
* The topology is `instTopologicalSpaceSubtype`, the subspace topology from `ℂ`; the metric of `ℂ` is `|z - w|`.
* `LocallyConnectedSpace` is Mathlib's class: every point has a basis of open connected neighborhoods. This is the statement of MLC.

### 2.3 The hypothesis
**`DLSat` cannot be stronger than Theorem B as formalized.** `Wr.dlSat_of_hDL` proves `DLSat b` for every `b` from the form in 2.1. So `SatFrom`, `Po`, `Co`, `SameOrb` (rays, portraits, small copies) need not be trusted: an error in them could not make `mlc_of_dudko_lyubich` wrong, whose statement does not contain them. They only decide how much less than Theorem B is used in `mlc₈₁`. I read them; they agree with Milnor's definitions as the docstrings quote them.

**It is not contradictory unless MLC is false.** `mlc_iff : LocallyConnectedSpace M ↔ ∀ b, DLSat b`. Read against us: `mlc₈₁` is a reduction of MLC to these parameters, not a proof of it.

**Comparison with the paper.** The source for the definitions is the quotation in Jaswal's main text, 3.3, with its references to [DL26, §§2.2.3, 2.2.5, Theorems A, B]; an earlier note (`DudkoLyubich-assessment.md`) reports a reading of arXiv:2309.02107 with the same result. When this table was written I had not opened the paper; section 5 compares with its text and replaces the paper arguments below by Lean proofs.

| paper, as quoted | Lean | verdict |
|---|---|---|
| `f^p`, `p > 1`, has a quadratic-like restriction | `U ⋐ V` open, simply connected, `f^p : U → V` proper, critical point only `0`, at most two preimages | the same: a proper holomorphic map whose fibers have at most two points and which has a critical point has degree 2 |
| connected filled Julia set | `IsConnected K` | same |
| images disjoint, or touching at their `β`-fixed points | common points of `f^i(K)`, `f^k(K)`, `i < k < p`, are `f^i(β) = f^k(β)`; `β` is fixed by `f^p` and does not separate `K` | same for infinitely renormalizable maps, see below |
| type `b`: `u_n / u_{n-1} ≤ b` for the periods `u_1 < u_2 < …`, `u_0 = 1` | `FeigType`: each `m ∈ {1} ∪ R` has an `m' ∈ R` with `m < m' ≤ b m` | equivalent; it also forces `R` to be infinite |
| `M` is locally connected at `c` | `LCAt`: small connected neighborhoods, not required to be open | implied by the version with open sets, so nothing extra is assumed |

* *Could `Renorm` miss a renormalization of the paper?* This would do no harm: if a subset `R` of the true set of periods satisfies `FeigType b`, so does the true set (take the largest element of `R ∪ {1}` below `m`) [paper argument].
* *Could `Renorm` contain too much?* This is the dangerous direction. The candidate is a non-separating fixed point that is not the usual `β`: it is attracting, or neutral. An attracting or Siegel point is interior to `K`, and then two images would share an open set. A parabolic point with multiplier `≠ 1` separates `K`. A Cremer point does not occur when infinitely many renormalizations exist, since then all cycles repel [paper argument, from memory of standard facts]. Independently, the library proves that each `p` with `Renorm c p` is the period of a small copy that contains `c` (`Lit.ren_copy`, from `LitRen`), so there are no spurious periods.
* `DLSat` in addition: `R` infinite, all small copies of period `≥ N` around `c` satellite, and the bound `b` only from `N` on. That the finite beginning does not matter is `feigType_of_from`, with a larger `b`.

### 2.4 Older top theorems
* `mlc₇₉`, `mlc₈₀` have five more hypotheses (`LyuLeaves`, `LyuCodim`, `DH4`, `Lyu411`, `Lyu53F`; `mlc₇₉` also `YocCite`), whose wording I did not review. If one of them were false, these two theorems would be empty. `mlc₈₁` does not have them.
* `Bd.mlc_three` has `Ren` and `UniqLine`. `UniqLine` is now a theorem (`Ly.uniqLine`), and `mlc₈₁` needs neither.

## 3. Search for tricks in the sources (`MLC/`, `ported/`)
* None of: `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe` declarations, `Lean.Elab`, `run_cmd`, `elab`, `macro`, `syntax`, `set_option debug.*`, `skipKernelTC`, `csimp`, `addDecl`, `initialize`, `autoImplicit true`. (`unsafe` occurs only as a rule option of `aesop`, "opaque" only in comments.) The 19 opaque constants in the export are two of Lean's own and 17 wrappers that `irreducible_def` makes.
* **Notations.** Everything in `MLC/` is `local notation` for objects of one file (`𝐘`, `HH`, `σ`, …). Carleson has scoped letters (`D`, `κ`, `Z`, `S`, …). None redefines `ℂ`, `ℝ`, `𝓝`, `∈`, `^` or `^[ ]`.
* **Instances.** No instance on `ℂ` or `M` for a topology, uniformity, metric or bornology. The own topologies are on own types (`CovFact.F`, `Pw`); discrete topologies on index types are `let` inside proofs.
* `set_option` is used for `maxHeartbeats`, linters, `hygiene false` (two Carleson files) and `backward.isDefEq.*`. These affect elaboration, not the kernel.
* **`sorry`: only in comments.** The word occurs 17 times, in five files under `ported/Carleson/ToMathlib/`: `Rearrangement` (8), `MeasureTheory/Integral/Layercake` (5), `MeasureTheory/Measure/NoAtoms/Basics` (1), `Defs` (1), `Prod` (2). After removal of the (nested) comments none is left, and no other file of `MLC/` or `ported/` contains the word. **Correction:** an earlier version of this report said that at least 11 statements depend on `sorry`, one of them an instance (`instNullSingletonClass''`). I had overlooked the comment signs; that instance does not exist in the compiled code. Another agent found the error, and the coordinator confirmed over all 43,964 constants of our and the ported modules that none uses `sorryAx`. The rule "no `sorry`" of `CONTRIBUTING.md` is kept.

## leanchecker replay of all 1265 modules behind MLC.Main (23 December 2026, build 230)

`recheck-own.sh`; list: tests/closure-main.txt. Odd lines: 633 replayed, 0 failed. Even lines: up to line 880 in a run that was stopped by hand (failures are written at once; none was), from line 882 on:
part 0: 192 replayed, 0 failed
