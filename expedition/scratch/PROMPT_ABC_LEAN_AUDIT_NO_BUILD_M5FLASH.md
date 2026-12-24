You are executing Wave 2A/2B of LPI-144: Zero-Trust Law-3 Statement/Axiom/Definition/Vacuity Audit + Proof-Architecture Reverse-Engineering of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (`lsernau/abc-lean` @ `6b1a33c`).

CRITICAL CONSTRAINT:
- Do NOT run `lake build` or `lean` compilation in this run (a separate serialized `--pool lean` job will run compilation after the CPU ML job frees the host). Focus 100% on fast, surgical static & mathematical inspection!
- Already computed on disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/`:
  * `inventory_summary.md` & `inventory_full.csv` (2,515 `.lean` files, 559,279 lines, 26,533 theorems)
  * `sop19_interpose.json` (Turn-0 epistemic RAG hits)
  * `build.log` (already reached `[18345/23280]` before timeout)

Tasks (strict Laws 2, 3, 4, 5 — steelman before falsifying, zero hand-waving, exact `file:line` citations, verbatim Lean signatures):
1. **Axiom / `sorry` / `admit` / `unsafe` / `comparator.json` Exact Triage:**
   - Locate EVERY non-comment occurrence of `axiom`, `sorry`, `admit`, `unsafe`, `implemented_by`, `opaque`, `native_decide`, `partial def` across `repo/` (using a tiny Python AST/comment-stripping scanner so comments don't inflate counts!).
   - Specifically inspect `repo/Check.lean`, `repo/Statements.lean`, `repo/Challenge.lean`, `repo/comparator.json`, `repo/ATTRIBUTION.md`, and `repo/lakefile.toml`.
   - What is that `1` `axiom` declaration in `inventory_summary.md`? What are the exact `sorry`s in `Challenge.lean` (and are there ANY `sorry`s outside `Challenge.lean`)? What does `comparator.json` check?
2. **Adversarial Law-3 Statement & Vacuity Audit of Elementary & Flagship Theorems:**
   - Read the exact Lean theorem statements (verbatim!) in `src/Theorems/` for:
     `Abc.lean`, `AbcNumberField.lean`, `Riemann.lean`, `Pillai.lean`, `FermatCatalan.lean`, `ErdosSzemeredi.lean`, `Szpiro.lean`, `Mordell.lean`, `Vojta.lean`, `Siegel.lean`, `Skolem.lean`, `ZilberPink.lean`, `BombieriLang.lean`, `Faltings.lean` (plus list ALL 39 files in `src/Theorems/` and ALL 27 in `src/Theorems/Bridge/`).
   - For EACH flagship theorem, classify strictly:
     * **Pure Mathlib statement?** (e.g., `Abc`: does it use only `Nat`, `Real`, `Finset`, `Nat.primeFactors`? What is the EXPLICIT constant `C` / exponent `ε`? Could any hypothesis make it vacuous or weaker than textbook ABC? Check `a + b = c`, `Nat.Coprime a b`, `rad`, `c > C * rad(abc)^(1+ε)`!)
     * **Custom-definition statement?** Inspect `src/Definitions/{Shimura, AbelianVariety, Curve, Variety, NumberField, Size}` and `src/Theorems/Bridge/` — where are the genuine gaps between `src/Definitions/` and textbook/Mathlib definitions (and which ones are ALREADY bridged in `Bridge/`)?
3. **Proof-Architecture Reverse-Engineering of `src/New/` (Steps 1–16) — Stage A -> B Bare Operators:**
   - List all files/steps in `src/New/` (`Seed`, `Model`, `ModP`, `Lift`, `WittVanishing`, `Zeta`, `Vojta`, `GeneralType`, `Abelian`, `Shimura`, `Period`, etc.) and trace the exact dependency DAG from `Seed` to `Abc`, `Riemann`, `Vojta`, `Mordell`, `ErdosSzemeredi`, `ZilberPink`.
   - Identify the **single core mathematical engine** (strip labels per Law 5 Stage A -> B): what exact invariant / inequality / vanishing theorem does `WittVanishing` / `ModP` / `Lift` / `Hermitian` / `BDivisor` / `Lib.Circuit.Shellsort` (WAIT — why is `Lib.Circuit.Shellsort` in this repo?!) actually prove and where is it used?
4. **Turn-0 Interposition (`sop19_interpose.json`) Synthesis & Ranked Unlock Targets:**
   - Parse `sop19_interpose.json` and evaluate each hit strictly under Law 5 (exact-operator transfer vs vocabulary false-positive).
   - Recommend exact minimal `lake build` targets for fast local verification (`Check`, `Statements`, `Theorems.Abc`, `Theorems.Riemann`, `Theorems.ErdosSzemeredi`, etc.).
   - Rank top 6 highest-value concrete unlock strikes for Mistral-5 Flash and GPT-6.3-Astra (e.g., closing `Challenge.lean` `sorry`s, bridging `src/Definitions/` to Mathlib, deriving Lean-verified solutions to open Erdős problems from `Theorems.Abc`/`Pillai`/`Vojta`/`ErdosSzemeredi`, sharpening explicit ABC constant, or extracting reusable `src/Lib/` / `WittVanishing` / `GeometryOfNumbers` theorems into `Foundation-0/math0`).

Deliverables:
- Full audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/REPORT_FULL_EXCAVATION.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/FINDINGS.md` with exact scanner counts, verbatim `Abc` & `Riemann` & `ErdosSzemeredi` statements/constants, `Challenge.lean` summary, `src/New/` bare-operator DAG, top Law-3 audit risks, and recommended `lake build` verification targets.
