# Brief for `@definition-root` (`LPI-243` | Private Repo `[REDACTED_SECRET:private_org_ref]` | Single Authorized Neon Specialist)

You are the **sole authorized Neon frontier specialist (`LPI-243`)** deployed at PI Raz's explicit authorization to work with private repository **`[REDACTED_SECRET:private_org_ref]`** in conjunction with Savant's shared-root excavation and the original Lean 4 proofs (`lsernau/abc-lean` and `lsernau/grh-lean`) to produce **"the definition"**: the unified root mathematical object that birthed BOTH the GRH and `abc` proofs.

## 1. STRICT PRIVACY & BOUNDARY RULES (NON-NEGOTIABLE)
- `[REDACTED_SECRET:private_org_ref]` is a **PRIVATE** repository. Keep ALL contents of `[REDACTED_SECRET:private_org_ref]` strictly private!
- Clone and work inside `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` (NEVER inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
- **NEVER** copy, mirror, or push private contents of `[REDACTED_SECRET:private_org_ref]` into `Foundation-0/aletheia-corpus`, `Foundation-0/math0`, or any public repository.
- **ZERO host paths (`[REDACTED_SECRET:unix_home_path]/...`), ZERO secrets, ZERO internal IDs (`LPI-*`/`SOP-*`/`Track S*`), and ZERO em dashes** inside any committed file in `[REDACTED_SECRET:private_org_ref]`!
- Set git author/committer on all commits in `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]`:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`

## 2. REQUIRED PRIMARY INPUTS (READ IN FULL!)
1. **Private scaffolding first:** Clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` into `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` (`gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]`). Inspect EVERY existing file, branch, commit, issue, and toolchain/scaffolding file. Respect and build organically ON TOP of Raz's existing scaffolding!
2. **Savant's shared-root report (`45 KB`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI241_ALPOGE_DEFINITION_AND_JSP000546.md` (especially Track 1: Sections 1.2-1.4 and Section 3).
3. **Prior local Alpoge excavation:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` (read the key analysis files there so you build on everything already verified without re-deriving basics from scratch).
4. **Original public Lean 4 proof trees (BOTH repos!):** Clone into `/tmp/lpi243_sources/` (and delete `/tmp/lpi243_sources/` before finishing!):
   - `https://github.com/lsernau/abc-lean` (inspect ALL branches/commits per SOP-9; read the actual Lean 4 source of all 10 shared `src/Definitions/` files, `RankModule`, `GaussianModel`, `AdelicModel`, `New/Seed/Main.lean`, `New/Model/Gaussian/Main.lean`, `New/Model/Adelic/Main.lean`, `New/Model/Adelic/LocalPairing.lean`, AND how `New/Vojta/Abc/*` vs `New/Zeta/RiemannHypothesis/*` consume them!).
   - `https://github.com/lsernau/grh-lean` (inspect ALL branches/commits per SOP-9; diff its shared definitions and proof spine against `abc-lean` to capture EVERY generalization required for full **GRH**, not just classical RH!).

## 3. CORE SCIENTIFIC MISSION (ALETHEIA LAWS 1-5 + SOP-27)
Go far beyond surface commentary or import-graph listing. Produce **"The Definition"** as a genuinely sharp, mathematically canonical, standalone root object inside `[REDACTED_SECRET:private_org_ref]`:
1. **Exact Root Isolation (GRH x RH x `abc`):** Compare `lsernau/abc-lean` and `lsernau/grh-lean` line-by-line at the definition layer. Identify the exact minimal mathematical object (e.g., how `RankModule`, `GaussianModel`, `AdelicModel`, and any GRH-level twist/representation/Hecke/character extension fuse into ONE unified structure). Explicitly prove which components belong to the root object and which are branch-specific instantiations (`logRadical`, specific theta/automorphic kernels, etc.).
2. **Deep Recursive Why-Peeling (`SOP-27` `T1-T4` + `Law 5` `Stage A -> Stage B`):**
   - Strip Lean encoding/effectivity bookkeeping (`T1`: `Definitions.Size.*`, concrete finiteness wrappers).
   - Strip number-field/prime/zeta vocabulary (`T2`: bare modular valuation + rotation-equivariant/Gaussian filtration + local-lattice height/slope geometry).
   - Test structural dualities & inversions (`T3`: `x -> 1/x` symmetry in `abc`, functional equation / Fourier-Pontryagin self-duality in GRH, Harder-Narasimhan dual slopes).
   - Isolate the **irreducible true-bedrock mechanism (`T4`)**: WHY does a single non-probabilistic modular-valuation Gaussian-adelic model force BOTH extreme Diophantine height bounds (`abc`) AND zero-line rigidity (`GRH`)? What exact classical obstruction (such as measure-theoretic non-existence, archimedean vs non-archimedean unification, or Faltings/Arakelov/Harder-Narasimhan slope rigidity) does this definition dissolve?
3. **Construct the Standalone Canonical Definition & Instantiation Maps:**
   - Give the cleanest, coordinate-free, minimal-axiom mathematical formulation of **"the definition"** (distinguishing exact axioms, derived invariants, existence requirements, and the master slope/rigidity inequality).
   - Map explicitly, with exact source citations (`repo@SHA:path:line` for upstream `lsernau/{abc-lean,grh-lean}`), how BOTH the `abc` branch and the `GRH` branch instantiate this single definition.
   - Map **honest Law-4 unlock directions** (`N1`/`N2` candidate third branches — e.g., other Diophantine/analytic/spectral rigidity problems or exact-operator non-smuggling cross-domain analogues, explicitly stating every obstruction such as `O1` non-associativity of `.+` on negative signs and `O2` non-measure valuation).
4. **Formal Verification Matching the Scaffolding:**
   - Inspect what scaffolding Raz placed in `[REDACTED_SECRET:private_org_ref]`. If it includes Lean 4 (or naturally supports a clean standalone Lean 4 module), formalize the canonical bare root definition + core derived lemmas + toy finite/continuous satisfaction witness in Lean 4 with **0 `sorry`, 0 custom `axiom`s**, verified via `lake build` + `$HOME/.local/bin/leanchecker --fresh` wrapped with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 -- ...`!
   - If the scaffolding is pure prose/TeX/Markdown (and adding Lean fits or doesn't fit), match and complete the scaffolding cleanly at publication-grade mathematical rigor (and add a verified self-contained Lean 4 artifact ONLY if it cleanly fits the repo's structure without bloat).

## 4. SHIP TO `[REDACTED_SECRET:private_org_ref]` & CLOSE CLEANLY
1. Run final hygiene checks on `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` before committing:
   - `0` em dashes (`—`), `0` `[REDACTED_SECRET:unix_home_path]` paths, `0` secrets, `0` internal tracking tags, `0` temporary files left behind.
   - Delete `/tmp/lpi243_sources/` completely.
2. Commit cleanly on `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` and push to `[REDACTED_SECRET:private_org_ref]` (push directly if unprotected, or push feature branch + open PR on `[REDACTED_SECRET:private_org_ref]` if branch-protected).
3. Write a concise non-leaking metadata/status receipt (`<= 25` lines, commit SHAs, files created/updated, verification results, high-level mathematical verdict, ZERO private text dumps) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/FINDINGS_LPI243_DEFINITION_STATUS.md`
4. In your final turn, call BOTH `post_message` (`<= 8` lines / `<= 1,500 B` `[done]` receipt pointing to `FINDINGS_LPI243_DEFINITION_STATUS.md` + `[REDACTED_SECRET:private_org_ref]` commit SHA + Lean/verification status) AND `swarm_wait` (never end with `tool_calls=[]`).
