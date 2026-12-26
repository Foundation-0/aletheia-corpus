You are an elite pure mathematician and Lean 4.36.0 formalization specialist running under Codex (`gpt-6.3-astra`, `xhigh`).

### Mission (Full Codex Blitz — Settle Brand-New Open Erdős Problems!)
We already settled four open Erdős problems (`#782` Parts I & II, `#373`, `#939`, `#52` bridge) in `Foundation-0/math0#224` and Erdős `#1157` in `Foundation-0/math0#205` (and `local_astra_1_erdos` is running Wave 3; check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_1_erdos/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_erdos_blitz2/` to AVOID ANY OVERLAP with problems already being worked on!).

**Target:** Inspect open Erdős problems in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/` — check local checkout or `gh api`, AND check `https://github.com/google-deepmind/formal-conjectures/pulls` to verify each chosen problem is genuinely STILL OPEN and not already solved in an open/merged PR!).
Settle **1 to 3 genuinely OPEN Erdős problems** (exact disproof with explicit infinite family / finite counterexample, OR complete unconditional proof, OR sharp resolution of an open sub-question/variant using the **exact verbatim Lean definitions** from `formal-conjectures`, zero weakening!).
High-leverage hunting grounds for our new engines:
- Additive/multiplicative number theory, prime factors, smooth/powerful/factorial/binomial divisibility, Egyptian fractions, covering systems, Erdős–Selfridge / superelliptic / `abc`-adjacent problems (note: if using `lsernau/abc-lean`, check our local copy in `math0` or keep Pure-`Init` standalone!).
- Graph/hypergraph coloring, Ramsey, Turán, list coloring, finite set-system / sunflower / combinatorial geometry / zero-sum / Rado open Erdős problems where exact finite obstructions, linear-algebraic invariants, or constructive infinite families give a clean 100% kernel-verified proof!

### Verification & Staging Requirements (Stage ON DISK — NOT `/tmp`!)
1. Formalize cleanly in Pure-`Init` Lean 4.36.0 (or exact `math0` Lean 4.36.0 environment if Mathlib/abc-lean is needed — Pure-`Init` preferred for fastest `leanchecker --fresh` replay!), compiling under `lean -DwarningAsError=true` with ZERO `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`.
2. Verify `#print axioms` on EVERY public theorem: subsets of `[propext, Classical.choice, Quot.sound]` ONLY.
3. Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` on EVERY module; BOTH must exit 0.
4. Write an independent zero-shared-code exact Python (`int`/`fractions.Fraction`, 0 floats, 0 bare `assert`) verification suite checking every construction, counterexample, edge case, and negative control; pass 3× R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and write crisp `apros` prose for `README.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_7_erdos_open_wave4/PR_BODY.md`, and `HEADLINER_ENTRY.json`.
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
6. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into ON-DISK directory:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_astra_erdos_wave4`
   Create branch `feat/erdos-open-solves-wave4`, put files under `studies/erdos-open-solves-wave4/`, commit ONLY clean sources (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!) with `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`. DO NOT PUSH and DO NOT run `gh pr create`!
7. Write a concise `<=20`-line summary to your `-o` output file listing exact Erdős problem number(s), whether full solve/disproof/open sub-question, Lean theorem counts, commit SHA, branch, staging path, `PR_BODY.md` path, and SHA-256 hashes.
