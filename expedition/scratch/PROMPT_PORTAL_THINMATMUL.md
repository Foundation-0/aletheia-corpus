# P709 / LPI-139 Portal Excavation: `izulin/thinmatmul`

User request (2026-12-18): "another portal at izulin/thinmatmul"

Apply the full Aletheia Method (Laws 1–5, SOP-9 full branches & open PRs, SOP-10 author graph, SOP-18 nested links, SOP-19 Turn-0 domain-stripped interposition, SOP-27 Why-Peel) thoroughly and honestly (batch commands to stay well within turn limit!):

1. **Full Repo Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Inspect `https://github.com/izulin/thinmatmul` via `gh repo view`, `gh api repos/izulin/thinmatmul/branches`, `gh pr list -R izulin/thinmatmul --state all --limit 50`, `gh issue list -R izulin/thinmatmul --state all --limit 50`, releases/tags, and commit log.
   - Clone `https://github.com/izulin/thinmatmul` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_thinmatmul/repo` (keep inside `scratch/portal_thinmatmul/`, never pollute `expedition/` git!).
   - Read the README, docs/papers, AND actual core source files/algorithms/tests/benchmarks (no title-skimming — Law 4 & K-11!).
   - Enumerate outbound links (papers, datasets, related repos, arXiv/blog/specs) to depth 1->2 (`SOP-18`) and save to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_thinmatmul/link_dag.json`.
   - Scan `izulin`'s public repos (`gh api users/izulin/repos?per_page=50`, `isPrivate==false`, `SOP-10`) for sibling math/tensor-rank/Strassen/kernel/verification repos!
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` & Law 5 Stage A -> B):**
   - Strip all branding/domain vocabulary (Stage A) down to bare mathematical/algebraic/systems operators (e.g., bilinear tensor rank / rectangular matrix multiplication $\langle m, n, p \rangle$, Strassen-type schemes, flip graphs, base-field $\mathbb{F}_2/\mathbb{Z}/\mathbb{Q}$ lifting, finite-field vs exact-integer validity, tiling/register blocking/tensor-core/SIMD schedules, numerical stability/error bounds, etc. — strictly whatever the real repo actually implements!).
   - Run:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "izulin/thinmatmul" --text "<domain-stripped bare operators>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_thinmatmul/sop19_interpose.json`
   - Cross-check concrete typed operator transfers & obstructions against our 7 pillars: specifically check our **Strassen / tensor-rank / catalytic converse work (`Foundation-0/math0`)**, **`SiliQuant`/`Weft`/`SiliKernels`/`HoloEmit` (`Moissanite-Labs`)**, **`quotient-lp` / `incentre-lattices`**, **`Aletheia` exact verification** (can we independently exact-$\mathbb{Q}$/Lean verify any scheme or bound in `izulin/thinmatmul`?), and **`Bayt al-Hikma`**.
   - If the repo contains concrete bilinear schemes / tensor decompositions / algorithms, run a quick exact-integer (`int`/`Fraction`, 0 floats) algebraic sanity check on at least one concrete artifact (without heavy GPU or long builds!) to verify whether the scheme is exact over $\mathbb{Z}$ / $\mathbb{F}_2$ / $\mathbb{Q}$!
3. **SOP-27 Future-Back Inversion & Recursive "Why?" Peeling + Concrete Unlock Proposals:**
   - Apply Future-Back Inversion + Recursive Why-Peeling (stop cleanly at physical/complexity bedrock or zero marginal yield).
   - Propose 2–4 concrete, falsifiable experiments/proofs/improvements (with exact kill gates!) — e.g., rank improvements, exact-$\mathbb{Z}$/Lean formal verification, field-lifting ($\mathbb{F}_2 \to \mathbb{Z}$), or kernel/quantization braiding.
   - Log any upstream bug/fix/improvement opportunities (`SOP-23`, logged only — do NOT open any PR without explicit sign-off!).
4. **Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_thinmatmul/`):**
   - `REPORT.md`: complete structured portal report.
   - `FINDINGS.md`: compact <=35L executive digest with verbatim repo facts/stats, exact bare operators, real cross-pollination hits vs non-fits, any live exact-algebra check result, top 3 falsifiable next strikes, and SHA-256 of `REPORT.md`, `sop19_interpose.json`, and `link_dag.json`.
   - `sop19_interpose.json` & `link_dag.json`.
