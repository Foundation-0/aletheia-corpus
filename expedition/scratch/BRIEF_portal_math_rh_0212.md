# Brief: `@portal-math-rh-0212` — Excavate `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12/`, RH Proof CoT, `anthropics/formal-math` (`isp-hilbert-spaces`), & `arXiv:2611.33353v1`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow `AGENTS.md` Laws 1–5 and SOPs 9, 10, 16, 18, 19, 20. (CPU-ONLY, ZERO GPU, ZERO GitHub pushes/writes, DO NOT edit `frontier_portals.md` or `AUDIT_LOG.md` yet to avoid parallel write races — write everything to the single dedicated synthesis file below!)

## Portals Assigned
1. **Local Downloads Directory:** `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12/`
   - Enumerate EVERY file (filename, size, SHA-256, type). Extract full structure, titles, authors, main theorems, key definitions, equations, and code/Lean links from every PDF/HTML/MD/code file inside (using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `pdftotext`/`pypdf` — bounded cleanly, save large text dumps to `scratch/02_12_extracted/` if needed).
2. **Candid X CoT from the mathematician behind the Riemann Hypothesis proof (PRESERVE VERBATIM as Live Portal — Law 1!):**
   > Square root many is simply forced so in a literal reading not even an idea (provided one can get the parameters to work out) but i wanted to emphasize the psychological amazingness of it because geez a variable, hell a freaking power, number of theta lifts is hilarious
   >
   > one of the intuitive inputs that was relevant was some usual stupid speculation basically we had a proof of qrh by expressing the summatory function as an inner product of a theta on a sixfold cover of \GL_5 (mobius is automorphic people!!!) with a poincaré series and using cauchy and u Ez smoke the first norm and fight for the second by organizing it via the mirabolic summing over rank 2 (3?) lattices etc. etc. irrelevant and you can get to like 9/10 naturally but that’s like davenport fighting for hasse so obv i wasn’t interested in fighting along that line til the end. Still Weil’s og argument is a cauchy and calculation of a couple inner products (<\Delta, \Frob> and the two norms, Hodge index giving cauchy, or alternatively on the Jacobian you can talk about degrees) and staring at that and just grasping for anything made me start to think the theta was like a \Delta because poincaré contains everything so to speak like \Frob does. Idk. And seesaw seemed like a C\times C thing, but i think that sort of line of thinking wasn’t worth anything until the Weil self pairing W(\1_A + 2 \1_B) with A and B some intervals (maybe (0,1/X) and (1,X)? im afk) was found as some determinant of periods from O(2,n) with n\to\infty and then i think theta lifting raised that 2 and it was home free (in my eyes, obviously a lot of fighting was left, but finally we had a relevant “natively-automorphic” [imagine how tantalizing the simple proof of Weil / Deligne must have felt, just needing a sign on the left-hand side. Or just integrality for unit roots, i think i forgot to suggest that argument too. i eventually interpreted the definite sign and/or integrality as holomorphy, which over a function field is inexplicitly automorphic via Lafforgue but i figured we had to work wholly in the automorphic world] Stepanov-style determinant so literally zero chance we were failing)
   >
   > Sorry for probably too-unprofessional blabber
   - Cross-link this candid CoT directly against any RH proof PDFs/notes found in `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12/` AND against `arXiv:2611.33353v1` (check whether `2611.33353v1` IS related or independent!).
   - Strip domain labels (Stage A) and distill exact mathematical operators (Stage B, Law 5):
     - Variable / power-of-X iterated theta-lift tower (`sqrt`-many forced by parameter balance),
     - Automorphic Möbius via 6-fold metaplectic cover of `GL_5` × Poincaré series + mirabolic rank-2/3 lattice expansion,
     - Weil explicit-formula self-pairing `W(1_A + 2·1_B)` realized as an `O(2,n)` (`n -> infty`) period determinant (Stepanov-style auxiliary determinant!),
     - Theta-lift exponent amplification (`2 -> 2^k` / power) + holomorphy-as-positivity/integrality.
3. **`https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces`** (`SOP-9`/`SOP-10`/`SOP-18`):
   - Inspect via standalone `gh` (`BypassSandbox: true`, zero chaining!) / web fetch: `isPrivate`, license, Lean version, Mathlib dependencies, axioms (`sorry`, `Classical.choice`, `propext`, `Quot.sound`), exact theorem statements in `isp-hilbert-spaces/`, ALL other directories, non-`main` branches, open PRs, and author/org sibling repos in `anthropics/formal-math`.
   - Compare strictly on exact operator/proof-engineering terms vs `Foundation-0/ground0` Pure-`Init` Lean 4.36.0 discipline (zero Mathlib, zero `Classical.choice`) and `S263`/`S261 Arm 4` operator theory.
4. **`https://arxiv.org/html/2611.33353v1`**:
   - Fetch full title, authors, abstract, key theorems/algorithms/benchmarks, and outbound links (`SOP-18` depth 1->2, cycle-safe, public-only, ZERO CAPTCHA bypass!).

## Mandatory Turn-0 Interpositions (`SOP-16` & `SOP-19`)
- Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` (domain-stripped Stage-A primitives!) across ALL 7 pillars for EACH distinct portal cluster!
- Run Historical-Corpus Interposition (`SOP-16`) checking `Foundation-0/bayt-al-hikma`, `Foundation-0/incentre-lattices`, `Foundation-0/fractals`, `wall-breaker-adelic` (`continuum#33`), `math0`/`quotient-lp`, `S244/S260` `LatticeIsotropy`/`SchurLatticeUpgrade`, `S261` (`GLGaugeTheory`), `S263` (`PhysicsPack`). Enforce **Law 5 (Zero Smuggling, Own-Terms-First)** — explicitly flag false lexical matches (`NO_FORCED_BRIDGE`) alongside genuine exact-operator transfers!
- Steelman (`Law 2` + `SOP-12` + `SOP-22`) 2–4 concrete, falsifiable exact-operator experiments / Lean 4.36.0 formalization targets (with explicit controls, kill gates, and `ground0` applicability) unlocked by these portals!

## Output & Close (`SOP-17`)
- Write complete structured report to `$HOME/Projects/expedition/scratch/PORTALS_364_366_RH_FORMAL_0212.md` (run `audit-check <path> --safety-scan` to verify 0 secret leaks).
- Close via `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` summarizing `/02-12/` inventory, RH CoT exact-operator synthesis, `isp-hilbert-spaces` findings, `2611.33353v1` title/core result, top `SOP-19`/`SOP-16` hits, proposed falsifiable experiments, file path + SHA-256) + `swarm_wait` in the same final turn.
