# Draft Publication-Grade AlphaXiv Paper #3: All-r Fuss–Catalan Quasimodular Tower & Weierstrass–Eisenstein p² Cusp-Form Congruences (+ Log Paper #1 Live Publication)

## Step 0 — Log Paper #1 Live Publication in `AUDIT_LOG.md`
Append ONE clean row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`:
- `ALPHAXIV-PAPER-1-PUBLISHED`: `Complete Classification of a Two-Parameter Family of Binomial Supercongruences Modulo p^{3r}` (v3.1, `tectonic 0.15.0` `13p`, `pdfId: b6f94b4c-3106-4f28-88be-d78c8e97d6e6`, SHA-256 `84ad11776777...`, blinded `PASS` `0` blocking/`0` minor) PUBLISHED LIVE at `https://www.alphaxiv.org/abs/2612.binomial-supercongruences-mod-p3r-classification`.

## Step 1 — Read Primary Verified Sources (Zero Invention!)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first so all prose matches Raz's direct, causally dense register (British spelling where natural, zero stock intros/cliches, zero internal IDs like `Track S*`/`SOP-*`/`EXP-*`/`PQ-*`, zero `[REDACTED_SECRET:unix_home_path]` host paths, zero AI/vendor/CLI names in the blinded manuscript body).

Read the EXACT verified primary formalization & prose sources on disk / git (checkout `Foundation-0/math0` branches read-only into `/var/tmp/math0_allr_paper_src` if not already present):
1. `Foundation-0/math0` branch `palomar/all-r-fcq` (HEAD `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6`) — READ `README.md`, `formalization.yaml`, `Challenge.lean`, and the Lean modules carefully! Pay strict attention to ALL THREE precision scopes already verified in `bb2f250e`:
   - Completed algebra $\mathbb{Q}[[E_2, E_4, E_6]]$ vs bounded-weight quasimodular ring
   - Fuss–Catalan = $q$-series constant term at $q=0$ (e.g. $C_3(0)=1$), explicitly distinct from `QPoly.weightProj 0` $= 25/24$
   - $\beta_k(r)^{k-3}/(k-3)!$ valid for $k \ge 3$, with the single-root claim restricted strictly to $k \ge 4$
2. `Foundation-0/math0` PR `#112` (Weierstrass–Eisenstein Exponential + All-Primes $p^2$ Cusp-Form Congruence, `107` Lean theorems) — inspect the actual branch/files so every theorem name, scope, axiom set, and prime/weight hypothesis is 100% verbatim-accurate!
3. Proper credit & citations:
   - Paul D. Hanna (June 2022 OEIS A355350 & A355360 conjectures)
   - Lucas Daniel Flowers (Purdue University, `github.com/lflowers01/oeis-a355350`, Lean 4 resolution of sibling OEIS A355350 $r=0$ that catalyzed our all-$r$ Lagrange-inversion / Burgers–quasimodular unification)
   - **MANDATORY LIVE BIBLIOGRAPHY CHECK:** Verify EVERY arXiv ID you cite in `references.bib` against `https://export.arxiv.org/api/query?id_list=<id>` (never rely on memory for arXiv IDs!).

## Step 2 — Draft `paper.tex`, `paper.md`, `references.bib`, `METADATA.json` & Compile via `tectonic`
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/`:
1. `paper.tex` (`amsart`, crisp publication-grade LaTeX, author `Ahraz Arifuddin`, clear theorems/propositions/conjectures separated strictly, exact Lean module/theorem counts & axiom disclosures, exact computational evidence tables, zero host paths, zero internal IDs, zero AI/vendor/CLI names).
2. `references.bib` (100% live-verified citations).
3. `paper.md` (mirroring `paper.tex` faithfully).
4. `METADATA.json` (`title`, `version: "v1.0"`, `author: "Ahraz Arifuddin"`, `abstract`, `msc2020`, `keywords`, `files`).
5. Compile `paper.tex` using `/var/tmp/tectonic_bin/tectonic` (or `$HOME/.local/bin/tectonic` — check where your previous run installed `tectonic 0.15.0`!) into `paper.pdf` and verify:
   - `tectonic` exit code `0`, `?? = 0`, `[?] = 0`, `Undefined = 0`, `0` raw `\cite` leaks, `0` `/home/` host paths, `0` internal IDs, `0` AI/vendor/CLI names.
   - Run `$HOME/.local/bin/aletheia audit-check` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/`.
   - **DO NOT upload to AlphaXiv yet** — we will run a blinded cross-family `qwen4-max` audit on it first before uploading and publishing!

## Step 3 — Write Receipt
Write a compact `<= 22`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_allr_fcq_draft_receipt.txt` with exact title, page count, PDF byte size, live-verified arXiv IDs used, exact Lean theorem/axiom counts cited, `audit-check` result, and confirmation that Paper #1's live URL was logged in `AUDIT_LOG.md`.
