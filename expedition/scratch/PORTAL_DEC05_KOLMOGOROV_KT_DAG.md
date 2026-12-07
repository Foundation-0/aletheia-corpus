# Portal Dec-05 Nested-Link DAG & License Audit — Kolmogorov / KT / Physics Complexity (`SOP-18` / `SOP-9` / `SOP-10`)

- **Date (UTC):** `2026-12-05`
- **Scope:** Live public HTTP fetch of `3/3` root portals (Depth 0) + cycle-safe triage of high-signal outbound links (Depth 1 -> Depth 2, public-only, zero CAPTCHA/paywall bypass).
- **Quarantine Policy (`SOP-9`):** Repositories with `spdx: NONE` (`license: null`) are strictly **QUARANTINED** (`0` code copied or derived; public API metadata & scholarly citation only). Dual code/data licenses reporting GitHub `NOASSERTION` were individually inspected at `/license` and verified verbatim.

---

## 1. Depth 0 — Root Portals (`3/3` HTTP `200 OK`)

| ID | Root URL | HTTP | Bytes | Title & Author | Primary Cluster |
|---|---|---:|---:|---|---|
| **P1** | `https://arxiv.org/html/0704.1147v1` | `200` | `274,965` | *Information, complexity, brains, and reality (Kolmogorov Manifesto)* — Giulio Ruffini (`2007-04-09`) | KT Origin Manifesto (2007) |
| **P2** | `https://www.giulioruffini.com/kt/` | `200` | `25,222` | *Kolmogorov Theory* (complete 2007–2026 bibliography, `27` papers/preprints + code/Lean links) — Giulio Ruffini | Ruffini KT Corpus (`2007–2026`) |
| **P3** | `https://ericelmoznino.github.io/blog/2026/11/27/laws-of-physics-and-kolmogorov-complexity/` | `200` | `63,940` | *Why the Laws of Physics Matter to Kolmogorov Complexity* — Eric Elmoznino (`2026-11-27`) | Physical Grounding of Reference UTM & Invariance |

> **Cycle Collapse Note:** Root **P1** (`arXiv:0704.1147v1`) is also the first chronological entry linked from Root **P2** (`giulioruffini.com/kt/`); cycle closed cleanly at Depth 1.

---

## 2. Cycle-Safe Outbound Link DAG (Depth 0 -> Depth 1 -> Depth 2)

```text
[D0: P1 https://arxiv.org/html/0704.1147v1 (Ruffini 2007 Manifesto)]
  ├─[D1] https://arxiv.org/abs/0704.1147v1                       (Abstract; arXiv perpetual non-exclusive license)
  ├─[D1] Citations (classical): Li & Vitanyi (1997), Chaitin (1995), Barbour (1999), Deutsch (1997),
  │       Israeli & Goldenfeld (2004 PRL 92:074105, CA coarse-graining), Lloyd (2002 quant-ph/0110141),
  │       Bailey-Borwein-Plouffe (1997 BBP pi digit extraction), Massimini et al. (2005), Cover & Thomas (1991)
  └─[D1] Cycle back to P2 (first listed paper on giulioruffini.com/kt/)

[D0: P2 https://www.giulioruffini.com/kt/ (Ruffini KT Index, 27 papers 2007-2026)]
  ├─[D1] https://arxiv.org/abs/0704.1147                         (-> P1, cycle closed)
  ├─[D1] https://arxiv.org/abs/0903.1193                         (Reality as Simplicity, 2009)
  ├─[D1] https://arxiv.org/abs/1612.05627                        (Models, Networks and Algorithmic Complexity, 2016)
  ├─[D1] https://arxiv.org/html/2510.10300v3                     (HTTP 200, 686 KB; The Algorithmic Regulator, Oct 2025/2026)
  ├─[D1] https://arxiv.org/html/2510.10586v1                     (HTTP 200, 307 KB; Compositional Symmetry as Compression: Lie Pseudogroups)
  ├─[D1] https://doi.org/10.5281/zenodo.21008868                 (CC-BY-4.0, 2026-11-21; WP0195: A Lean 4 Formalization of KT)
  │       └─[D2] https://github.com/giulioruffini/KTAIT          (Apache-2.0, Lean v4.31.0 + Mathlib; 79 Lean files / 19,265 LoC; 0 sorry; 0 custom axioms; 7 branches)
  ├─[D1] https://doi.org/10.3390/e28101090 / zenodo.21008465     (CC-BY-4.0, 2026-09-29; WP0007: Algorithmic Emergence, Entropy 28:1090)
  │       └─[D2] https://github.com/giulioruffini/WP0007-algorithmic-emergence (Dual Apache-2.0 code + CC-BY-4.0 data; exact glider & ECA verifiers)
  ├─[D1] https://doi.org/10.3390/e28111182 / zenodo.21840363     (CC-BY-4.0, 2026-10-22; WP0203: Good Algorithmic Regulator 4-ledger balance, Entropy 28:1182)
  ├─[D1] https://doi.org/10.5281/zenodo.21976830                 (CC-BY-4.0, 2026-08-17; WP0218: Algorithmic Localization under reversible dynamics)
  ├─[D1] https://doi.org/10.5281/zenodo.22084394                 (CC-BY-4.0, 2026-08-24; WP0222: From Kolmogorov to Free Energy: AIT/MDL/Bayes/FEP)
  ├─[D1] https://doi.org/10.5281/zenodo.22033426                 (CC-BY-4.0, 2026-08-20; WP0216: Pattern, Persist! review)
  ├─[D1] https://doi.org/10.5281/zenodo.21008860                 (CC-BY-4.0, 2026-06-28; WP0191: Reach, Regulation, and Death in Game of Life)
  └─[D1] https://github.com/giulioruffini                        (Author profile; 27 public repos triaged below)
          ├─[D2] giulioruffini/WP0215-brain-simulation-preservation (Dual Apache-2.0 code + CC-BY-4.0 data)
          ├─[D2] giulioruffini/WP0184-infraslow-bold-connectivity   (Dual Apache-2.0 code + CC-BY-4.0 data)
          ├─[D2] giulioruffini/LaNMM_predictive_coding_paper        (MIT)
          ├─[D2] giulioruffini/StarLZW                              (GPL-3.0 — copyleft flagged)
          └─[D2] giulioruffini/Compositional-NNs (+ 14 others)      (license: NONE — STRICTLY QUARANTINED)

[D0: P3 https://ericelmoznino.github.io/blog/2026/11/27/laws-of-physics-and-kolmogorov-complexity/]
  ├─[D1] https://ericelmoznino.github.io/blog/2025/08/18/defining-compositionality/ (HTTP 200, 118 KB; K(m_x | m_{x_a}, m_{x_b}) > 0)
  ├─[D1] https://github.com/EricElmoznino                        (Author profile; high-signal public repos triaged below)
  │       ├─[D2] EricElmoznino/iclr2027-complexity-and-physics-blogpost (MIT; ICLR 2027 blogpost track submission of P3)
  │       ├─[D2] EricElmoznino/complexity_compositionality              (MIT; ICML 2025 arXiv:2410.14817 code)
  │       ├─[D2] EricElmoznino/defining_and_generating_compositional_structure (MIT; two-part + conditional coding estimator)
  │       ├─[D2] EricElmoznino/prequential_coding                       (MIT; PyTorch/JAX prequential coding length)
  │       └─[D2] EricElmoznino/EricElmoznino.github.io                  (license: NONE — STRICTLY QUARANTINED)
  └─[D1] Key Cited Preprints (arXiv API verified):
          ├─ arXiv:2304.05366v3 (Goldblum et al., ICML 2024: NFL, Kolmogorov Complexity & Inductive Biases)
          ├─ arXiv:2503.02113v2 (Wilson, ICML 2025: Deep Learning is Not So Mysterious)
          ├─ arXiv:1802.07044v5 (Blier & Ollivier, NeurIPS 2018: Description Length of Deep Learning Models — prequential)
          ├─ arXiv:1210.7439v2  (Deutsch 2013: Constructor Theory)
          ├─ arXiv:1501.00601v3 (Ozkural 2015: Physical Completeness & Objectivity of Induction)
          ├─ arXiv:cs/0009001v3 (Soklakov 2000: Complexity Analysis for Algorithmically Simple Strings)
          └─ arXiv:2410.14817   (Elmoznino et al., ICML 2025: A Complexity-Based Theory of Compositionality — via D2 README)
```

---

## 3. Linked Public GitHub Repository Audit Matrix (`SOP-9`)

All `12` high-signal public repositories audited live via `gh api` (`private == false` on `12/12`; `0` private repos touched; `0` unlicensed code copied).

| Repo | Source Portal | `private` | GitHub SPDX / Verified License | `SOP-9` Policy | Default Branch | Non-Default Branches | Open PRs | Pushed (UTC) | High-Signal Findings |
|---|---|---:|---|---|---|---|---:|---|---|
| `giulioruffini/KTAIT` | P2 (`D1->D2`) | `false` | **`Apache-2.0`** | **OSI-CLEAR** | `main` | `6`: `round1-repairs`, `wp0004-operational-algebra-20261105`, `wp0215-implemented-structure`, `wp0215-informational-self-model-20261108`, `wp0215-program-generator-20261023`, `wp0255-closure-symmetry-20261103` | `0` | `2026-11-21T19:14Z` | `79` Lean `v4.31.0`+Mathlib files (`19,265` LoC), `0` real `sorry`, `0` custom `axiom` decls; Level-1 `AITFrame` + `ToyModel` + `BadStatements` + `RegulationBalance` + `Localization` + `SymmetryCompression` + `AlgorithmicEmergence` |
| `giulioruffini/WP0007-algorithmic-emergence` | P2 (`D1`) | `false` | `NOASSERTION` -> **Verified Dual `Apache-2.0` (code) + `CC-BY-4.0` (data/docs)** | **OSI-CLEAR (code)** | `main` | None (`[main]`) | `0` | `2026-09-29T09:40Z` | Zero-dep Python verifier (`reproduce.py`, `MANIFEST.sha256`): exact glider two-part amortization (`18,951` acq, `21` vs `86` bits/run, `292`/`294` break-even/margin) & ECA Rule 128 (`+210/+240` bits) vs Rule 182 (`-26,097/-27,200` bits) |
| `giulioruffini/WP0215-brain-simulation-preservation` | P2 (`D2`) | `false` | `NOASSERTION` -> **Verified Dual `Apache-2.0` (code) + `CC-BY-4.0` (data/docs)** | **OSI-CLEAR (code)** | `main` | None (`[main]`) | `0` | `2026-11-14T18:28Z` | Companion code (Python/C/Lean) for brain-simulation structural preservation |
| `giulioruffini/WP0184-infraslow-bold-connectivity` | P2 (`D2`) | `false` | `NOASSERTION` -> **Verified Dual `Apache-2.0` (code) + `CC-BY-4.0` (data/docs)** | **OSI-CLEAR (code)** | `main` | None (`[main]`) | `0` | `2026-12-04T14:44Z` | Neural mass model BOLD connectivity Python companion |
| `giulioruffini/LaNMM_predictive_coding_paper` | P2 (`D2`) | `false` | **`MIT`** | **OSI-CLEAR** | `main` | `1`: `julia-implementation` | `0` | `2026-02-25T11:32Z` | Laminar neural mass model predictive coding / CFC notebooks |
| `giulioruffini/StarLZW` | P2 (`D2`) | `false` | **`GPL-3.0`** | **COPYLEFT-QUARANTINE** (no code copy into Apache/MIT repos) | `Python3` | None (`[Python3]`) | `0` | `2022-12-21T08:50Z` | LZW EEG complexity notebook |
| `giulioruffini/Compositional-NNs` (+ `giulioruffini-dot-com-site`, `NMM2-TMS`, `EMOD1`, etc.) | P2 (`D2`) | `false` | **`NONE`** (`license: null`) | **STRICTLY QUARANTINED** | `main` | None | `0` | `2026-03-15T17:14Z` | No SPDX license; zero code inspected or copied |
| `EricElmoznino/iclr2027-complexity-and-physics-blogpost` | P3 (`D2`) | `false` | **`MIT`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-12-03T04:31Z` | ICLR 2027 Blogpost Track staging repo for P3 |
| `EricElmoznino/complexity_compositionality` | P3 (`D2`) | `false` | **`MIT`** | **OSI-CLEAR** | `main` | `1`: `real_languages` | `0` | `2025-06-26T15:06Z` | ICML 2025 (`arXiv:2410.14817`) representational compositionality + prequential/VQ-VAE configs |
| `EricElmoznino/defining_and_generating_compositional_structure` | P3 (`D2`) | `false` | **`MIT`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-10-13T20:29Z` | Empirical two-part + conditional compressor estimator (`two_part_codes/`, `conditional_compressors/`) for `K(m_x \| m_{x_a}, m_{x_b})` |
| `EricElmoznino/prequential_coding` | P3 (`D2`) | `false` | **`MIT`** | **OSI-CLEAR** | `main` | None (`[main]`) | `0` | `2026-01-15T09:13Z` | PyTorch & JAX prequential coding length library (Blier-Ollivier computable MDL proxy) |
| `EricElmoznino/EricElmoznino.github.io` | P3 (`D2`) | `false` | **`NONE`** (`license: null`) | **STRICTLY QUARANTINED** | `master` | None (`[master]`) | `0` | `2026-11-27T16:01Z` | Personal site repo without SPDX license; only public rendered HTML of P3/D1 blog read |
