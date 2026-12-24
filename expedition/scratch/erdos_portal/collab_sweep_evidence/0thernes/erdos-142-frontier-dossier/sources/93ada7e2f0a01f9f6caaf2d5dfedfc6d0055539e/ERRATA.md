# Canonical Errata, Corrections & Withdrawal Policy

This register records every post-release correction, retraction, and prior-art update for `0thernes/erdos-142-frontier-dossier` (mirroring cross-seat errata in `0thernes/erdos-142-atlas`). Historical commits are never silently rewritten; every correction is logged append-only here and in `CLAIMS.md`.

## Correction & Withdrawal Policy
- **Minor / editorial / metadata fixes:** Logged in `ERRATA.md` and `CHANGELOG.md` with a patch release tag.
- **Mathematical / formalization defects:** Immediately marked `retracted` or `corrected` in `CLAIMS.md`, `AUDIT_LEDGER_R7.md`, and `ERRATA.md` with a replacement proof or counterexample; never silently deleted.
- **External preprint repositories:** On venues supporting withdrawal without deletion (e.g., HAL, OSF, arXiv, ai.viXra), superseded versions carry an explicit withdrawal or revision notice pointing to the latest verified release tag and SHA-256 manifest.

## Logged Errata (All Closed as of `v2.1.0`)

| Erratum ID | Affected Wave / Artifact | Nature of Issue | Resolution & Status |
|---|---|---|---|
| `NE1` / `NE2` | Wave 2 local-only `SA_2` LP | Omitted lifted pair constraints; only checked 3-local Boolean atoms. | **Retracted & replaced** by exact `SoSBarrier.lean`, Wave 5–11 `SA_R2` (`14/14` certs through $N=40$), and companion atlas exact `Q6 = 6/13` (`v0.19.6`). |
| `NE3` | Wave 3 $N=7$ strict-SDP overstatement | Overstated strict PSD separation onset at $N=7$. | **Retracted & replaced** by exact kernel-checked `PsdSeparation.lean` (`T5.11`: exact onset $N = 15$, equality for $N \le 14$). |
| `E21` | `Base4Saturation.lean` upper constant | Unfinished prose constant on $s_3(N) \le C\sqrt{N}$. | **Closed** by `SaturationAsymptotics.lean` (`thm_5_17`: exact constant $2$, $s_3(N) \le 2\sqrt{N}$). |
| `E28` | OEIS license attribution | Missing explicit CC BY-SA 4.0 attribution for OEIS sequences. | **Closed** across `README.md`, `THIRD_PARTY_NOTICES.md`, `paper/`, and `CITATION.cff`. |
| `E29` / `OI32` | Decimal rounding direction | Decimal summaries of rational upper bounds must round outward. | **Closed** across all rational bounds in `paper/` and `CLAIMS.md`. |
| `E32` / `OI30` | `LratSoundness.lean` axiom prose | `v1.6.0` prose overstated zero-`Classical.choice` on `LratSoundness`. | **Closed** in `v1.8.0`: accurately reports standard `[propext, Classical.choice, Quot.sound]`, `0` forbidden axioms. |
| `E34` | `SA2DualSoundness.SA2Feasible` | Missing pair-lifted `ap2` constraints allowed `4N/7`. | **Closed** via `SA2FeasibleFull` in `SA2CertsKernel.lean` & `SheraliAdamsBarrier.lean`. |
| `LA-N1`–`LA-N5` | Literature & priority attributions | Elsholtz–Roth constant (`LA-N1`), Elkin/Green–Wolf lower-order credit (`LA-N2`), Raghavan unrefereed caveat (`LA-N3`), outward rounding (`LA-N4`), $\beta_3(39)$ exact `3/13` credit (`LA-N5`). | **All closed** in `v1.5.0`–`v2.1.0`. |
| `GR123` | Universal automaton state count | Early atlas text wrote $|V(k,D)| = I_k(2D)$ for general $k$. | **Closed**: proved exact $|V(k,D)| = I_k((k-1)D)$ (`C20`). |
| `ED-200` | `v1.9.1` `.tex` internal `Q6` contradiction & prose hype | `.tex` lines 109/143 still called `Q6` open despite abstract citing `6/13`; `.md` L445/L474 contained `"breakthroughs"`. | **Closed** in `v2.1.0`: synchronized with companion atlas `v0.19.6` exact `Q6 = 6/13`, removed hype phrasing, and eliminated all 18 Tectonic badness-10000 warnings. |

## 13 December 2026 · Zenodo release labels

GitHub releases published on 12 December 2026 after `v2.3.0` were archived on Zenodo as version `2.3.0` with the title "Erdős #142 Frontier Dossier with a power residual for progression-free sets". The root `.zenodo.json` at those tags still contained that version and title. Zenodo copies each key in `.zenodo.json` over the GitHub release metadata and ignores `CITATION.cff` when `.zenodo.json` is present, so the zip name kept the real tag while the record version did not.

| GitHub tag | Zenodo version DOI | Archived version label |
|---|---|---|
| `strict-growth-v1.0.0` | [10.5281/zenodo.25122848](https://doi.org/10.5281/zenodo.25122848) | `2.3.0` |
| `sp34-v1.0.0` | [10.5281/zenodo.25122901](https://doi.org/10.5281/zenodo.25122901) | `2.3.0` |
| `v2.6.0` | [10.5281/zenodo.25122942](https://doi.org/10.5281/zenodo.25122942) | `2.3.0` |
| `v2.5.1` | [10.5281/zenodo.25122950](https://doi.org/10.5281/zenodo.25122950) | `2.3.0` |
| `sp34-comparisons-v1.0.0` | [10.5281/zenodo.25122978](https://doi.org/10.5281/zenodo.25122978) | `2.3.0` |
| `interval-studies-v1.0.0` | [10.5281/zenodo.25122988](https://doi.org/10.5281/zenodo.25122988) | `2.3.0` |
| `tower-and-chords-v1.0.0` | [10.5281/zenodo.25122993](https://doi.org/10.5281/zenodo.25122993) | `2.3.0` |

Those published records are unchanged by the metadata correction in this repository. [v2.3.0](https://doi.org/10.5281/zenodo.25120975) and [v2.2.0](https://doi.org/10.5281/zenodo.25120448) were archived with version labels that match their tags. The concept DOI [10.5281/zenodo.24851291](https://doi.org/10.5281/zenodo.24851291) resolves to the latest archived release. `.zenodo.json` no longer contains a `version` key, so a later GitHub release keeps its tag. A new release is required before Zenodo will mint a record under that rule. This does not change any mathematical claim, and Erdős #142 remains open.

## 11 December 2026 · P9, external preprint statement

In [Raghavan v3](https://arxiv.org/pdf/2603.27045v3#page=19), the smoothing assertion in Theorem 4.9 fails for a singleton translated away from zero. [P9](lab/p9/README.md) gives the exact example, a difference-kernel repair and a proposed numerical estimate. The objection is local to the stated lemma. The status of the unrefereed analytic proof is paper-only. Kıral S28 was withdrawn on 2 December 2026 and is excluded from the active bounds.
