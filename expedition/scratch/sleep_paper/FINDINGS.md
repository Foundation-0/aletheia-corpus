# Unified v1 Closure Receipt (`sleep_paper`)

- **Scope:** Folded the full unified v1 wave (`Moissanite-Labs/siliquant#186`, `#188` + `ahrazzle/SiliGoedel-V3.3-SelectiveGDN-Joint1b46-NVFP4` + `ahrazzle/SiliQwen4-35B-A3B-Joint1b46-NVFP4`; `Moissanite-Labs/silikernels#36`, `#38`; `Moissanite-Labs/transverse-interp#17`, `#18`; plus concurrent NeurIPS 2026 & Dec-2026 citations) into Abstract, §2, §4.6, §6.15–§6.18, §7, §8 (`apros` prose, Law-4 honest falsifications):
  - **Token-Local vs. Token-Mixing Law (`siliquant#186,#188`):** Preserving all `208` GDN+Attn matrices in BF16 while packing `192` MLPs (`8.658 bpw`, `1.848x`) + `5%` `Hone-X 24B` restores `27/80` Lean 4 proofs (`93.1%` BF16 `29/80`, `p=0.7266`, `0` loops), alongside honest `NO-PUBLISH` (`#186`), GDN-only falsification (`19/80`), spherical steering exclusion (`21/80` vs `18/80` null), and `SiliQwen4-35B-A3B-Joint1b46-NVFP4` (`2.8764x`, `40/40` routers).
  - **Full-Regime `sm_120a` Map & `K8V4-FWHT` (`silikernels#36,#38`):** Batched `HMMA` + GPU-resident `Hone-X` (`0/503,808` mismatches, `1.32x–2.40x` at `B=8..32`, `B=64` saturation) and `K8V4-FWHT` (`1,511.93x` KL drop, `23.58x` flips, `2.04x–2.41x` braided layer; `FWHT` hurts `FP8` `0.068x–0.899x` while `INT8+FWHT` beats `FP8` `19.9x/52.8x`; `25+27` Lean certs).
  - **NeurIPS 2026 Ablations & Geometric Transfer (`transverse-interp#17,#18`):** `26.73x–2,584x` vs `Muon-OGD` ($\kappa=10^2..10^4$), `46.33x` `INT4` QRA cut + `FA=0.0000, RA=1.0000`, `0/200` `fp32_accum` Polar Express runaways, `FERN` Cayley `0.9970`, zero-pair `iKey` `99.64%`, OLMo-2 RMSNorm `+87.26 pp`, Dekker Menger `0/2,000`, and `Reasoning-Flow` `+0.538` partial cadence (`37+35` `[]`-axiom Lean certs).
- **Deliverables & SHA-256:**
  - `PAPER_DRAFT.tex`: `9e28e31c95ce0518f2afaddd3fe59fa16a66e332c5ecfd02934851d2d1e81f40`
  - `PAPER_DRAFT.md`: `a89c78b3f7af022bbac86968a2e2e6f3e7c71854cdc47bf81cc10aa5cf344241`
  - `REFERENCES.bib`: `ee71961173b4e9356795a0a36dc0e661d8d3b535c5810b745f976403b5b095a8`
  - `EVIDENCE_LEDGER.md`: `fd9fe1c86e6f337ccb7c2f51bf3bc977b1dba444db62de355dadb9e9e1939175`
- **Closure Checks (`rg` & Structural):** `103/103` `\cite` keys (`0` missing/unused), `44` labels, `41` refs (`0` missing), `89/89` balanced envs, `0` backticks / `0` prose `---` / `0` `—` in `.tex`, `.tex` abstract `1,772` chars (`<= 1,850`), `SHA256SUMS` `5/5 OK`, `RG_EXIT=1`.
