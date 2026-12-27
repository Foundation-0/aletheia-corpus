# *lifting the cat* (v1.0.1) — Publication, Pure-Kernel Lean 4 Proof Spine & Bare-Silicon Receipts

**Monograph:** *lifting the cat: closed-glean training, verifiable reinforcement learning, and jolt inference in pure softspace*  
**Author:** Merlin Numa (Aquarius Lab / Colony Technology)  
**Edition:** `v1.0.1` (December 2026) · **License:** Apache-2.0

This repository bundles the complete peer-review and Zenodo archival verification package for **v1.0.1** of *lifting the cat*:

1. **`paper/` — Compiled Monograph, Manuscript & Vector Plates**
   - `paper/lifting-the-cat-merlin-numa.pdf` — Classic white `6×9 in` dense-plates trade monograph (`SHA-256: 8950b94443672e508b7ecba7155cc95b6db02168c78767473ddf564e34c1e30d`)
   - `paper/lifting-the-cat-merlin-numa-cream.pdf` — Archival cream edition (`SHA-256: 95e1665c094783cec1a335e684db95c494fb94bbd41029ce986fa52d57530b3e`)
   - `paper/lifting-the-cat-merlin-numa.epub` — EPUB 3 edition (`SHA-256: 284223bffe34fcf63d384588be2a4bf9928b14d683c01950724d8c3b3c90e70b`)
   - `paper/manuscript/`, `paper/plates/` (13 vector SVG/PDF plates + cover), `paper/metadata.yaml`, and `paper/softspace-ai-stack-scribed-receipt.json` (`0` editorial airblender violations)
2. **`proofs/` — Pure-Kernel Lean `4.37.1` / `4.35.0` Proof Spine & Closed `glean 0.10.1` Worlds**
   - **`328`** verified `.lean` / `.glean` modules across all 19 core repositories (`archon-pulsar`, `pure-softspace-ai-training`, `glean`, `glean-train`, `glean-deck`, `glean-codec`, `glean-revact`, `glean-jolt`, `glean-hologlyph`, `softspace-local-ai`, `sovereign-harness`, `swarmchamber`, `swarmchamber-glean`, `softnet`, `highwayman`, `jolt`, `pulsar`, `pbit`, `qbit`)
   - **`154/154`** standalone pure-kernel Lean `4.37.1` proof modules verified live under `lean -DwarningAsError=true` with **`0 sorry`**, **`0 sorryAx`**, **`0` custom axioms**, **`0 native_decide`**, and **`0 Mathlib`**
3. **`receipts/` — Bare-Silicon Hardware & Cryptographic Audit Receipts**
   - **`253`** hardware receipts (`archon-pulsar@aad109c`, `pure-softspace-ai-training@3e1f502`, `glean-train@6529226`, `glean-deck@0138e2f`, `glean-codec@3438459`, `sovereign-harness@888f880`, `swarmchamber@c024823`, `softspace-local-ai@aafe587`, `softnet`, etc.), including live RTX 3070 `sm_86` composed steps (`2.297 ms`, `253.06` raw / `312.19` pure K-loop TOPS, `0.337 ms` 3-tier funnel LM-head), live `134M/328M/942M` held-out A/B gates (`6/6 PROMOTE`, `0.000000` 3-hop homotopy jump, `0` `N5` rollback bit errors), `100,000`-peer `softnet` receipts, and `SoftspaceOracle v7` (`10000 bp`) seals
4. **`manifests/` — Cryptographic SHA-256 Binding & Zenodo Metadata**
   - `manifests/LEAN_MANIFEST_SHA256.txt`, `manifests/RECEIPTS_SHA256.txt`, `manifests/PUBLICATION_MANIFEST_SHA256.txt`
   - `manifests/v1.0.1_pdf_reference/` — exact archival manifests hashed on page 4 of the monograph (`RECEIPTS_SHA256.txt` `6d3a8235...`, `LEAN_MANIFEST_SHA256.txt` prefix `167e8da099511597`)
   - Root `CITATION.cff` and `.zenodo.json`

---

## Zero-Cloud Verification (One Command)

```bash
# 1. Verify every SHA-256 manifest, pure-kernel Lean hygiene (0 sorry / 0 custom axioms / 0 Mathlib),
#    and live-compile all 154 standalone pure-kernel Lean 4 proof modules (-DwarningAsError=true):
python3 -B -O scripts/verify_publication_bundle.py

# 2. Or check SHA-256 manifests directly with GNU coreutils:
sha256sum -c manifests/PUBLICATION_MANIFEST_SHA256.txt
sha256sum -c manifests/LEAN_MANIFEST_SHA256.txt
sha256sum -c manifests/RECEIPTS_SHA256.txt
```

---

## Key Verified Bare-Silicon Highlights (`v1.0.1` / `archon-pulsar@aad109c`)

| Domain | Verified Bare-Silicon Receipt |
| :--- | :--- |
| **Closed-World Compilation (`glean 0.10.1`)** | `37/37` closed worlds, `9,782` `LOP3.LUT`, `260,849 B` `0`-import `wasm32`, `294/294` zero-spill CUDA kernels (`sm_86 <= 40` regs, `0` FMA, `0` `sm_75 LDGSTS`) |
| **Sub-3B Composed Training (`1× RTX 3070`)** | `2.297 ms` composed `2.85B` step (`1,782,929` step tok/s), `253.06` raw E2E / `312.19` pure K-loop TOPS, `0.337 ms` Fwd / `0.947 ms` Fwd+Bwd 3-tier `IMMA.SP` funnel LM-head (`0 B` HBM logits, `3.71e-7` max err) |
| **Homotopy, Koopman & Live A/B Gates** | 4-stage `134M → 328M → 942M → 2.85B` (`2.5835×` FLOP cut, `1,000/1,000` `0`-jump & `_back`), `862.32 Gevals/s` Koopman `rungs` Leap (`0` `N5` rollback errs), `8.71× → 8.79× → 9.89×` live held-out A/B (`100.0%` AST `pass@1`) |
| **Zero-Double-Counting Wall-Clock (`2.85B`)** | `100%` local `$0`: `5.76 h` (`22B`) / `25.65 h` (`100B`) / `63.92 h` (`250B`); `8× B200` burst (`0.961×` DP, `8.25–8.70 min` fixed phases): `10.9 min` (`$1.44–$2.01`) / `18.5 min` / `33.2 min` (`$16.3–$22.9`) |
| **Exascale `220,000 GB300` Projection (`3.6T k=2`)** | `58.3 min` conservative (`0.971 h`, `494×` vs SpaceX `480 h`) / `35.3 min` Koopman-assisted (`816×`) *(analytical projection grounded in bare-silicon receipts + published GB300 specs)* |
| **Jolt & Pulsar Inference (`1× 8 GB RTX 3070`)** | `1T`-token `O(1)` context in `56.88 MiB` GPU KV (`qwen4-35b-a3b`, `0.31 ms` `#999.9B` recall), `510.3 GB` `deepseek-v4.1-flash` (`18,374.6 tok/s` prefill, `0.83–1.66 GB` VRAM), `2.8T` `kimi-k3.1-pro` (`6.68 GB` VRAM, `7.79 h` `0 B` HDD soak) |

## Citation

See [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json).
