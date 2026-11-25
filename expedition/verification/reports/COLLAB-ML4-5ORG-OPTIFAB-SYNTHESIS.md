Read complete: `spliceware_weft_deep_excavation.md` (172 L), `weft_loom_data_and_mcproof_mining.md` (245 L), `frontier_portals.md` tail (Portals 104–107), plus S98/S100/S101 REPORTs to confirm current track coverage. Synthesis below. All claims anchored to the sources above; nothing here modifies the repo.

---

# Alternating-Architecture Synthesis: 5-Org Convergence → `aska-physical/optifab`

## Coverage baseline (what S98–S103 already own)

| Track | Owns | Explicitly not covered |
|---|---|---|
| S98 | `zone-canon-v1` profiles + Rust parity, R10+/R11 Lean gates, C2 rational gates, verifier-owned 2-tier anchors, safetensors pre-zero overflow, RMSNorm sandwich proofs | No *composed* static-proof × runtime-receipt × holdout operator; no live GPU measurement |
| S99 (in progress) | optifab Issues #3–#14 intake | No exact digital-certificate → physical-geometry operator |
| S100 (frozen) | tokenizer/ABIOS/8-glyph surgery, M1-Max `aletheia handoff` manifests | Representation-vs-readout gauge gap unquantified as an operator |
| S101 | Bend2 `bendtt.lean` audit, sm_86 PTX/SASS determinism, `loom` PCIe cliff | No cross-device bit-identity of *quantized weights* on the wire |
| S102/S103 | MaleCNS tomography; exoplanets audit | Neither feeds a fab constraint map |

## Bottleneck 1 — Formal-verification ↔ runtime: the un-composed triple gate (legality × receipt × holdout)

**Operator map (not vocabulary):** three operators that do not commute:
- `StaticProof`: `Γ ⊢ t : T` kernel-checked in Lean 4.36.0 (`#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, `rc=0`) — e.g. `bendtt.lean` (227 thms) or S98's 19/19.
- `Receipt`: `SHA-256("WEFT-IC-EXEC-V2:" ‖ initial_bcp ‖ steps_json ‖ final_bcp)` (weft `C3`/`WEFT-T5`, PR #227).
- `Holdout`: `L_holdout(W')` on sealed private set.

Observed non-commutativity: `[StaticProof, Holdout] ≠ 0` — weft#160: 178 empty-axiom Lean-proved controller edits still regressed held-out cost (1149→1216, 884→949); mcproof PR #3 Phase 5: `P2-B` passed all proof/receipt gates yet scored 2/48 val, **0/96 sealed holdout**, and T-C1: ≥99.85% CPU subspace alignment → **0.0% live triple-pack retention**. Nobody has measured the *joint* gate `StaticProof ∧ Receipt ∧ Holdout ≥ baseline + margin` as one operator.

**Falsifiable benchmark (3-node):**
- M1 Max 64 GiB: run Qwen3.5-4B Q8_0 via `llama-server`, generate K=48 candidate edits; each must carry all three artifacts; record `(legal, receipt_ok, holdout_score)`. Falsifiable claim: `count(legal ∧ receipt ∧ holdout ≥ B0) = 0` reproduces the kill boundary with exact binomial CI on `P(utility | legality)`.
- RTX 3080 8 GiB: close **T-C5**, which was analytical-only (4.9753 GiB Linux / 6.1753 GiB WDDM, never NVML-measured): run the same triple-pack routing under live NVML and require `cuda Used MiB` pinned ≤ 8192 and `step0` retention > 0. Pass = measured, not projected.
- Lightweight Linux: pure-ℤ/ℚ replay of all three artifacts (S98 oracle), 0-byte drift.

## Bottleneck 2 — Kernels/wire: `RAM == WIRE == HASH` broken at cross-device quantization

**Operator map:** `H ∘ S ∘ Q` where `Q`: weights → BlockH4/A16 integer decode (S73/S86, zero-LUT), `S`: explicit little-endian pack (`bcp_codec.py`/`slab_wire.py`), `H`: SHA-256. Non-commutativity: `[Q, S] ≠ 0` when floats serialize before integer rounding; `H` is not avalanche-safe in spliceware v3 (`arx_permute` L76–88: zero cross-lane diffusion, one flipped input word touches only 25% of digest bytes) and v1/v2 sponge has capacity 0 + host endianness; `hampack` 30.6 MB LUT breaks locality on 4 MiB L2 (7.65×). weft#180 digest drift `51144e0a` vs `afb0c3e3` is the live instance. S98 fixed *JSON* canonicalization; S101 fixed *SASS*; no track pins the *quantized-weight digest across three devices*.

**Falsifiable benchmark (3-node):**
- All 3 nodes: decode the same Qwen2.5-0.5B Q8_0 GGUF through zero-LUT BlockH4, `struct.pack('<...')` the slabs, SHA-256. Pass criterion: **3/3 identical digests** (cross-device bit identity).
- Avalanche arm (any node, CPU): flip each of 8 words of a 1,088-byte Cell; require ≥50% of output bytes change per flip. v3 ARX fails by construction (≤25%); zero-diffusion-free ARX passes.
- RTX 3080: LUT vs zero-LUT decode of the same slab; require zero-LUT ≥ LUT throughput and no 7.65× L2-overflow cliff (predicted from 30.6 MB / 4 MiB).

## Bottleneck 3 — Digital-certified graph → 3D-physical fab (the optifab seam)

**Operator map:** certified exact-rational graph `G=(V,E,w)`, `w ∈ ℚ`, with Lean cert + receipt (S84 K16 mesh, S102 MaleCNS integer synapses) → embedding `φ: V → ℚ³` subject to printer constraints: min feature `δ ≥` nozzle/resolution, overhang `θ ≤ θ_max`, support-free. Distortion operator: `D(φ) = max_{uv∈E} | ‖φ(u)−φ(v)‖ − w_uv |`. Falsifiable obstruction form: if no `φ` satisfies `D(φ) ≤ ε ∧ support(φ)=∅`, produce a **Farkas certificate over ℚ** (real dual witness — not weft PR #182's hardcoded `(0,1)`, which is exactly the hollow-witness defect class).

**Falsifiable benchmark (lightweight Linux node, CPU-only):**
- Input: exact MaleCNS subgraph (or K16 mesh) with integer synapse weights from the pinned `.feather` layer (read-only, outside `expedition/`).
- Output: `φ` with `D(φ) ≤ ε` for stated `ε`, 0 support violations, plus a pure-`Init` Lean 4.36.0 theorem that the certificate replays (`rc=0`, `#print axioms`). Fail = either distortion > ε or a verified Farkas obstruction proving no such `φ` exists below `δ`. Either outcome is a falsifiable result feeding `aska-physical/optifab` Issue-track #14 with an exact operator instead of prose.

## CS-03 (language smuggling) & over-coupling risks in the 5-org roadmap

1. **Digest-identity smuggling (live instance, W8-OBS-1):** `mde#8` (`ensure_ascii=False`, `|n| ≤ 2^53−1`, no depth caps) vs `mcproof PR #3` (`ensure_ascii=True`, floats allowed) vs `mcproof PR #17` (signed 64-bit) vs Zone-B (256-bit/78-digit + depth/node caps) all get called "canonical JSON" in roadmap prose. Calling SHA-256 receipts "identical across orgs" without a pinned profile ID is CS-03. S98's `zone-canon-v1` cures it — but only if every cross-org receipt names its profile (`b"zone-canon-v1:ascii:"` etc.). Risk: any new org joining optifab convergence silently picks a fourth profile.
2. **Single-profile over-coupling:** S98 couples all five orgs to one canonicalization spec; the `0x7F` DEL divergence (raw `\x7f` vs `\u007f`) already bit once. Any profile edit is a 5-org coordinated migration — keep profiles content-addressed and versioned, never edited in place.
3. **"Verified" conflation:** Bend 2's `bendtt.lean` is kernel-proved, but the 13,395-line TS translator/parser around it is unproved (WONTFIX) — so end-to-end "Bend 2 verified" smuggles the unproved layer. Same for `mcproof` PR #3's reliance on an *external* `soko` dynamic import instead of self-contained fail-closed rules (now closed by R11 in `aletheia#34`, but any roadmap step that outsources the gate re-opens it).
4. **Tier-2 coupling:** the S97 cure (verifier-owned `ancestor_b` stepping-stone) only works while anchors stay verifier-owned; any roadmap step letting candidates carry their own anchors re-imports spliceware `v3:441` Byzantine forgery.
5. **Fab-side smuggling:** optifab convergence must not say "printable" in prose — only `δ`, `θ_max`, and the Farkas certificate count as operators. Otherwise the 5-org roadmap's weakest link (physical fab) inherits unmeasured digital claims (cf. siliconcordat `PR #8` Part C honestly downgraded to UNVERIFIED for missing committed scripts + base GGUF SHA-256 — keep that tagging discipline).

**Bottom line:** the three bottlenecks are the missing composed triple gate (B1), missing cross-device quantized-weight bit identity (B2), and the missing exact graph→geometry fab operator (B3). Each has a pass/fail benchmark runnable today on the RTX 3080 / M1 Max / lightweight-Linux triple, and each closes a seam the peer excavations proved is live rather than hypothetical.
