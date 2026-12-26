# Convergence & Braid Receipt: Portals P623, P631–P634 (with Cross-Weave to P628–P630) (`2026-12-14`)

- **Experiment:** `EXP-SOP26-PORTAL-EXCAVATION-BATCH-1` (`$0.00` CPU, strict `H4` `0`-Claude, `SOP-9`/`SOP-10`/`SOP-18`/`SOP-19`/`SOP-26`)
- **Verified Receipts (`K-11b` `PASS`):**
  - `mit-han-lab/EvolvingInfra` (`P623`/`P631`): `scratch/portal_receipts/mit-han-lab__EvolvingInfra.json` (`sha256:a01b1bfbc651b2e8`, `32` branches, `8` open PRs, `7` human contributors, `168` author repos, `30` org repos)
  - `kongtou20070406/FERN-Looped-LM` (`P632`): `scratch/portal_receipts/kongtou20070406__FERN-Looped-LM.json` (`sha256:3aa3c062454c...`, `29` author repos; independent CPU `pytest tests/test_fern_invariants.py` `3/3 PASS`)
  - `kunwuz/ikey` (`P633`): `scratch/portal_receipts/kunwuz__ikey.json` (`sha256:fda468dbe59c...`, `20` author repos; `lean/` audited `0` `sorry`/`axiom`/`admit`/`native_decide`, `uncompiled_locally`)
  - `KohsukeIde/next-token-diffs` + `user/kohsukeide` (`P634`): `scratch/portal_receipts/KohsukeIde__next-token-diffs.json` (`sha256:2aeadbfd520d...`) & `user__kohsukeide.json` (`sha256:135660a76834...`, `30` author repos, `3` non-default sibling branches)
  - Turn-0 Domain-Stripped Interposition (`SOP-19`): `scratch/interpose_sop26_repo_portals_dec14.json` (`sha256:aa8eb12d5f448e82`)

## Exact-Operator Convergence Braids (`OPERATOR_CARD` / `CONV-` / `Law 5`)

1. **`CONV-SOP26-01` (`P633` `iKey` $\times$ `P634` `weight-edit-files` $\times$ `P629` `Master Key` $\times$ `Weft`/`SiliGoedel`):**
   - *Bare Operator Map (`⧅`):* Replace paired-prompt unregularized SVD `pinv` (`P629`, $\sigma_k^{-1}$ blowup) and paired-text Procrustes (`P634`) with `P633` zero-paired identifiable orthogonal $R=Q_B Q_A^\top \in O(k)$ (`cond=1`, verified under `henergy` + $3c_{ij}<\kappa_i$ + rigid `Aut(G)` + $\gamma_i\ne 0$) coupled into `P634`'s sequential closed-form ridge MLP write $C_{\mathrm{linear}}=C_{\mathrm{affine}}+bm^\top$ (`0` gradient steps) and tail-aware log-ratio diff tilting $q^*\propto q_0\exp(\alpha\Delta)$.
   - *Exact Obstruction Fix (`⧇ -> ⧅`):* `P634` fails on `OLMo-2` (`0.7%/2.3%`) because post-MLP RMSNorm projects $\Delta W_{\mathrm{down}} a$ onto the tangent sphere before residual addition; pre-inverting $J_{\mathrm{RMSNorm}}(y)^+$ restores linear ridge transport!
   - *Oracle & Kill Gate:* Exact-$\mathbb{Q}$ / FP64 synthetic orthogonal-transport oracle + live `0.6B/1.5B -> 7B/9B` transfer (`PASS` if zero-pair `iKey` $R$ recovers `>=85%` of paired-Procrustes rotation edit gain with `0` $\sigma_k^{-1}$ divergence and tangent-RMSNorm fix lifts OLMo-2 $R^2$ from `<0.41` to `>0.75`).
2. **`CONV-SOP26-02` (`P632` `FERN` $\times$ `LPI-69`/`SiliQuant` $\times$ `P623`/`P631` `EvolvingInfra#43`):**
   - *Bare Operator Map (`⧅`):* Zero-homogeneous anchor $s_t=x_0+\|x_0\|_{\mathrm{rms}}W_h\mathrm{RMSNorm}(h_t)$ + Cayley $SO(d)$ `W_h` + exact $c=-\ln 2$ dual-bank measure conservation (`3/3` CPU oracle `PASS`) suppresses radial Wilkinson-tube amplification across $T\to 2^{15}$ iterations AND generalizes `EvolvingInfra#43` (`swa-branch-replay`) without local/distant boundary jump.
   - *Oracle & Kill Gate:* Independent 4-bit quantized unroll oracle ($T=1\dots 1024$) comparing `FERN` (`free` vs `iso_ortho` Cayley $W_h$) against unanchored residual loops (`PASS` if radial drift stays bounded `O(1)` and angular error stays inside Wilkinson tube vs exponential blowup in unanchored loops; kill if quantized `W_h` breaks fixed-point contraction).
3. **`CONV-SOP26-03` (`P631` `pear#34` + `gb300-nvfp4-fp8-kv` + `jlee5814/fused-attention` `k8v4-decode` $\times$ `silikernels#34/#35` + `siliquant#185` + `P624` `ZenMargin`):**
   - *Bare Operator Map (`⧅`):* Precision-decoupled `(NVFP4 Joint1b×4/6 weights, K8V4 asymmetric bit-decoded KV)` directly braids `silikernels#34/#35` (`2.84×`, `95.42%` SOL `Qwen4-35B-A3B`) with `pear#34`'s single-launch `sm_120a`/`sm_103a` cooperative megakernel (`759–1,556 tok/s`, `0` spills) and `jlee5814`'s `k8v4` bit-decoder (`0.71–0.79×` BF16, `1.10–1.13×` over LUT, `PPL 20.43` vs `kv4 26.72`).
   - *Obstruction (`⧇`):* `EvolvingInfra#35` refuses hybrid linear-attention/GDN models in symmetric P/D; `cti-engine`/`cti-kernel` unified microbatch-boundary residency offers a concrete testbed for live `SiliGoedel` LoRA consolidation without tearing down CUDA graphs.
