# LPI-368 · Coherence LLM findings

- Pinned `project-89/coherence-llm@a32095c4d5c3d94913367ed0063359010e6ccfbb`. **16** non-default branches, **8** main commits, **0** open/merged PRs, **0** open issues, **38** public org repos, **88** public repos for sole contributor `parzival418`.
- CPU-only, H4, `WEIGHTS=0`. Full-blob index covers **354** main paths and **614** distinct main/branch blobs. Historical weight/accelerator runs were assessed from receipts.
- Main proof references match pinned Foundation **46 proven + 1 assumed**. CPU suites **37 passed, 1 skipped** core, **46** Video-DiT, **60** Rust. Exact arithmetic replayed **57** paired receipt tests and Knife-Edge Figure 1 AUCs.
- **#1 Q/K norm.** Both hooks fail full-width OLMo-2 at `L=5` (32 vs 8). Normalize after head-major transpose. CPU stock parity `max_abs=0` for prefill and decode.
- **#2 Prefix causality.** Last-query-driven unfold changes an earlier output by `10.1824045`. Single-query acquisition restores `max_abs_delta=0` and retains decode retrieval.
- **#3 Batch state.** Remap hot, cold, and index rows together. Baseline silently mismatches permutation and raises on expansion; patched archive equality at `atol=rtol=0`.
- All three pass independently in `-I -B`, `-I -O -B`, and `-I -B -W error`. Patches and diffs are local for PI review.
- **T4.** `+log(m)` is exact for equal scores. Identical `(m,Σk,Σk²)=(4,0,4)` yields distinct `Z=1025/16` and `16705/128`. Exact restoration needs retained rows or a reversible journal within its scope.
- **Qwen4 Genesis.** Finalized-prefix reduction and certified sparse readout complement the ordered affine scan. Use `q₊·U+q₋·L`, `qᵀμ+ρ||q||₂` and `||y_dense−y_keep||≤2Vδ` with sound bounds and measured fallback.
- **Dory CrystalSpec v2.** Preserve `14/14` looped `O` W8 in V2-EQ, EB-damped clipping, `KV≥Q8`, and target-state rollback for `k=1→4`. Measure `λ_L<0` on the actual loop separately from calibration fit.
- **Fair Quest.** `27/32 vs 25/32` teacher-forced exact passkeys. OLMo paired `p=29/64`, Qwen2.5 `p=1`. `53–54 vs 512 B/head-block` are packed-format charges.
- **SOP-19.** `2/7` lexical pillars. Weft invariance and Quotient-LP support bounds transfer with explicit premises. SiliQuant, HoloSphere and Bayt contacts depend on metric, storage and certified enclosure.
- Coverage limit. The line inventory is exhaustive on the indexed source corpus. Independent semantic review covers the traced mechanisms and benchmark claims, with archived runs and individual branch result blobs outside full replay.

## SHA-256

- [EXCAVATION_COHERENCE_LLM.md](EXCAVATION_COHERENCE_LLM.md) `45dd235a86c01f4f63b8da0095bbe269a9821bc9602f396dd4d9e2fb909d85cc`
- [PR_CANDIDATES.md](PR_CANDIDATES.md) `0dbb64239718fdaa5c3b9ccd5c78fbe3c41cc44135f72e55543c9f117cb6c486`
- [interpose_coherence_llm.json](interpose_coherence_llm.json) `2a1264e095b3af0d7f041179ee26f6c60aeb2f82e9430ad7dac384284150617f`
- [SHA256SUMS](SHA256SUMS) also records the digest of this summary and the three patch files.
