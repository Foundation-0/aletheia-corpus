# PR candidates for PI review | LPI-368

Base `project-89/coherence-llm@a32095c4d5c3d94913367ed0063359010e6ccfbb` (`main`, package `0.3.0`). The three patches apply independently to this SHA. The checkout remains clean and its push URL is disabled.

## Contribution and license

The root `CONTRIBUTING.md` endpoint returned HTTP 404. The checkout contains [an archived contributor guide](repo/legacy/clr_optimize/CONTRIBUTING.md) for CLR Optimize. The [foldcore-v2 contributor guide](https://github.com/project-89/coherence-llm/blob/3a5a9e5f94ade87e04d70c8159875bf4e754f29c/AGENTS.md) calls for preserving archive bytes and maintaining the distinction between algebra, historical measurements, and new runtime evidence. The patches target the Apache-2.0 runtime under [LICENSE](repo/LICENSE) and [STEWARDSHIP.md](repo/STEWARDSHIP.md). The repo designates prose, papers, and audits CC-BY-4.0. The [API license record](evidence/license.json), [404 response](evidence/contents.stderr), and [all-state PR response](evidence/pulls.json) are retained.

## 1. Fix full-width Q/K normalization in both public hooks

**Priority P1.** OLMo-2 full-width RMSNorm receives the wrong axis order. Both hooks project into `[B,L,H,D]` and call a helper that interprets the input as `[B,H,L,D]`. Stock OLMo-2 normalizes the `H×D` vector for each token. The existing [helper test](repo/tests/test_demo_5min.py#L101) feeds the helper the expected head-major layout and misses the broken caller. The upstream fair-Quest experiment implements its own normalization wrapper, so this reproduction concerns the installed hooks.

- [FoldKV call site](repo/coherence_llm/memory/hooks.py#L109), [MonoidFold call site](repo/coherence_llm/memory/monoid_fold.py#L994), [head-major helper](repo/coherence_llm/memory/hooks.py#L32).
- **CPU witness.** Random-initialized two-layer HF OLMo-2 with `B=2, Hq=4, Hkv=2, D=8`, eager attention, no checkpoint. For `L=5`, both `attach_fold_memory` and `attach_monoid_fold` raise a `32` vs `8` mismatch. Moving the call after Q/K transpose gives max absolute logit error **`0`** against stock HF in the prefill and subsequent `L=1` cached decode for both engines.
- **Change.** Keep the helper contract and apply it after position/head axis conversion, before rotary embedding. Per-head normalization remains an operation on the final axes. [Minimal diff](evidence/patches/01-qk-norm.patch) · [Baseline](evidence/I-B-qk-before.log) · [Patched](evidence/I-B-qk-after.log).

## 2. Preserve prefix causality in MonoidFold automatic retrieval

**Priority P1.** A shared retrieved set is chosen from the chunk's final query. Earlier queries then consume a cold representation selected using later hidden states. The triangular score mask covers new K/V rows. It has no effect on the query-dependent cold archive changes already applied.

- [Last-query selection](repo/coherence_llm/memory/monoid_fold.py#L549), [shared retrieval before scoring](repo/coherence_llm/memory/monoid_fold.py#L664), [causal mask](repo/coherence_llm/memory/monoid_fold.py#L736).
- **CPU witness.** Four evicted rows merge in one bin. With positions, K/V, prefix query, and batching held fixed, changing only the final query from `[1,0]` to `[0,1]` changes the earlier output from `[3.5459823608398438, 2.549973726272583]` to `[0.4734213054180145, 12.732378005981445]`. Max absolute delta `10.1824045 → 0`. Single-query auto-unfold still selects one archived row.
- **Change.** Auto-unfold only for single-query attention calls. Multi-query prefill can still consume rows already unfolded by prior operations. The patch trades automatic cold-row acquisition during multi-query chunks for prefix causality. A per-query retrieval implementation would need independent or causally updated state for each read and its own latency and quality tests. [Minimal diff](evidence/patches/02-prefix-causality.patch) · [Baseline](evidence/I-B-causality-before.log) · [Patched](evidence/I-B-causality-after.log).

## 3. Apply the batch transform to the whole FoldKV archive

**Priority P1.** FoldKV's selection and repeat methods remap only hot tensors. The inherited HF beam-reorder method remaps only its `keys` and `values` compatibility tensors. Retrieval indexes cold payloads by the new batch coordinates, so a same-size permutation can return the wrong example's archive, and an expansion can index beyond the original batch size.

- [Batch select and repeat](repo/coherence_llm/memory/fold_cache.py#L558), [cold gather](repo/coherence_llm/memory/fold_cache.py#L451), [batch-0 IVF state](repo/coherence_llm/memory/fold_cache.py#L315), [packed state fields](repo/coherence_llm/memory/quant.py#L20).
- **CPU witness.** Build a two-example cache with 3-bit archives, both rotary frames, and content boxes. Use the public HF cache methods to apply `[1,0]`, repeat to `[0,0,1,1]`, and beam-reorder to `[1,1,0]`. Compare against fresh caches fed the corresponding reordered input. Baseline gives a wrong archive on permutation and `IndexError` on expansion/reorder. Patched hot tensors, both decoded archives, both centroids, and box extrema all equal their fresh-reference counterparts at **`atol=rtol=0`**. A follow-on update preserves equality of the rolling window.
- **Change.** Route repeat, select, and beam reorder through one gather of all batch-indexed state and invalidate the batch-0 IVF view. Preserve per-block scalar metadata and sequence positions. The minimal patch copies archive rows on remap, including repeated beam rows. A shared archive with row-ID indirection would require separate performance validation. [Minimal diff](evidence/patches/03-fold-batch-state.patch) · [Baseline](evidence/I-B-batch-before.log) · [Patched](evidence/I-B-batch-after.log).

## Verification

All three candidates failed on the pinned base as expected and passed independently after applying their patch in each of `-I -B`, `-I -O -B`, and `-I -B -W error`. The test functions use explicit exceptions, so their assertions remain active under optimization. Environment was CPU tensors and offline HF, with PyTorch `2.15.0+cu132` and Transformers `5.24.0` from the existing local environment. The original core suite and the combined patched suite each report **37 passed, 1 skipped** with 12 HF deprecation warnings. The skipped test expects a sibling Foundation checkout. The excavation records a separate pinned registry/source audit.

[Reproduction runner](evidence/run_r4.sh) · [Checks](evidence/verify_candidates.py) · [R4 log](evidence/r4.log) · [Combined core suite](evidence/patched-core.log).

Run `bash evidence/run_r4.sh` from the delivery directory. Set `PORTAL_CPU_PYTHON` if a different local Python has torch and Transformers installed.

## Proof-of-concept diffs

### 01-qk-norm.patch

```diff
--- a/coherence_llm/memory/hooks.py
+++ b/coherence_llm/memory/hooks.py
@@ -109,10 +109,9 @@
         q_pre = self.q_proj(hidden_states).view(B_batch, L_q, -1, d_h)
         k_pre = self.k_proj(hidden_states).view(B_batch, L_q, -1, d_h)
         v_raw = self.v_proj(hidden_states).view(B_batch, L_q, -1, d_h)
-        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)
-
         q_pre = q_pre.transpose(1, 2)  # [B, n_q, L_q, d_h]
         k_pre = k_pre.transpose(1, 2)  # [B, n_kv, L_q, d_h]
+        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)
         v_raw = v_raw.transpose(1, 2)  # [B, n_kv, L_q, d_h]
         n_q = int(q_pre.shape[1])
         n_kv = int(k_pre.shape[1])
--- a/coherence_llm/memory/monoid_fold.py
+++ b/coherence_llm/memory/monoid_fold.py
@@ -994,10 +994,9 @@
         q_pre = self.q_proj(hidden_states).view(B_batch, L_q, -1, d_h)
         k_pre = self.k_proj(hidden_states).view(B_batch, L_q, -1, d_h)
         v_raw = self.v_proj(hidden_states).view(B_batch, L_q, -1, d_h)
-        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)
-
         q_pre = q_pre.transpose(1, 2)
         k_pre = k_pre.transpose(1, 2)
+        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)
         v_raw = v_raw.transpose(1, 2)
         n_q = int(q_pre.shape[1])
 
```

### 02-prefix-causality.patch

```diff
--- a/coherence_llm/memory/monoid_fold.py
+++ b/coherence_llm/memory/monoid_fold.py
@@ -666,8 +666,9 @@
         n_g = max(1, n_q // n_kv)
         dev, dt = q_lab.device, q_lab.dtype
 
-        if self.config.auto_unfold_k > 0 and self.n_retained > 0:
-            self._auto_unfold_for_query(q_pre, float(pos_new[-1].item()))
+        # A shared retrieved set must not depend on a later query in the chunk.
+        if L_q == 1 and self.config.auto_unfold_k > 0 and self.n_retained > 0:
+            self._auto_unfold_for_query(q_pre, float(pos_new[0].item()))
 
         # 1. Assemble exact entries: [sinks | exact_window | unfolded | new_chunk]
         ex_k_parts: list[torch.Tensor] = []
```

### 03-fold-batch-state.patch

```diff
--- a/coherence_llm/memory/fold_cache.py
+++ b/coherence_llm/memory/fold_cache.py
@@ -15,7 +15,7 @@
 
 from __future__ import annotations
 
-from dataclasses import dataclass, asdict
+from dataclasses import dataclass, asdict, fields, replace
 from typing import Any
 
 import torch
@@ -558,16 +558,44 @@
     def batch_repeat_interleave(self, repeats: int) -> None:
         if repeats == 1:
             return
-        for attr in ("k_sink", "v_sink", "k_sink_pre", "k_window", "v_window", "k_window_pre"):
+        hot = self.k_sink if self.k_sink is not None else self.k_window
+        if hot is None and self.cold_blocks:
+            block = self.cold_blocks[0]
+            hot = block.k_exact if block.k_exact is not None else block.k_codes
+        if hot is not None:
+            self.batch_select_indices(torch.arange(hot.shape[0]).repeat_interleave(repeats))
+
+    def reorder_cache(self, beam_idx: torch.LongTensor) -> None:
+        self.batch_select_indices(beam_idx)
+
+    def batch_select_indices(self, indices: torch.Tensor) -> None:
+        def select(t: torch.Tensor) -> torch.Tensor:
+            return t.index_select(0, indices.to(t.device))
+
+        for attr in (
+            "k_sink", "v_sink", "k_sink_pre", "k_window", "v_window", "k_window_pre",
+            "_active_unfolded_k", "_active_unfolded_v", "keys", "values",
+        ):
             t = getattr(self, attr)
             if t is not None:
-                setattr(self, attr, t.repeat_interleave(repeats, dim=0))
-
-    def batch_select_indices(self, indices: torch.Tensor) -> None:
-        for attr in ("k_sink", "v_sink", "k_sink_pre", "k_window", "v_window", "k_window_pre"):
-            t = getattr(self, attr)
-            if t is not None:
-                setattr(self, attr, t.index_select(0, indices.to(t.device)))
+                setattr(self, attr, select(t))
+
+        for attr in ("radar_centroids_pre", "radar_centroids_lab", "radar_box_min", "radar_box_max"):
+            setattr(self, attr, [select(t) for t in getattr(self, attr)])
+
+        for blocks in (self.cold_blocks, self.cold_blocks_pre):
+            for i, block in enumerate(blocks):
+                batch_fields = {}
+                for field in fields(block):
+                    value = getattr(block, field.name)
+                    if isinstance(value, torch.Tensor):
+                        batch_fields[field.name] = select(value)
+                blocks[i] = replace(block, **batch_fields)
+
+        # The IVF index was built on the old batch-0 row.
+        self._ivf_index = None
+        self._ivf_built_blocks = 0
+        self.last_ivf_scanned_nodes = 0.0
 
     def extract_ir_centroids(self, *, content_frame: bool = True) -> torch.Tensor | None:
         """Export stacked IR centroids ``[B, n_kv, N_b, d_h]`` for Gate 18 PortableVault."""
```
