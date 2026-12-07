All context gathered and every algebraic constant below was verified by hand against the existing Stage 1 artifacts (`ContinuumExtranumeric.lean`'s axiom-free `Int` toolkit, `SiliSphereBlock`/`CayleyWoodburyR4` in the PoC, and the exact E1 encoding in `render_e1_instance`). No files were modified. Here is the co-design spec.

---

# Part 1 — `Caelis`: exact-invariant 3-body Cayley triangle lift

## 1.1 State, modes, HF surface

```
CaelisConfig(PretrainedConfig):  model_type="caelis"
  d_model=64, d_edge=32, n_heads=4, n_layers=2, d_ff=160,
  input_mode ∈ {"relational", "vector_set", "operator_graph"},
  node_dim, edge_channels, tri_rank=4, eps=1e-6
CaelisModel(PreTrainedModel): _no_split_modules=["CaelisBlock"]
  AutoConfig.register / AutoModel.register; save_pretrained(safe_serialization=True)
  had_mat registered as persistent buffer (deterministic Walsh–Hadamard, reproducible).
```

- **State**: nodes `u_i ∈ S^63`, edges `e_ij ∈ S^31` (both via `safe_unit_norm`, PoC line 47). **Zero positional embeddings**; every update is an `einsum` contraction over indices + index-wise MLPs ⇒ exact permutation equivariance; mean-pool readout ⇒ invariance.
- **`relational` mode** (E1/E2/E3): encoders `Linear(node_dim→64)`, `Linear(edge_channels→32)` then sphere-project. E1 feeds `rel_node (16,12)`, `rel_edge (16,16,9)` unchanged.
- **`vector_set` mode** (Law-5 interposition): raw `X ∈ R^{L×d_in}` → `u = X/‖X‖`; invariant front-end emits edge channels `[g_ij, g_ij², detG-derived scalars, ordinal log-radius features]` (reuse the E2 lift, which is already exactly O(d)+scale+radial-warp invariant). `operator_graph` mode = relational mode with per-domain channel adapters into the shared trunk, so operator graphs from different domains interpose on the same `e_ij` geometry.

## 1.2 `CaelisBlock` (one layer)

**(a) Exact triangle observables (parameter-free).** `G = U Uᵀ` (clamped to [−1,1]); for all (i,j,k):

```
a = G[i,j], b = G[j,k], c = G[k,i]
p_ijk    = a·b·c
detG_ijk = 1 + 2abc − a² − b² − c²        (clamped to [0,1]; Part 2 Thm 2 proves ≥ 0,
                                           so the clamp removes only FP noise ≤ ~6ε)
```

Compute in FP32 (error budget below) or FP64 for the scalar block then cast — L=16 makes this trivial (B·L³ = 262k scalars at B=64).

**(b) Triangle-multiplicative edge update — the load-bearing change.** Four contractions, each with per-head maps `φ,ψ: R^32→R^8` (4 heads × 8) and a scalar gate `γ = σ(w·[g_ij, g_ik, g_kj, detG_ijk, p_ijk])`:

```
out_ij   = mean_k φ(e_ik) ⊙ ψ(e_kj) ⊙ γ_ijk      -- outgoing  i→k→j
in_ij    = mean_k φ(e_ki) ⊙ ψ(e_jk) ⊙ γ_ijk      -- incoming  k→i, k→j (shared source)
shT_ij   = mean_k φ(e_ik) ⊙ ψ(e_jk) ⊙ γ_ijk      -- shared target k
shS_ij   = mean_k φ(e_ki) ⊙ ψ(e_kj) ⊙ γ_ijk      -- shared source k  (E1-critical, see 1.3)
Δe_ij    = W_o [out_ij ‖ in_ij ‖ shT_ij ‖ shS_ij]          (32→32)
e_ij    ← safe_unit_norm(e_ij + tanh(α_e)·safe_unit_norm(Had_32 Δe_ij))
```

Hadamard **products** (not sums) of edge messages are essential: they form logical conjunctions of coincidence channels in one layer, which additive attention cannot. Cost: `O(L³·d_edge/h)` per contraction (≈33 MFLOP/layer at L=16, B=64 — CPU-fine); with rank-`r` factored `φ,ψ` and scalar gates this drops to `O(L²·d_edge·r + L³·r)`, matching the requested `O(L²d + L³)` regime for larger L.

**(c) Node update.** Keep the Stage 1 `SiliSphereBlock` path verbatim (PoC lines 686–760): spherical cosine attention with edge bias from the *updated* `e_ij`, `edge_val` aggregation, `CayleyWoodburyR4` transport (norm-exact, Lean-certified: `cayley_woodbury_rank1_normSq_exact`), `Had_64` SwiGLU. Add one triangle node message `m_i = mean_{j,k} γ_ijk·(W_e e_ij ⊙ W_e e_ik)` into the attention residual.

**(d) Readout.** `z = safe_unit_norm(mean_i u_i + W_p mean_{ij} e_ij)`; cosine head (`cls_weight 4×64`, `cls_scale`) exactly as T2.

## 1.3 Why this breaks E1 (0.61 → ≥0.95): the critical-pair mechanism

Nodes are the 16 triples `t=(a,b,c)`; `E[t,u,9]` is slot-equality (slots L,R,C). Associativity fails iff there exist `t1=(a,b,x), t2=(x,c,y), t3=(b,c,z), t4=(a,z,w)` with `y≠w`. Call `(t2,t4)` a **critical pair**. It is defined by two 2-path conjunctions through a *shared third node*:

- via `k=t1`: `E[t1,t2,(C,L)] ∧ E[t1,t4,(L,L)]`  — left-associated chain `(a*b)*c`;
- via `k=t3`: `E[t3,t2,(R,R)] ∧ E[t3,t4,(C,R)]`  — right-associated chain `a*(b*c)`.

Both are exactly the **shared-source contraction** `shS_ij = mean_k φ(e_ki)⊙ψ(e_kj)` evaluated at `(i,j)=(t2,t4)`: two heads specialize to the two paths; `φ,ψ` select the channels, the Hadamard product forms the AND, `mean_k` the OR over witnesses. The outgoing contraction `out_ij` simultaneously composes product chains `i→k→j` (channel (C,L)·(C,L)), so both association directions meet on the same edge. Layer 1 marks critical pairs in `e_{t2,t4}`; layer 2 conjoins the mark with the raw `(C,C)` channel of `E[t2,t4]` (which *is* `[y==w]`) via the gated update; edge-mean pooling gives a monotone associativity-violation statistic. Commutativity stays decodable from the (L,R)/(R,L) symmetry channels as in Stage 1. Hence all 4 classes separate with 2 layers; 3 gives margin.

**Why 1-WL stalls**: the critical-pair predicate is a conjunction over a common neighbor — a 4-node pattern invisible to endpoint 1-WL colors. Part 2 Thm 4 exhibits two commutative order-4 magmas (one associative, one not) with *identical* 1-hop summaries (all 9 channel-degrees = 4, identical coincidence histogram), so no decoder of pairwise summaries can exceed chance on that pair; the triangle invariant separates them with gap 32.

## 1.4 Guarantees

| Requirement | Mechanism |
|---|---|
| FP32 SO(d)+scale drift ≤ 1e-5 | Front-end uses only Grams of normalized vectors + ordinal radius features (exact invariance); detG adds 3 Gram products ⇒ error ≤ ~6ε ≈ 7e-7. Stage 1 measured 0.0 / 1.2e-7; budget holds. FP64 scalar block makes it 0.0. |
| E2/E3 ≥ 0.99 | Node path is byte-identical to T2 (which hit 1.000); triangle gates init `tanh(α_e)≈0.1`, so the E2/E3 solution is preserved under training; edge channels unchanged. |
| E4a ≤ 0.35 | Label-shuffled null has no signal; cosine head + isotropy reg keeps chance (Stage 1 T2: 0.277). |
| r_eff ≥ 3.0 | `Had_64`/`Had_32` mixing + `isotropy_regularizer` (PoC line 856); near-zero gate init prevents rank-1 equality-feature collapse (Stage 1 T2 min r_eff 4.65). |

**Params** (d=64, d_e=32, h=4): per block ≈ 62.7k (attn 12.3k + proj 4.1k + FFN 30.7k + Cayley 0.5k + edge bias/val 2.2k + 4 contractions 8.2k + gates 0.6k + edge out-proj 4.1k). **2 layers ≈ 127k** ✓; 3 layers with `d_ff=128` ≈ 170k ✓ (both inside 100–180k; matched-param protocol preserved).

---

# Part 2 — `CaelisCayleyTriangle.lean` (pure `Init`, Lean 4.36.0, literal `[]`)

**Convention note**: the existing development uses `Vec := Nat → Int` with explicit dimension `d` and `i < d` side conditions (`dot`, `normSq`, `finSum_*`, lines 666–895), not `Fin d → Int`. Keep it — all 203 certified theorems reuse it; use `Fin 4` only for magma tables (modular arithmetic + `decide` come free). Import `ContinuumExtranumeric`; reuse `iadd_*`/`imul_*`/`i_brahmagupta`/`finSum_*`/`dot_*`/`IsScaledOrth`/`GaugeAction`. **Avoid `omega`/`simp`-with-unknown-lemmas** (Stage 1's hand-rolled `_af` style is what guarantees literal `[]`); `by decide` is kernel-checked and safe (already used in the certified base). No `native_decide` (would add `Lean.ofReduceNat`).

## 2.0 Definitions

```lean
def detG3 (Si Sj Sk a b c : Int) :