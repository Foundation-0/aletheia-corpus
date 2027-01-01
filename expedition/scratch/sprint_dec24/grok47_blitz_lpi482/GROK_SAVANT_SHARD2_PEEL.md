# GROK SAVANT SHARD 2 — Phase-1 Discovery Map (Why-Peel)

Source digest only: `scratch/sprint_dec24/retro_catchall_lpi480/SHARD2_TOP6_DIGEST.md`.
No larger files read. No scripts run. Oracle cited as printed there.

L1 frame (context, not re-tested): 74,835 pairs; 15,585 cross-pillar exact-operator pairs; top-25 dominated by `architecture_silicon ↔ pure_math_formal`.
Oracle: `grok47_blitz_lpi482/shard2_quick_oracle.py`, CPU, Python 3.14.8 stdlib, 0.03 s, exit 0. **3/3 claim bundles survive.**

```
TEST1 PASS  ||Re1||^2 = 41/16 > 1; tr=1; det=3/16; rho(R)=3/4<1; I-R^T R = U^T(H-DHD)U exact
TEST2 PASS  ||QK^T||_* = 108.154286980696 = product at G*; |logit diff|<=1e-9;
            min of 300 random G = 121.325215 >= floor; product(G=I)=123.995968 (×1.1465)
TEST3 PASS  b in {2,3,4,5}; 700 normalized sections; cocycle violations=0;
            sum_x c_s(x,1)=s(1)≡1 (mod b) always; carry-free=0; non-integer carries=0
VERDICT: ALL 3 CLAIM BUNDLES SURVIVE
```

## 1. Scoreboard

| # | Blind spot | Tag | What the numbers actually lock |
|---|------------|-----|--------------------------------|
| 1 | GL(d) gauge floor ↔ retraced-damping defect | **[PARTIAL/FRAGILE]** | TEST1 and TEST2 each PASS (41/16; floor 108.154286980696; 300/300 above floor). They do not identify the two maps. Kill still open: real heads with Γ_skew<5 after key-centering kill the GL(d) branch; two-pass norm sufficiency open. |
| 2 | Pairwise graph typing ↔ order-invariance ↔ section carry | **[PARTIAL/FRAGILE]** | TEST3 PASS is only the carry leg (700 sections, 0 carry-free, 0 cocycle violations). Graph side (3-node G1/G2; 2^{n^2}>n^2 k for n≥3; #112 72/72 isolated → 50/72 e2e) and A*(Z) / ≤1/2 balanced-accuracy cap are cited, not in this oracle. |
| 3 | ΔNLL=ΔKL+Δr ↔ CE inversion ↔ receipt scope | **[PARTIAL/FRAGILE]** | No oracle row. Gemma: PPL −11.46% while KL +82.77%. Quantized raw PPL 172.391/175.357 vs BF16 185.371, losing KL/Top-1/Top-5. Receipt counts 46 modules/2,549 declarations vs 227 files/79 reachable are a different predicate. |
| 4 | One “condition × exponent” law (kernels + LoopedWSP + dwell) | **[FALSIFIED]** as one operator | Digest marks LoopedWSP orthogonal to attention kernels. Three kill predicates, not one: inlier error < ½ R 2^{−B}; any τ≤31 with 4‖M‖²<1; any δ>4/81. Separate numerals stay on their own rows (below). |
| 5 | Bit floors vs shipped widths (TRI / SKI / #112) | **[PARTIAL/FRAGILE]** | No oracle row. TRI: 2^{628}<1055^{62}·63≤D≤1057^{62}·65<2^{629} so 629 bits vs layout 3,759 bits. 640-bit code: correct 1, reject 2. Masses (2,1,1): 3/2 bits entropy vs 2 fixed bits. Catalytic 792 bits / 793 steps. #112 flat 3,178,189,824 B. Gap never typed as one operator. |
| 6 | Splitter drop + mislabel + unbound 3-AP | **[SURVIVED]** as provenance defect; **[PARTIAL/FRAGILE]** on the constant | Not in the 3/3 oracle. `split_shard2.py` CAP=4_400_000, no else: 462/993 files dropped (46.5%). Named SOP27 file is GPU_STRIKE5, not SKI/Eshkol. 2A missing LPI 367, 371, 380–389; `kernels#124` has 0 hits in 2A. Three bounds unreconciled: C≤2.504481, C<2.50326998790, C<2.50325689500. |

Stripped false unities: row 4’s single law; row 3’s receipt counts as a KL term; row 5’s “~6×” as an operator; any sentence that says attention *is* retraced transport or graph memory *is* section carry.

## 2. T1–T4 Why-Peel (coordinate-free operators only)

Pillars named as in the digest: Shard 2A = ML/Silicon; Shard 2B = Physics/Continuum/Logic/Bio. A bridge is an operator both sides instantiate. A shared English shape is not a bridge.

### T1 — Admissible congruence, not “kernels = damping”

2A operator. Right GL(d) action (W_Q, W_K) ↦ (W_Q G, W_K G^{−⊤}). Invariant contraction: QK^⊤. Floor: inf_G ‖QG‖_F ‖KG^{−⊤}‖_F = ‖QK^⊤‖_*. Logits invariant (max |diff| ≤ 1e−9 on the witness). RoPE-admissible subgroup is the commutant (R_{>0} × SO(2))^{d/2}, a proper subgroup of GL(d), not GL(d) itself.

2B operator. Retracing R = U^{−1} D U. Metric defect I − R^⊤ R = U^⊤ (H − DHD) U. Witness: ‖Re1‖² = 41/16 > 1, tr(R)=1, det=3/16, ρ(R)=3/4<1, so contraction of the linear map coexists with amplification in the pulled Euclidean norm.

Shared coordinate-free pattern (not equality of maps): a group element changes the frame; a contracted invariant is fixed (QK^⊤, or the spectrum of D); a quadratic cost moves (Frobenius product, or x ↦ x^⊤(I−R^⊤R)x). The decision-relevant object is the stabilizer of the invariant, i.e. the admissible congruence subgroup, not the ambient coordinate group.

Not the same operator: GL(d) acting on a pair of factors ≠ conjugacy of a diagonal damping on one matrix. Nuclear norm ≠ the defect form H−DHD. Oracle survival of both witnesses does not type them onto one row.

### T2 — Non-existence of a section, not “local certificates”

2A. No pairwise typed-edge labeling separates the 3-node pair G1/G2. Counting obstruction: 2^{n^2} > n^2 k for n≥3. Isolation on #112 (72/72) does not yield end-to-end closure (50/72).

2B, oracled. For every normalized section s and b∈{2,3,4,5} (700 sections): the cocycle identity holds and ∑_x c_s(x,1) = s(1) ≡ 1 (mod b), so no normalized section is carry-free. Separately cited, not oracled here: A*(Z)=∑_z max_y Pr(Z=z,Y=y) and order-invariance cap ≤ 1/2 balanced accuracy on bags/counts.

Shared coordinate-free statement, three different total spaces: the map from local/marginal data (edges, bag counts, digitwise sections) to the global quotient (isomorphism type, order, residue class of the section) does not admit a section that preserves the global invariant. Obstruction = non-split, witnessed by exhaustion or counting.

Not the same operator: a graph homomorphism problem, a channel functional A*, and a base-b cocycle on normalized sections are not one morphism. TEST3 does not re-prove the pigeonhole.

### T3 — Exact scalar decomposition, receipts removed

2A identity: ΔNLL = ΔKL + Δr. Witness of sign split: PPL −11.46% and KL +82.77% (Gemma, norm-only).

2B identity: CE(Q)−CE(T) = KL(T‖Q) + (E_{P_true} − E_T)[log(T/Q)]. Witness: raw PPL 172.391 and 175.357 beat teacher 185.371 while KL, Top-1, and Top-5 do not.

Coordinate-free operator: a scalar scoring functional splits as divergence plus a remainder that can take the opposite sign. The decision variable is the pair (divergence, remainder), or the digest’s 5-gate list (realized-token NLL, full KL, post-rounding invariant, end-to-end chain accuracy, matched nulls). PPL/CE alone is the projection that drops the remainder.

Dropped as smuggling: emad receipt scope (46/2,549 vs 227/79) is a set-cardinality mismatch of artifacts. It is not a term in either identity. Row 6 owns provenance; row 3 does not.

### T4 — Three scale predicates that do not unify; bit floors that do not unify

Falsified bundle (row 4). These stay separate:

- Mantissa/exponent floor (2A kernels): single-exponent error ≥ ½ R 2^{−B} when R > 2^{B−53}. `ozaki_k6` error 1.255e−10, 0.00% flips at κ=10^7. Fused k6 = 644 FLOP/B. Cited T4 ceiling 8.5–10.5× against a 2.3× claim.
- Grid ulp cliff (LoopedWSP, digest: orthogonal): ulp(400√8 s²)=256 at s=1377.7; first tie s=1388; catastrophic inversion s=2049. Not an attention operator.
- Spectral dwell (2B): 4‖M‖² < 1 iff integer τ ≥ 32; invariant radius sharp at 4/81 via exact rational sign brackets. Not a floating-point binade law.

Bit-width (row 5), also not one operator across pillars:

- Lower bound log2 D ∈ (628, 629] forces ≥ 629 bits for those answer classes. Reserved layout 3,759 bits. A code of 640 bits corrects 1 flip and rejects 2.
- Fixed width ⌈log2 m_y⌉ is not conditional entropy (3/2 vs 2 on masses (2,1,1)). Catalytic optimum 792 bits at 793 steps is a third functional (length of a non-erasing computation).
- Silicon layout #112 stores 3,178,189,824 B flat from 16K through 512K nodes. “Shipped width / information floor” is a ratio of two numbers until someone names the functional both widths minimize. Nobody has.

## 3. Ranked Top 3 surviving cross-pillar spots

Survival means: after metaphor removal, a coordinate-free statement still stands on digest evidence, and row 4’s fake unity is excluded. Row 6 is a precondition on citations, not a 2A↔2B content operator, so it is not in this rank list.

1. **Row 1 — stabilizer of the contracted invariant.** Both oracle bundles PASS. The peel keeps the congruence pattern and drops the identification. **`ESCALATE_TO_PROVER`**: one theorem, hypotheses written so RoPE commutant and GL(d) are not conflated, and so I−R^⊤R is not claimed equal to the nuclear floor. Kill gates Γ_skew<5 and two-pass sufficiency stay inside the statement, not in a footnote.

2. **Row 2 — local data does not section the global quotient.** Carry no-go is exact (700/0/0). Graph counting and the ≤1/2 order cap are the same logical shape on other total spaces, already separated in T2. **`ESCALATE_TO_PROVER`**: three lemmas, one per total space, forbidden to share a proof object. Do not wait on a merged “memory” PR.

3. **Row 3 — divergence/remainder split of NLL and CE.** Identities are algebraic; sign-split numerals are in the digest; they were not in the 0.03 s oracle. **`HOLD_NO_PR`**: a note that restates ΔNLL=ΔKL+Δr does not need a PR, and a PR that folds receipt counts into that identity would rebuild the smuggle. Promote nothing until the 5-gate audit is actually run.

Dispositions not in the top 3, recorded so they are not relaundered: row 4 **do not escalate** (unity falsified; each predicate keeps its own kill gate). Row 5 **`HOLD_NO_PR`** until log2 D, entropy, catalytic length, and the #112 byte layout are four named functionals. Row 6 **`RE_ENTER_PORTAL_SPLIT_SHARD2`** before any later peel cites shard line numbers: else-branch the 462-file drop, route the misnamed SOP27 file, and reconcile C≤2.504481 vs C<2.50326998790 vs C<2.50325689500 by a stated Collatz–Wielandt replay. Until that portal is re-entered, row 1–3 proofs may use only the oracle block printed in this digest.

## 4. Summary

Phase-1 map written from `scratch/sprint_dec24/retro_catchall_lpi480/SHARD2_TOP6_DIGEST.md` only; oracle 3/3 PASS in 0.03 s (41/16; nuclear floor 108.154286980696; 700 sections, 0 carry-free).
Row 4’s single dynamic-range law is falsified; LoopedWSP stays orthogonal; receipts, “~6×”, and “kernel = damping” are stripped.
Top 3: (1) admissible congruence / stabilizer — `ESCALATE_TO_PROVER`; (2) non-split local-to-global section, three lemmas — `ESCALATE_TO_PROVER`; (3) KL/NLL remainder split without receipt smuggling — `HOLD_NO_PR`.
Row 5 holds with no PR; row 6 is `RE_ENTER_PORTAL_SPLIT_SHARD2` (462/993 dropped) and blocks citation of shard-only line numbers.
No prover script, no portal re-entry, and no PR is authorized by this map.
