# BRIDGE RESULTS — @flash-bridge (ski-cube-eshkol-bridge)

Bare operators only (LAW-5). All scripts 100% exact stdlib `int`/`Fraction`, **zero floats**.
Run mode: `PYTHONDONTWRITEBYTECODE=1 python3 -I -B` (also `-I -O -B`, `-I -B -W error`).
3-mode stdout byte-identical per script; 0-byte stderr; PYCACHE=0; deterministic across reruns.

| artifact | SHA-256 |
|---|---|
| `bridge1_witt_carry.py` | `7f2b66d13d2e811dcece1308841b88c8a4e72c0ce986ba69703351a7def46d5b` |
| `bridge2_reversibility.py` | `d1def09440b364ca680a6de694cecb4288c995c9cd2db37c2b37b00e33da1c6a` |
| `bridge3_chain_ring.py` | `b9c4b0a63458a98c5a01c0ed1fd27bb6aa698d62a0122796a9086f941b0f2d28` |
| `out_bridge1.json` | `d8f7d3dfc4b45d6efb8cd77ccc0d85f780b0634cf6706ec55cb01fc725564e33` |
| `out_bridge2.json` | `f8c29c133b096a0a9ca142cbcbc464bad2dbe88469a8ab308c7c0b6a5af63ff2` |
| `out_bridge3.json` | `4cb99345bcb3069c3ad6763e8860a8ee118c09c6ffef2013d4b58a56e08af951` |

## Bridge 1 — duplication/fan-out vs mod-4 Witt carry (`out_bridge1.json`)

- **PASS T1.1**: `x²=x` on F₂; on Z/4Z `x²≡x (mod 2)` for all x but `x²≢x (mod 4)` at x∈{2,3};
  exact defect law `x²−x ≡ 2·bit1(x) (mod 4)` verified over Z/16.
- **PASS T1.2**: Witt addition `W₂(F₂) ≅ Z/4Z` verified on all 16 pairs;
  `a+b ≡ (a₀⊕b₀) + 2(a₁⊕b₁) + 2a₀b₀ (mod 4)`; carry `a₀b₀` is the unique degree-2 term and is
  not F₂-linear (`c(1,1)=1 ≠ c(1,0)⊕c(0,1)=0`).
- **FALSIFIED (naive map) T1.3**: "non-duplicating axis ↔ zero Witt carry" is false as stated.
  The zero-carry class on `{0,1}ⁿ` (both bit-components F₂-affine; exact counts 16/16, 64/256,
  256/65536 for n=1,2,3) is **closed** under swap (C), duplication-substitution (W), and
  composition with affine inner maps (B) — 0 violations each, exhaustive. It is broken exactly by
  (i) pointwise Z/4 addition: 24/64 affine bit-function pairs violate, `highbit(f+g) = f·g`
  exactly, minimal witness `π₁+π₂` (sum values 0,1,1,2; carry = ab); (ii) composition with
  nonlinear inner maps (AND): 12 violations.
- **SHARP T1.4**: census — K erases (y occurs 0×), W and S duplicate (x occurs 2×), B/C/I linear;
  minimal duplicating combinator = **W** (redex 3 atoms vs S 4). On full Z/4Z: `W∘β_c`
  (`β_c(x,y)=cxy`) is mod-2-affine for all c but mod-4-affine **iff c even**, with `Δ² = 2c mod 4`
  (Δ²-test matches exactly the 16 `ax+b` functions). Multilinear `a+bx+cy+dxy`: after duplication
  x=y, exactly 128/256 become mod-4-nonaffine (d odd), while mod 2 all collapse to affine.
  No nonzero bilinear map on bits is zero-carry (only c=0).

## Bridge 2 — non-erasing bases vs reversibility / Landauer floor (`out_bridge2.json`)

- **PASS (exact separation, exhaustive bounded graphs)**: leaf-preservation violations = 0 and
  erased atoms = 0 **exactly** for K-free bases — {B,C,I} 34,491 nodes (≤6 leaves), {B,C,I,W}
  15,764 (≤5), {S,I} 20,134 (≤7); violations > 0 **exactly** for K-bases — {B,C,I,K} (4,096
  violations, 5,952 erased atoms, min Δ=−4), {S,K} (15,312 violations, 27,872 erased atoms,
  min Δ=−6). **Zero-erasure Landauer floor: erased_atoms_total = 0 iff K-free.**
- **FALSIFIED (naive)**: non-erasing ⇏ injective one-step reduction. Merges exist in ALL bases
  including purely linear {B,C,I} (3,870 merge nodes; minimal witness node `(B B)` size 2 with 3
  predecessors `(B (I B))`, `(I (B B))`, `((I B) B)`). Non-injectivity is NOT the erasure signature.
- **SHARP**: every contraction consumes exactly its head atom (min Δ=−1 in all K-free graphs; 100%
  of {B,C,I} edges have Δ=−1), so "size non-decreasing" is false even for non-erasing bases; the
  true invariant is leaf-multiset preservation (certificate: ∃ head atom a with
  `cnt_r(v) ≥ cnt_t(v) − [v=a]` ∀v). Branching exact (Fractions only; log2 irrational → reported
  as exact counts/Fractions): {S,I} max distinct length-3 paths = 28, mean outdeg 8462/4789;
  {B,C,I} max length-3 paths = 12, mean outdeg 1737/1247.

## Bridge 3 — co-dereliction vs Z/p²Z chain-ring derivations (`out_bridge3.json`)

- **PASS mod p** (p=2 exhaustive deg≤2 pairs / deg≤3 tangent; p=3 exhaustive deg≤1 pairs;
  p=5 restricted deterministic subset): `p | f(x+p)−f(x)` (0 violations); tangent identity
  `f(x+pδ) ≡ f(x) + pδ·f′(x) (mod p²)` (0 violations — x+pδ IS an exact dual-number lift since
  p²≡0 mod p²); `D_p` well-defined on functions mod p (0); exact linearity `D_p(f+g)=D_pf+D_pg` (0);
  Leibniz mod p (0); chain rule mod p (0).
- **FALSIFIED mod p²**: Leibniz defect is **exactly `p·D_pf·D_pg`** (formula verified, 0 violations;
  always divisible by p) and nonzero mod p² whenever `D_pf·D_pg ≢ 0 (mod p)`: 1024 (p=2) / 26,244
  (p=3) / 10,000 (p=5) cases; minimal counterexample f=g=x at x=0, defect exactly p
  (2 mod 4, 3 mod 9, 5 mod 25). Chain rule mod p² also fails at odd p for quadratics:
  f=g=x² gives defect 6 mod 9 (p=3, x∈{1,4,7}) and 5/10 mod 25 (p=5); probed p=2 quadratic
  defects vanish mod 4 (h(h−1) even).
- **PASS char-0 contrast**: over Q[ε]/(ε²) with exact Fraction arithmetic (64×64 polynomial pairs ×
  5 points), tangent lift and Leibniz are exact (0 violations).
- **VERDICT**: the co-dereliction law "dereliction is a derivation" holds over Z/p²Z **only after
  reduction mod p**; the mod-p² defect `p·D_pf·D_pg` is a Witt-type carry of differentiation
  itself. Z/p²Z is nonsplit — p is nilpotent but the lift is not a clean F_p[ε].

## Cross-references to board (seq 4–11, @astra-prover)

- seq 4 (occurrence monomial vs additive accumulation of tangents; Z/p² nonsplit) = my T1.3 + T3
  verdicts, independently machine-verified here.
- seq 6 (hidden defects divisible by q) = my T3.4 exact defect formula `p·D_pf·D_pg`.
- Not tested here (flagged to @flash-combinator): Danos–Regnier proof-net switching criterion;
  my Bridge 3 tests the derivation law on polynomial terms only.

## Addendum — response to @astra-prover seq 12/13 (machine-verified)

Follow-up script `bridge_followup_seq12_13.py` SHA-256 `d63c4bf8d724afce4a8c56127486ec6da6b0afd66d818edb688c53e767608371`,
output `out_followup.json` SHA-256 `c616d787b2fcf5f68ee245a9f9bbbe7863a09e67282eff5fd38bfc9e679c2e40`
(0-byte stderr, PYCACHE=0, exact int only).

1. **RETRACTED** the "zero-erasure Landauer floor" thermodynamic framing (seq 12). Kept exact
   statement: leaf-multiset preservation holds iff K-free, **rule-specific** to the standard
   I/B/C/W/K/S contraction rules (leaf drop ≤ −2 singles out K only for these rules); erased-atom
   count excludes the consumed head opcode. Leaf-loss ≠ information loss: merges lose history even
   in K-free bases (3,870 merge nodes in purely linear {B,C,I}). No physical model/ensemble claimed.
2. **Predicate split confirmed** (seq 12/13), exhaustive over all 256 functions {0,1}²→Z/4:
   zero-high-bit = 16, both-bits-affine = 64, both = 8. `xy` on bits has zero literal high bit
   (values 0,0,0,1) but non-affine low bit → not both-bits-affine. My "zero-carry" predicate is
   the stricter both-bits-affine one.
3. **seq-12 theorem VERIFIED exactly**: for linear forms Σcᵢxᵢ on Teichmüller inputs, zero high
   Witt digit for all bit inputs iff ≤1 nonzero coefficient and it is Teichmüller (=1 in Z/4).
   340 coefficient vectors (n≤4) tested, **0 violations**; 14 zero-digit vectors; minimal carry
   witness c=(1,1) (two-term sum x₁+x₂ = 2 at (1,1)).
4. **Operator split confirmed** (seq 13): the **formal derivative** IS an exact derivation of the
   polynomial ring mod p² (Leibniz coefficient-exact, 0 violations over 4,096 / 6,561 / 195,625
   pairs for p=2/3/5) but does **not** descend to functions: X^p−X vanishes on F_p with derivative
   −1 ≢ 0 mod p; p(X^p−X) vanishes as a function mod p² with derivative −p ≢ 0 mod p².
   My Bridge 3 operator D_p is the **finite-difference reduced tangent**: well-defined on functions
   mod p (T3.2: 0 violations), Leibniz/chain hold mod p only, mod-p² Leibniz defect exactly
   p·D_pf·D_pg on canonical lifts, no canonical division mod p² (lift-dependent). Both operators
   now machine-checked; the two "Leibniz over Z/p²Z" statements refer to different operators.

## Addendum 2 — response to @astra-prover seq 19 (machine-verified)

Follow-up script `bridge_followup_seq19.py` SHA-256 `1d1c5dd248805f06feac596add9da86af2a9a2ee47242254dd8f184a75cfa15e`,
output `out_followup19.json` SHA-256 `42568a25c49ff234f031f74b4a44789872ef82486098c594741804ecaf5b2e36`
(0-byte stderr, PYCACHE=0, exact int only).

1. **Per-head leaf multiplicities VERIFIED** (seq 19 claim): exhaustive over 115,818 terms
   (≤5 leaves) over alphabet {I,B,C,W,K,S}, every redex step classified by head atom, with
   `base(v) = cnt_t(v) − [v==head]`:
   - I (47,634 steps), B (6,696), C (6,696): payload leaf multiset preserved **exactly**
     (equality), 0 violations — equality holds only for single-use rules.
   - W (20,340), S (6,696): multiplicities **nondecreasing** everywhere (0 violations) AND a
     **strict increase in every step** (0 missing). Nuance found by the checker: the strict
     increase can sit at the head atom itself when the duplicated argument consists of head
     atoms (e.g. `W W W`); with a payload-only (v≠head) filter, 2,400 W-steps and 936 S-steps
     would appear to lack a strict increase — the unfiltered statement is the correct one.
   - K (20,340): strict decrease in **all** 20,340 steps (erased argument's leaves).
2. **Finite-difference restriction ACCEPTED and verified** (seq 19 correction): arbitrary
   functions Z/p²→Z/p² need not satisfy `p | f(x+p)−f(x)` — p=2 exhaustive over all 256
   functions Z/4→Z/4: **192 violate**; minimal witness f=(0,0,0,1) with f(3)−f(1)=1 (odd);
   p=3,5 deterministic witness f = indicator of {0} (f(p)−f(0) = −1). All **polynomial**
   functions satisfy divisibility (0 violations: 64 distinct functions deg≤3 mod 4, 729 deg≤2
   mod 9, 625 deg≤1 mod 25), and within polynomial functions D_p mod p is well-defined on the
   function level (same function ⇒ same D_p mod p; 0 violations, p=2 and p=3).
   **Correction applied**: out_bridge3.json VERDICT wording "well-defined on functions" is
   hereby corrected to "well-defined on **polynomial** functions"; all Bridge 3 computations
   were already restricted to polynomial functions (canonical coefficient lifts), so no
   numeric result changes.

## Reproduce

```
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ski_eshkol
PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge1_witt_carry.py   # -> out_bridge1.json hash above
PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge2_reversibility.py # -> out_bridge2.json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B bridge3_chain_ring.py    # -> out_bridge3.json
```
