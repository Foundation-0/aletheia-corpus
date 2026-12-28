# SOP-27 Why-Peel — Ordinary Laver Inverse Limit & Second-Order Arithmetic

Labels stripped (Law 5). Peel target: the certified bedrock of the claim "the inverse
limit of the finite Laver tables interprets full second-order arithmetic, unconditionally."
Every stratum below was re-verified by an independent blinded audit (fresh Lean 4.37.1
build, kernel replay, axiom audit, and a zero-shared-code Python reimplementation);
see `AUDIT_FLASH_OPUS56_V27_VERDICT.md`.

---

## Peel 1 — Why does `(L, *)` interpret full second-order arithmetic WITHOUT the `p_m(1) → ∞` large-cardinal hypothesis?

**Bedrock.** The classic route to the inverse limit of Laver tables runs through the row
of the generator `1`: Laver showed that *if* the periods `p_m(1)` of `1` in `A_m` grow
unboundedly (which he derived from an I3 rank-into-rank cardinal), then the inverse limit
is the free left-distributive algebra on one generator. Whether `p_m(1) → ∞` holds
unconditionally is a famous open problem.

**The peel.** This construction never touches the row of `1`. The number codes are the
2-adic integers `e_k = −2^k`, and their rows are *tame by direct computation*:

    e_k ∘ x = (x mod 2^k) + e_k        (composition truncates to the low k bits)

so the row of `e_k` has period **exactly `2^k` in every `A_m` with `m ≥ k`** — an
elementary fact, verified independently by the auditor for all `m ≤ 12`, all `k`.
The chaotic row (`1`, period exponent recorded as 0,1,2,2,3,3,3,3 for m=1..8, unboundedness
open) and the tame dyadic rows (`−2^k`, period always `2^k`) are **algebraically
separated**: every formula in the interpretation quantifies over number codes, their
compositions, and digit sets — the period of `1` enters nowhere. The one hard combinatorial
step (the absorption theorem bounding periods of masks) is proved by induction on the
width exponent `c` with explicit multipliers, again with no hypothesis on `p_m(1)`.

**What the large cardinal would buy** is freeness of `L` on one generator — a different
statement, not needed here. What is needed for second-order arithmetic is only: distinct
codes with known periods, definable membership, and full comprehension — all elementary.

**T4 false-bedrock check (no hidden strength):** fresh `#print axioms` on all 18 headline
theorems shows only `[propext, Classical.choice, Quot.sound]` (two kernel `decide` checks
use none); grep confirms zero `sorry`/`axiom`/`native_decide`; no Lean statement has a
period-of-`1` hypothesis. Confirmed.

**Falsifiable next predictions:** (a) period of `e_k` = `2^k` for m = 13..16, all k
(auditor confirmed m ≤ 12); (b) the interpretation's formulas remain meaningful even in
any world where `p_m(1)` is bounded — this is a theorem here, so the falsifiable content
is: *no* counterexample table `A_m` exists in which some `e_k` row period deviates from
`2^k`.

---

## Peel 2 — Why are the number codes `−2^k` (not `+2^k`), and why does `k ∈ x ⇔ e_k∘x = e_{k+1}∘x` turn every 2-adic element into an exact bitmask with no external coordinates?

**Bedrock.** The nonidentity idempotents of the composition `∘` (where `a∘b = a*(b+1)−1`)
are exactly the codes. In complement form (`z = 2^m − 1 − a`), `∘` becomes an operation
`•` on bitmasks with `z • w ⊆ z`; idempotents `z • z = z` are classified (Lean
`idem_mask`) as exactly the initial segments `z = 2^k − 1`, which in element form are
`−2^k = 2^m − 2^k`. `+2^k` is a single one-bit and is **not** idempotent — it cannot
serve as a code. Independently verified: idempotents of `∘` in `A_m` are exactly
`{0} ∪ {2^m − 2^k}` for m = 1..8.

**The peel.** As a 2-adic integer, `−2^k` is the mask with zeros in positions `< k` and
ones in all positions `≥ k`. Composing with it *truncates*: `e_k ∘ x = (x mod 2^k) + e_k`
keeps the low `k` bits of `x` and forces the rest to ones. Comparing two consecutive
truncations isolates exactly one bit:

    e_k∘x = e_{k+1}∘x  ⇔  (x mod 2^k) − 2^k = (x mod 2^{k+1}) − 2^{k+1}  ⇔  bit k of x = 1.

So membership is *internal*: the digit set of `x` is read off by composing `x` with the
codes themselves — no external coordinates, no pairing function, no encoding layer.
Extensionality (`ext_mem`: elements with equal digit sets are equal) plus comprehension
(`comprehension`: every set of naturals is the digit set of a unique element) make every
element of `L` an exact bitmask and every bitmask an element. Verified independently for
m = 1..8 (bit extraction and the truncation identity `e_k∘x = x | e_k` hold for all x).

**T1/T2 false-bedrock checks:** `T1` — `∘` is definable in the bare language `{*}` with no
constants (`Comp(c,a,b) ⇔ ∀x c*x = a*(b*x)`; uniqueness because `c*1 = c+1` recovers `c`,
Lean `isComp_iff` + `faithful`). `T2` — there are no extra idempotents masquerading as
numbers (`isNum_iff`: `Num(e)` holds **iff** `e = code k` for some `k`). Both confirmed
by fresh kernel replay and by the independent Python classification.

---

## Peel 3 — Why does addition `i + j = k` work via complementary maximal masks, and what is the exact gap found in the manuscript's side claim?

**Bedrock.** The formula `i + j = k` says: there exist two set-codes `a, b` that
partition the numbers below `k` (`n ∈ a ⇔ n ∉ b` for `n < k`), both *maximal* (full
masks: their rows contain every supermask), with periods `2^i` and `2^j`. A full mask
with `r` ones has period exactly `2^r` (Lean `Full.isOrd`), so complementary full masks
with `i` and `j` ones filling `k` positions force `i + j = k` (Lean `partition_sound`),
and the aligned-block construction (built from the binary digits of `i−1` and `j−1`)
proves such pairs exist for **all** `i, j` (Lean `partition_lemma`, edge cases `i=0` or
`j=0` handled by the empty and complete masks). Both directions are in Lean
(`add_iff`); the auditor independently reproduced the partition counts for every
width m = 1..12, all positive, matching the recorded JSON exactly.

**Why the naive mask fails (the internal gap).** The obvious choice — ones exactly in
positions below `i`, i.e. the interval mask `2^i − 1` — is *not* maximal: for `i = 1`
it is the element `1`, which in `A_4` has three zero bits but period **4, not 8**
(kernel-checked in `Concrete.lean`, independently recomputed). So the partition lemma
genuinely needs the aligned power-of-two block construction; this is stated honestly
in `MATHEMATICS.md` §3.

**The exact gap in the manuscript's side claim.** The manuscript claimed `L` is
distinguishable from its dense countable subalgebras. As a statement about first-order
theories this is **false**: by downward Löwenheim–Skolem, `L` has a countable elementary
substructure; it contains every definable element, hence all integers, so it is dense —
a dense countable subalgebra *elementarily equivalent* to `L` exists. What survives:
(i) no countable subalgebra is *isomorphic* to `L` (it codes only countably many sets of
naturals, while `L` codes all of them); (ii) the computable elements form a dense
countable subalgebra in which arithmetical comprehension fails, so its theory genuinely
differs. The deliverable states this correction explicitly (`MATHEMATICS.md` §7) — no
overclaiming (Law 4 satisfied).

**T3 false-bedrock check:** partition existence is proved for all widths, not just
computed ones — confirmed by fresh build of `partition_lemma` plus independent
existence counts at m = 1..12.

---

## Peel 4 — Why is `Aut(L)` trivial, and what distinguishes full inverse-limit semantics from dense countable subalgebras?

**Bedrock.** An automorphism of `(L, *)` preserves every formula in the language `{*}`.
It therefore preserves `Num`, hence permutes the number codes; it preserves the definable
order `≤` on codes, so by induction along the order it **fixes each `e_k`** (Lean
`rigid`, proved for any bijective homomorphism). It then preserves `Mem`, i.e. every
digit of every element, so by extensionality it is the identity. Elementary rigidity —
no geometry, no topology, just formula preservation plus the well-order of the codes.
Independently confirmed at finite level: `Aut(A_m)` is trivial for m = 1..6 (auditor:
brute force m ≤ 3, generator-forced enumeration m = 4,5,6).

**Full semantics vs dense countable subalgebras.** `L` has *full powerset semantics*:
every set of naturals has a unique code (`comprehension`). A countable subalgebra codes
only countably many sets, so it can never be isomorphic to `L` — that is the real
distinction, and it is second-order, not first-order. First-order theory does **not**
distinguish `L` from its dense countable elementary substructures (Löwenheim–Skolem);
what does distinguish the computable subalgebra is failure of arithmetical comprehension.
The peel resolves the apparent tension: rigidity is about *automorphisms* (structure
preserving bijections), while the subalgebra gap is about *elementary equivalence* —
different notions, and the manuscript's side claim conflated them (the gap of Peel 3).

---

## Peel 5 — Law-5 operator cross-pollination: is `a ∘ b = a * (b + 1) − 1` a genuine bare-operator bridge to prefix-consistent dyadic quantization / mod-`2^m` lifting?

**Honest answer: semantically genuine, formally NOT a bare-operator identity.**

- *Where the bridge is real:* composition with the code `e_k = −2^k` **is** dyadic
  quantization — `e_k ∘ x = (x mod 2^k) + e_k` truncates `x` to `k` bits, and the
  inverse limit's coherence condition `val(m+1) mod 2^m = val(m)` **is** prefix
  consistency of the dyadic expansion. The reduction maps `A_{m+1} → A_m` are
  homomorphisms (Lean `laverMul_reduce`), so mod-`2^m` lifting is structure-preserving,
  not just set-theoretic. Same(e_k, x, y) ⇔ x ≡ y (mod 2^k) is exactly "equal after
  quantization to k bits."
- *Where it fails the bare-operator test:* the identity `a ∘ b = a * (b + 1) − 1`
  smuggles three constants (`1`, `+`, `−`). In the pure language `{*}`, `∘` is **not a
  term** — it exists only as the *definable relation* `Comp(c,a,b) ⇔ ∀x c*x = a*(b*x)`.
  So any claim of the form "the bare operator `∘` equals prefix-consistent quantization"
  is a false analogy at the syntactic level; the true statement is relational and
  second-order-ish: *the unique `c` satisfying `Comp(c,a,b)` behaves as quantization
  when `a` is a code*.
- *Verdict:* the cross-pollination is a genuine mathematical bridge at the semantic
  level (truncation = composition with `−2^k`; lifting = the coherent inverse limit),
  but it must be stated through the definable `Comp` relation, never as a bare-operator
  term identity. Claiming the latter would be vocabulary smuggling and fails Law 5.

---

## Certified bedrock (summary)

1. Finite Laver tables exist, are left distributive, and reduce along `mod 2^m` — proved
   in Lean for all `m`, kernel-replayed, axioms clean; independently recomputed.
2. Number codes `−2^k` are exactly the nonidentity `∘`-idempotents, with period exactly
   `2^k` — no large cardinal, no period-of-`1` hypothesis anywhere.
3. Membership, order, successor, maximality, period, and addition are all definable in
   `{*}` alone and proved equivalent to their intended meanings (both directions of
   `add_iff`).
4. Full comprehension holds; `Aut(L)` is trivial; the countable-subalgebra side claim is
   corrected honestly (Löwenheim–Skolem gap stated, not hidden).
5. On-paper-only items (multiplication via squares, converse translation, subalgebra
   remarks) are labeled as such — no overclaiming.

## Falsifiable next predictions (register)

| # | Prediction | Status |
|---|---|---|
| P1 | period of `e_k` in `A_m` is exactly `2^k` for m = 13..16, all k | confirmed through m = 12 by auditor; extends |
| P2 | `Aut(A_m)` trivial for m = 7, 8 | confirmed through m = 6 by auditor; extends |
| P3 | maximal-mask counts continue 2,4,8,14,24,38,58,84,120,166,226,300,… (m=13 next) | confirmed through m = 12; m ≥ 13 open to computation |
| P4 | partition counts stay positive at every width m ≥ 13 | confirmed through m = 12; theorem says all m |
| P5 | no `A_m` exists where the truncation identity `e_k∘x = (x mod 2^k) + e_k` fails | confirmed m ≤ 12; theorem says all m |
