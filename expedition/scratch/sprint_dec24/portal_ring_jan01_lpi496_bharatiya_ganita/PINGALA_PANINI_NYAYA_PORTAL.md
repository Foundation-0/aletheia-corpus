# Pingala, Panini, Navya-Nyaya — Phase-1 portal (`LPI-496`)

Phase-1 discovery only. No Lean, no PR, no packaging. Every count below is from `probes/panini_karaka_sivasutra.py`. Certificate `probes/panini_karaka_sivasutra_cert.json`, `result_sha256 = 59ff7b9699e9855d2a1979391f39a86873ceda5cfd5b116e130d0622c1925f8c`.

Corpus already in `epistemic_rag.sqlite`: `op:panini_c1p_partition`, `op:pingala_binary_hypercube`. Those two stay `N0`. This note does not re-prove the 43-pratyāhāra consecutive-ones theorem.

Read before the probe: `bayt_al_hikma_43_body.md`, `weft_loom_104_body.md`, `kernels_103_full.md`. Weft `#104` asks for `E(x) = (C, R)` and lists adversarial edits: negation, role swap, quantifier, scope, time, evidentiality, ambiguous pronouns. Kernels `#103` records a one-word polarity failure: the same operand triple is written for "X's partner is Y" and "X's partner is not Y".

## 1. Pāṇini: kāraka, vibhakti, vivakṣā, vipratiṣedha, asiddha

### Own terms

The six kāraka names are assigned by condition, one name only (`1.4.1`):

| sūtra | condition | name | nominal ending when not on tiṅ (`2.3`) |
| --- | --- | --- | --- |
| `1.4.24` | fixed point of departure | apādāna | pañcamī |
| `1.4.32` | recipient | sampradāna | caturthī |
| `1.4.42` | most effective means | karaṇa | tṛtīyā |
| `1.4.45` | locus | adhikaraṇa | saptamī |
| `1.4.49` | primary patient | karman | dvitīyā |
| `1.4.54` | the participant presented as independent | kartṛ | tṛtīyā (`2.3.18` also covers karaṇa) |

`1.4.2 vipratiṣedhe paraṃ kāryam`, on the Kāśikā reading used here: when two rules of equal strength both apply, the later sūtra in the Aṣṭādhyāyī wins. Apavāda, nitya, and antaraṅga are stronger and are outside that clause. Vivakṣā is an edit of the condition vector before those rules run. It is not an extra kāraka.

`8.2.1 pūrvatrāsiddham`: a tripāḍī rule is asiddha for every earlier rule. Kātyāyana's anti-feeding clause: the earlier rule does not see the tripāḍī output.

The śivasūtra spine is used here only as the domain language of `7.3.101–103`. Interval `yaÑ` (y through the marker after `bh`) contains `bh` and excludes `s`. Interval `jhaL` contains both.

### Checked conflicts

Kāśikā on `1.4.2`, stem-final short `a`:

| input | rules that fire | earliest | paratva (`1.4.2`) | traditional form |
| --- | --- | --- | --- | --- |
| `bhyām` (dual, initial `bh`) | `7.3.102` only | ā | ā | vṛkṣābhyām |
| `su` (plural, initial `s`) | `7.3.103` only | e | e | vṛkṣeṣu |
| `bhyas` (plural, initial `bh`) | both | ā | e | vṛkṣebhyaḥ |

Paratva and the traditional form agree on this equal-strength pair. The earliest rule does not.

`rājan + bhis`, shape only:

| scheduler | affix left behind |
| --- | --- |
| feeding (tripāḍī output visible to `7.1.9`) | `ais` (rājaiḥ shape, wrong for the n-stem) |
| `8.2.1` asiddha | `bhis` (rājabhiḥ shape) |

Kāraka paratva on condition vectors:

| conditions | name assigned |
| --- | --- |
| `{instrument, locus}` | adhikaraṇa (`1.4.45` later than `1.4.42`) |
| `{instrument}` | karaṇa |
| `{independent}` | kartṛ |
| `{patient}` | karman |
| `{patient, independent}` forced together | kartṛ |

The last row is what paratva does if both predicates are turned on. The causative causee is karman only when it is not marked svatantra. The causer is the independent one (`1.4.54`). The probe does not claim `1.4.52` loses to `1.4.54` under the traditional predicate split.

Voice is residual relative to kāraka. The same `(kartṛ, karman)` pair realized once as kartari and once as karmaṇi changes vibhakti and keeps the kāraka tuple.

### Typed map toward bayt `#43` / weft `#104`

Proposed split, tested and not adopted as an identity:

- `C` candidate = kāraka tuple after vivakṣā
- `R` candidate = prayoga plus vibhakti

Eleven sentences, nine labeled pairs. Inferences in the certificate are computed from the kāraka atoms plus the Navya-Nyāya tag when the tag is not a plain assertion. They are not a second hand label.

| pair kind | same world | same kāraka | same surface subject | same participant bag | same derived atoms |
| --- | --- | --- | --- | --- | --- |
| voice (2 pairs) | yes | yes | no | yes | yes |
| vivakṣā promotion (2) | yes | no | no | no | no |
| promotion vs role swap | no | no | no | yes | no |
| role swap | no | no | no | no | no |
| locus vs instrument | yes | no | yes | yes | no |
| polarity | no | yes | yes | yes | no |
| absence kind | no | no | no | yes | no |

Shared kāraka atoms on the key/lock promotion: `{karman:lock}` only. `karana:key` is in the unpromoted tuple and absent after promotion. Shared atoms of that promoted tuple with the genuine swap: empty.

What this shows, and no more:

1. Surface subject treats passive voice as a role change. The kāraka tuple does not. That part matches weft's `C`/`R` split: prayoga and vibhakti are residual if the kāraka tuple is kept.
2. Vivakṣā promotion keeps the world id and changes the kāraka tuple. Kāraka is therefore not a world invariant. Weft `#104` lists role swap and does not list same-world promotion. A scorer that only sees "the syntactic agent changed" cannot separate them. The participant bag merges the promoted key/lock sentence with the swapped one, because both mention `{key, lock}`.
3. Locus vs instrument keeps the surface subject and the world id, and changes the kāraka atom (`adhikaraṇa` vs `karaṇa`). A subject-only label merges them. `2.3.18` already records a related surface collapse: tṛtīyā hosts both kartṛ and karaṇa.
4. Polarity keeps the kāraka tuple. The kāraka graph does not see the kernels `#103` negation failure. The absence tag does.

The label that separates these classes is the triple `(world id, kāraka tuple, absence term)`, with prayoga stored beside it as residual. That triple is an annotation schema for the benchmark. It is not a theorem that kāraka equals conceptual content.

### Śivasūtra compression on the vibhakti inverse images

Family of five sets on a six-name alphabet: `{kartṛ, karaṇa}`, `{karman}`, `{sampradāna}`, `{apādāna}`, `{adhikaraṇa}`. This is the nominal-ending inverse image, with tiṅ left out because tiṅ depends on prayoga.

`240/720` orders have the consecutive-ones property. Descriptor cost at 3 bits per index: spine `18` + intervals `30` = `48`. Naive bitset: `30`. The interval code is larger. It does not compress this vocabulary, and it is not a kernels `#103` win.

The 14-sūtra, 43-class compression remains the RAG `N0` result. Ibn Munʿim's constrained-word count is a length DP. It was not re-implemented here, and it is a different operator from both the interval query and the conflict scheduler.

### Verdict

`N1` as a missing pair class in the weft `#104` adversarial list: same world, different kāraka, by vivakṣā. `HOLD_NO_PR`. No prover step.

Refused: kāraka equals neural attention; kāraka is Turing-complete; kāraka is the language-independent event graph; śivasūtra interval codes compress the six-role family.

## 2. Piṅgala and Nārāyaṇa Paṇḍita

### Own terms

`naṣṭa` / `uddiṣṭa`: the Chandaḥśāstra bijection between ranks `1 .. 2^n` and guru/laghu strings. `meru-prastāra`: the binomial row. Unrestricted compositions (`samāsika`) are gap masks of length `n-1`, the same bijection. Fixed-weight masks use the combinatorial number system on those binomials. Nārāyaṇa's cows: `a_n = a_{n-1} + a_{n-k}` with `a_0 = ... = a_{k-1} = 1`. For `k = 3` and `k = 4` that sequence equals the number of compositions of `n` with parts in `{1, k}`, checked through `n = 30`.

### Ranking measurements

| object | result |
| --- | --- |
| `naṣṭa`/`uddiṣṭa`, `n = 1..10` | `2046/2046` roundtrip. The `n <= 8` part duplicates `op:pingala_binary_hypercube`. |
| full dyadic leaf masks, length 8 and 16 | `65792/65792` roundtrip. Rank width / mask width = `1/1`. |
| weight-2 masks of length 16 | `C(16,2) = 120`, rank width `7`, save `9` bits |
| weight-4 masks of length 32 | `C(32,4) = 35960`, rank width `16`, save `16` bits |
| weight-2 masks of length 32 | `C(32,2) = 496`, rank width `9`, save `23` bits |
| Dyck paths, semilength `1..7` | `625/625` rank/unrank. Narayana rows sum to the Catalan number on each of those seven lengths. |
| plane-tree index vs raw Dyck word | semilength 4: `8` bits to `4` (`C = 14`); semilength 8: `16` to `11` (`C = 1430`); semilength 12: `24` to `18` (`C = 208012`) |

The full-mask ratio is `1` because the codomain has size `2^n`. Piṅgala ranking does not compress a dense dyadic certificate. The combinadic saving appears only when the weight is known and small. No live `LPI-492` / `navier-stokes#30` certificate file was in this workspace; the masks are the mathematical type, generated here. The Dyck saving against a raw `2n`-bit word is the usual Catalan gap, about `(3/2) log2(n)` bits. It is a hash-free index for plane binary trees. It is not a new compression theorem.

### Cow roots against the `LPI-454` clock

The Stage 1B clock base of order `k` is the root `> 1` of `P_k(X) = X^k - (X^{k-1} + ... + 1)`. For `k = 3` that is `X^3 - X^2 - X - 1`. `γ_3 < 26/27` is a return supremum of that clock. It was not recomputed here.

The cow polynomial is `X^k - X^{k-1} - 1`.

`k = 3`. One real root, bracketed after 48 dyadic steps by `3222825221565/2199023255552 < ψ < 412521628360321/281474976710656`. The tribonacci root sits strictly above that upper bound: `129428299147031/70368744177664 < τ`. Complex conjugate modulus squared equals `1/ψ < 1`, so ψ is Pisot and not Salem. Signature `(r1, r2) = (1, 1)`, norm `+1`, Dirichlet unit rank `1`. Same rank obstruction already recorded for the tribonacci unit. ψ is not the clock base.

`k = 4`. `X^4 - X^3 - 1` is irreducible over Z (no rational root, no quadratic factor with `bd = -1`). Two real roots: one in `(1, 2)`, one in `(-1, 0)`. The product of the positive root with the absolute value of the negative root has certified lower bound `179164260451159131379089280499/158456325028528675187087900672 > 1`, so the complex modulus is strictly inside the disk. Pisot, not Salem. Signature `(2, 1)`, norm `-1`, full unit rank `2`. The cow constant itself generates a rank-1 subgroup. No second fundamental unit was computed, so no 2-dimensional sail was built. The field is not totally real and not cubic. Its polynomial is not `X^4 - X^3 - X^2 - X - 1`.

### Verdict

`N0` on the `LPI-454` escape. `N0` on dense certificate compression. Combinadic indexing is ready if a real mask distribution has bounded weight; that distribution was not measured. `HOLD_NO_PR`.

## 3. Navya-Nyāya and NOR + composition

### Own terms

An absence cognition has a counterpositive (pratiyogī), a locus (anuyogī), a relation (sambandha), and a limitor (avacchedaka). Anyonyābhāva is mutual absence, here tested only for absence under identity. Atyantābhāva is constant absence of a delimited counterpositive at a locus. This is not an entrywise Boolean operation on a pair of arbitrary relations.

### One-way interpretation that holds

Universe of 3 points. Relations are 9-bit masks. On 5 limitor masks and 6 relations (`30/30`):

- avacchedaka`(P, R) = Δ_P ; R`
- anyonyābhāva of identity `= NOR(I, I)`, the diversity relation
- the locus diagonal of atyantābhāva equals `NOR(NOR(I, I), V ; (Δ_P ; R))`, and that value is a subset of `I`

`Δ_P` is the partial diagonal. Swarm AC already treats singleton diagonals as generators. The limitor, on this reading, is composition with that diagonal. It is not a third primitive.

### Subalgebra claim, refused

Depth-3 closure under composition, avacchedaka, the one diversity relation, and atyanta diagonals, starting from `R = {(0,1)}` and `S = {(0,2)}`, has 75 relations. `NOR(R, S)` has popcount 7 and is outside that set. NOR of two relations that are inside the set also lands outside it. The image is not closed under the two Swarm AC operations.

So the absence/limitor fragment interprets into NOR + composition plus partial diagonals. Navya-Nyāya, under these constructors, is not a subalgebra of the Tarski–Givant / NOR+composition algebra, and atyantābhāva is not arbitrary NOR.

The kernels `#103` polarity bug is the absence bit weft already lists as negation. The limitor distinguishes which property is absent. That is a typed form of the scope axis weft already lists. Useful as an annotation. Not a new algebra, and not a fix for the 1536-to-24 bottleneck that wiped the negation direction.

### Verdict

Refuse the subalgebra identification. Keep the one-way map. `N1` annotation only. `HOLD_NO_PR`.

## Unlocks

1. Add vivakṣā pairs to the bayt `#43` / weft `#104` battery, each item carrying world id, kāraka tuple, prayoga, and an absence term as separate fields. Score promotion against role swap and against voice. This is a benchmark edit.
2. Do not spend a kernels `#103` compression budget on interval codes for the six kārakas. Measured cost `48` bits against a `30`-bit bitset.
3. If an actual `LPI-492` leaf mask is weight-bounded, the combinadic index is already exact on the sizes above. No such file was ranked here.
4. The cow quartic is a rank-2 unit group of signature `(2, 1)`. A sail test still needs a second independent unit, and it does not replace the totally real cubics `x^3 - 3x - 1` and `x^3 - x^2 - 2x + 1`.
5. Encode avacchedaka as `Δ_P ; R` when a negation's limitor matters. Do not add a third relation-algebra primitive for it.

Overall: `HOLD_NO_PR`. Nothing here is `ESCALATE_TO_PROVER`.
