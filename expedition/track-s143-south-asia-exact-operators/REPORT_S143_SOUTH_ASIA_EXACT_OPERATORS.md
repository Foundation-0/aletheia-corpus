# Track S143 (`EXP-Q35b`) Report: South Asian Oral, Prosodic, Grammatical & Kerala Exact-$\mathbb{Q}/\mathbb{Z}$ Suite

- **Preregistrations:** `PREREG-W18` (`1440fa5fb2644b0d981fba866b8c6b8a471e6acea94046d4bff30635917d4a87`) & `PREREG-W19` (`45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010`)
- **Thread & Scope:** Phase I Thread `T3` (`Portal 161` / `EXP-Q35b`)
- **Discipline (`Law 5: OWN_TERMS_FIRST`, Zero Language Smuggling):** Every historical operator is encoded faithfully in its own primary algorithmic terms first, then linked to modern operators strictly via explicit algebraic bijections, rational closed-form identities, or provable combinatorial obstructions. Zero floating-point arithmetic, zero `math.log`, zero prose mysticism, and zero uncontrolled laptop energy/power claims (`energy_power_status: "CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS"`).
- **Certificate:** `s143_south_asia_operators_certificate.json` (`result_sha256: 9406c807554ff0e3b35bcb677c01d3828abeed56aa7c84bc5a969df447c933a2`)
- **Verdict:** **`CONFIRMED`** (`3/3` Pillars Exact in $\mathbb{Z}/\mathbb{Q}$, `0` AST Floats/Logs)

---

## Pillar 1: Piṅgala *Chandaḥśāstra* (c. 300–200 BCE) $\leftrightarrow$ `FWHT_256` Boolean Hypercube

### Own-Terms Algorithmic Encoding
In *Chandaḥśāstra* Ch. 8 (vv. 20–35), Piṅgala encodes $n$-syllable poetic meters as binary strings over heavy (`guru = 0`) and light (`laghu = 1`) syllables:
- **`naṣṭa` (8.24–25, unranking):** Given 1-based row index $k \in \{1, \dots, 2^n\}$, repeatedly emit `1` (`laghu`) and replace $k \leftarrow k/2$ if $k$ is even, or emit `0` (`guru`) and replace $k \leftarrow (k+1)/2$ if $k$ is odd.
- **`uddiṣṭa` (8.26–27, ranking):** Scan right-to-left from `acc = 1`, setting `acc <- 2*acc` on `laghu` (`1`) and `acc <- 2*acc - 1` on `guru` (`0`).
- ***Meru-prastāra* (8.34–35):** Exact binomial meter weight histogram $\binom{n}{w}$.
- ***Dvir-ardha* (8.28–31):** Exact $O(\log n)$ binary exponentiation for $2^n$ via halving/subtract-1 reduction and squaring/doubling replay.

### Certified Exact Results & Law-5 Bridge (`FWHT_256`)
| Invariant | Scope | Certified Exact Result |
|---|---|---|
| `naṣṭa` $\leftrightarrow$ `uddiṣṭa` bijection & LSB-first index `k - 1` | Exhaustive $n \in \{1 \dots 8\}$ | **`510 / 510`** (`100%`) |
| *Meru-prastāra* binomial histogram $\binom{n}{w}$ | $n \in \{1 \dots 8\}$ | **`8 / 8`** (`100%`) |
| *Dvir-ardha* $2^n$ exact value & $O(\log n)$ op bound ($\le 2\lfloor\log_2 n\rfloor + 2$) | $n \in \{1 \dots 32\}$ | **`32 / 32`** (`ops(8) = 4`, `ops(32) = 6`) |
| $n = 8$ Gray-code Hamming-1 cyclic adjacency | `256` cyclic edges | **`256 / 256`** (`100%`) |
| Pure-$\mathbb{Z}$ `FWHT_256` involution `FWHT(FWHT(v)) == 256 * v` | `256` entries | **`256 / 256`** (`100%`) |
| Exact `naṣṭa`-indexed Walsh–Hadamard character parity $\sum_y (-1)^{\langle \text{naṣṭa}(x+1), \text{naṣṭa}(y+1)\rangle} v_y$ | `256` output rows | **`256 / 256`** (`100%`) |

- **Law-5 Boundary (Zero Smuggling):** Piṅgala invented binary prosodic combinatorics, bijective ranking/unranking, and binary exponentiation—not spectral Fourier analysis. The certified bridge is the **exact algebraic group isomorphism** between `naṣṭa` on $n=8$ and the $\mathbb{F}_2^8$ butterfly index algebra of `FWHT_256`.

---

## Pillar 2: Pāṇini *Aṣṭādhyāyī* & `14` *Śivasūtras* (c. 500 BCE) $\leftrightarrow$ `C1P` Minimal Sufficient Partition

### Own-Terms Phonological Encoding
Pāṇini linearizes the `42` distinct Sanskrit phonemes into `14` *Śivasūtras* punctuated by `14` silent *it*-markers (`43` phoneme slots total because `h` appears **twice**, at slot `9` in Sūtra 5 `h y v r [T]` and slot `42` in Sūtra 14 `h [l]`). Every grammatical sound class (*pratyāhāra*) is encoded purely as a 2-symbol contiguous interval `(start_phoneme, end_marker)` with zero explicit bitsets or pointer tables.

### Certified Exact Results, Tucker $C_3$ Obstruction & Compression
- **Lossless Contiguous-Ones (`C1P`) Recovery:** **`43 / 43`** canonical *pratyāhāras* (the `41` standard classes plus `cay` and `ra = {r, l}`) recover exact phoneme sets with **`0` false inclusions** and **`0` omissions**.
- **Exact Tucker $C_3$ Obstruction Proof (Why `h` MUST Appear Twice):** Restricting the three canonical *pratyāhāras* `aT`, `zal`, and `yar` to the single-copy triple `{y, sh, h}` yields the exact forbidden Tucker $C_3$ incidence matrix:
  $$\texttt{aT} \cap \{y, \text{sh}, h\} = \{y, h\}, \qquad \texttt{zal} \cap \{y, \text{sh}, h\} = \{\text{sh}, h\}, \qquad \texttt{yar} \cap \{y, \text{sh}, h\} = \{y, \text{sh}\}.$$
  Exhaustive verification across all $3! = 6$ permutations of `{y, sh, h}` certifies **`0 / 6`** valid single-copy linear orderings (ruling out all $42!$ single-copy permutations of the 42 phonemes!). Splitting `h` into two slots `("h", "y", "sh", "h")` restores `3/3` contiguous intervals—and simultaneously allows `val` (`32` consonants, all except `y`) and `ral` (`31` consonants, all except `y, v`) to retain `h` via Sūtra 14.
- **Matched Random-Permutation Null (`200` deterministic pure-integer Fisher–Yates shuffles):** **`0 / 200`** random permutations satisfy `43/43` `C1P` (`max = 3/43`, `mean = 28/25 = 1.12/43` classes).
- **Exact Compression Ratio (Pure $\mathbb{Q}$):** Naive bitsets require `43 × 42 = 1,806` bits; Pāṇini's `(6-bit start, 4-bit marker)` descriptors require `43 × 10 = 430` bits (**`21/5 = 4.20×`** per-class descriptor compression), or `430 + 43 × 6 = 688` bits including the shared 43-slot table (**`21/8 = 2.625×`** total compression).
- **Law-5 Bridge (`Foundation-0/continuum` $\epsilon$-Machine & `Foundation-0/aletheion` Registry Compression):** Pāṇini's *Śivasūtras* realize a zero-defect minimal sufficient contiguous partition ($\delta_{\mathrm{emg}} = 0$ across all 43 classes) where minimal 1-symbol state splitting (`h -> {h_1, h_2}`) is provably necessary and sufficient to kill the Tucker $C_3$ obstruction.

---

## Pillar 3: Mādhava / Kerala School *Antya-saṃskāra* (c. 1340–1425 CE) $\leftrightarrow$ Rational $\pi$ Acceleration

### Exact Rational Telescoping Defect Proofs (Zero Floats)
Writing $\frac{\pi}{4} = S_0(n) + (-1)^n T(n)$ with $S_0(n) = \sum_{k=1}^n \frac{(-1)^{k-1}}{2k-1}$ and exact remainder recurrence $T(n-1) + T(n) = \frac{1}{2n-1}$, Mādhava's three *antya-saṃskāra* rational approximants $R_1(n) = \frac{1}{4n}$, $R_2(n) = \frac{n}{4n^2+1}$, and $R_3(n) = \frac{n^2+1}{4n^3+5n}$ satisfy exact closed-form telescoping defects $\Delta_k(n) := R_k(n-1) + R_k(n) - \frac{1}{2n-1}$ certified identically across all **`49 / 49`** integers $n \in \{2 \dots 50\}$:
$$\Delta_1(n) = \frac{+1}{4(2n-1)(n-1)n} = \Theta(n^{-3}), \quad \Delta_2(n) = \frac{-4}{(2n-1)(4(n-1)^2+1)(4n^2+1)} = \Theta(n^{-5}),$$
$$\Delta_3(n) = \frac{+9}{(2n-1)(n-1)n(4(n-1)^2+5)(4n^2+5)} = \Theta(n^{-7}).$$

### Certified Speedup, Doubling Decay & Historical Rational Brackets (Pure $\mathbb{Q}$)
Using Al-Kāshī's 16-decimal rational bracket $\pi \in \left[\frac{314159265358979323}{10^{17}},\, \frac{314159265358979324}{10^{17}}\right]$:

| Estimator ($4 S_k(n)$) | Asymptotic Error | Conservative Error Cut vs. Raw Leibniz at $n=50$ | $n=25 \to 50$ Doubling Decay Floor (Theory) |
|---|---:|---:|---:|
| Raw Leibniz $S_0(n)$ | $O(n^{-1})$ | `1×` | `1×` (`2^1 = 2`) |
| Mādhava $R_1(n) = \frac{1}{4n}$ | $O(n^{-3})$ | **`>= 10,003×`** | **`7×`** (`2^3 = 8`) |
| Mādhava $R_2(n) = \frac{n}{4n^2+1}$ | $O(n^{-5})$ | **`>= 25,034,967×`** | **`31×`** (`2^5 = 32`) |
| **Mādhava $R_3(n) = \frac{n^2+1}{4n^3+5n}$** | **$O(n^{-7})$** | **`>= 27,871,841,005×`** (`> 2.78 × 10^10×`, clears `10^8×` gate!) | **`126×`** (`2^7 = 128`) |

- **Exact Two-Sided Pure-$\mathbb{Q}$ Enclosure at $n=50$:** $4 S_2(50) < \pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}} < 4 S_3(50) < 4 S_1(50)$, with $|4 S_3(50) - \pi| < 10^{-11}$.
- **Cross-Tradition Rational Bracket Consistency:** $\frac{223}{71}$ (Archimedes) $< \pi_{\mathrm{lo}} < \pi_{\mathrm{hi}} < 4 S_3(50) < \frac{355}{113}$ (Zu Chongzhi) $< \frac{22}{7}$ (Archimedes), and at just $n = 50$ terms $4 S_3(50)$ improves on Zu Chongzhi's `355/113` by **`>= 371,797×`**.

---

## Verification & Reproducibility

```bash
python3 -I -B verify_s143_south_asia_operators.py --check
python3 -I -O -B verify_s143_south_asia_operators.py --check
python3 -I -B -W error verify_s143_south_asia_operators.py --check
python3 -I -B test_s143_r5.py
```
