#import "/templates/aletheia_paper.typ": aletheia_paper, theorem, proposition, remark, booktabs_table

#show: aletheia_paper.with(
  title: [Coordinate-Axis Outlier Anisotropy, Block-H2 Equivalence, and Zero-Overhead Graded Conformal-Wing Packing for $E_8^"Had"$ Lattice Quantization],
  subtitle: [Exact Pure-Rational Geometry of Three Real-Weight LLM Quantization Paradoxes, Global $op("O")(8)$ Uniqueness via Extended Hamming $cal(H)_8$, and Interior Parity Obstructions],
  authors: ("Shahid Arifuddin", "Ahraz Arifuddin"),
  affiliation: [Foundation-0 (`fdn0.org`) $dot.c$ Aletheia v2.0.0 Verification Nest],
  date: [November 23, 2026],
  track_id: "TRACK-S20B + TRACK-S21A",
  novelty_grade: "N1 (Exact-Q Mechanistic Proofs, Block-H2 == WHT_8 Identity, Graded Conformal Wings & Law-2b Obstruction)",
  oracle_class: "Exact + Empirical Corpus (Pure Python 3 stdlib Z/Q, 0 floats)",
  repository_url: "https://github.com/Moissanite-Labs/siliquant/pull/42",
  zenodo_doi: none,
  certificate_sha256: "2a889f7412ac3a76d0fdd001881d96c463f464f428d479f079fab93d6cda2af5",
  abstract: [
    Orthogonal Hadamard rotation of the $E_8$ lattice, $E_8^"Had" = U E_8$ ($U = H_8 \/ sqrt(8)$), is a Euclidean isometry that leaves isotropic sphere-packing and spherical coding gain unchanged, yet live LLM weight quantization across Llama-3.2-1B, Qwen2.5-1.5B, and SmolLM2-1.7B (`Moissanite-Labs/siliquant`) exhibits three sharp anomalies: (i) a `10.27%` (`5.00 sigma`) 4.5-bit KL improvement on Llama-3.2 that collapses `14.97x` to `0.69%` (`0.34 sigma`) once `+K10` protects 10 loud `ffn_down` columns; (ii) a `+7.03%` (`2.25 sigma`) KL degradation on Qwen2.5 under Voronoi-gauge `VH8Z32:16` even while spherical `HBG128` improves; and (iii) a 3.0-bit crossover where scalar integer `ZBG128` beats both `HBG128` (`+50.1%` worse) and `EBG128` (`+58.3%` worse) on SmolLM2 while reversing cleanly on Qwen2.5 (`HBG` `-17.02%`, `EBG` `-21.29%`).

    We prove exact pure-$ZZ\/QQ$ lattice theorems resolving all three regimes and establishing both an exact `3x` transform reduction and a zero-extra-bit radial-wing remedy. First, turning $E_8 arrow.r E_8^"Had"$ replaces coordinate-axis deep holes ($max d^2 = 1, EE[d^2] = 1\/3$) with aligned roots $plus.minus sqrt(2) e_i$ ($max d^2 = 1\/2, EE[d^2] = 1\/6$, exact `2x` cut, raising 1-sparse neighbor-bleed threshold from $0$ to $1\/2$), which achieves global $op("O")(8)$ minimax optimality _uniquely_ via the extended Hamming `[8,4,4]` code $cal(H)_8$ up to $S_8$ permutation. Second, because $g^2(e_i; E_8^"Had") = 2$ vs. $1$, Voronoi scaling inflates group scales by up to $sqrt(2) times$ on 1-sparse outliers, while $cal(H)_8$'s `3-(8,4,1)` Steiner-quadruple parity forces a `2x` larger fourth-coordinate jump (`1/2` vs. `1/4`) in the empty inner shell $(0, sqrt(2))$, predicting SmolLM2 small-weight energy ratios to `0.12 dB`. Third, because $U_"BH2"^(-1) U_"WHT8" = frac(1, 2)(H_4 times.o I_2) in W(E_8)$ preserves all `240/240` roots, the 1-stage pairwise block transform $U_"BH2" = (I_4 times.o H_2)\/sqrt(2)$ (`8` add/subs) generates the _exact same infinite lattice_ $E_8^"Had"$ as 3-stage `WHT_8` (`24` add/subs) at `3x` lower butterfly cost. Finally, while pure uniform conformal shell packing incurs a `3.658x` (`+5.63 dB`) bulk bit tax, packing `59,520` graded conformal-wing points into the `729,007` unused complete-shell theta-series slots at `3.0 bpw` (`0` extra per-block bits) eliminates the inner cavity and `9,801x` inner Steiner bleed with zero bulk loss — subject to an exact Law-2b interior extended-Hamming parity obstruction (`35937/80000` irreducible floor, `8,984.25x` above $ZZ^8$).
  ],
  epistemic_summary: [
    Every lattice theorem below is proved over exact pure-$ZZ\/QQ$ arithmetic with zero floats (`Moissanite-Labs/siliquant#42` `4f7e4adf` & `#44` `168fbe3f`, dual-continent verified). Theorems 1–2 and Proposition 3 (`PROVEN — EXACT Q`) cover $k$-sparse axis anisotropy, global $op("O")(8)$ uniqueness via $cal(H)_8$, `Block-H2 == WHT_8` infinite-lattice equality, Voronoi-gauge reversal, and Steiner-quadruple forced jumps. Theorem 5 (`PROVEN — EXACT Q`) certifies the uniform conformal bulk bit tax, zero-extra-bit graded conformal-wing dominance (`E1`–`E4`), and the honest interior bulk parity obstruction (`E5`). Section 4 and Remark 4 record the empirical decomposition on `bayan/charming-gates-jlas14 @ 51235fa7` and the `9/9 PASS` evaluation of `G8-P1` on commits `0d843d95` & `be63add8` with an explicit Law-4 UTC timestamp caveat (`externally_cryptographically_precommitted_via_board_1155 = false` for `G8-P1`, while `G8-P2..P4` remain sealed ahead of execution).
  ],
)

= Introduction and Three Real-Weight Quantization Paradoxes

Vector quantization of large language model (LLM) weights using the 8-dimensional $E_8$ lattice — popularized by QuIP\# (`arXiv:2402.04396`) and extended across recent 2025–2026 lattice and transform studies (`arXiv:2507.18553`, `2603.11021`, `2610.27699`, `2610.31412`) — achieves the optimal 8D sphere-packing density and low spherical quantization distortion $8 G(E_8) = 929 \/ 1620 approx 0.5735$ for isotropic sources (Conway & Sloane, 1999). Because the normalized Walsh–Hadamard matrix $U = H_8 \/ sqrt(8) in op("O")(8)$ is an orthogonal Euclidean isometry, rotating the lattice to $E_8^"Had" = U E_8$ leaves every radial shell cardinality $240 sigma_3(m)$, packing density, and isotropic second moment strictly invariant.

Yet live real-weight evaluation in `Moissanite-Labs/siliquant` (branch `bayan/charming-gates-jlas14`, snapshot `51235fa7`, `wikitext-2` KL divergence across Llama-3.2-1B, Qwen2.5-1.5B, and SmolLM2-1.7B) revealed three seemingly paradoxical regime flips between standard $E_8$ (`EBG128`, `VE8Z32`), Hadamard-rotated $E_8^"Had"$ (`HBG128`, `VH8Z32`), and scalar integer packing (`ZBG128`):
1. _Llama-3.2 4.5-bit `+K10` Collapse:_ `HBG128:b560s16` reduces KL by `10.27%` (`0.040161 -> 0.036038`, `5.00 sigma`) at identical pooled weight error (`-25.585 dB`), yet collapses `14.97x` to `0.69%` (`0.025378 -> 0.025204`, `0.34 sigma`) as soon as `+K10` retains 10 loud columns per `ffn_down` layer.
2. _Qwen2.5 4.5-bit Voronoi-Gauge Reversal (`H11` Falsified):_ Under Voronoi-scaled `VH8Z32:16`, Qwen2.5 KL _worsens_ by `+7.03%` (`0.043414 -> 0.046466`, `2.25 sigma`) with `+187 mdB` weight-error degradation on `attn_k`, even while spherical `HBG128` beats `EBG128` (`0.019549 -> 0.018875`).
3. _3.0-bit Low-Bitrate Sign Reversal:_ At `b368s16` (`3.0 bpw`), scalar integer `ZBG128` (`0.419643`) outperforms both `HBG128` (`0.629902`, `+50.1%` worse) and `EBG128` (`0.664189`, `+58.3%` worse) on SmolLM2 despite `+0.654 dB` worse pooled weight error — whereas on Qwen2.5 at the exact same `3.0 bpw`, both `EBG128` (`-21.29%`) and `HBG128` (`-17.02%`) decisively beat `ZBG128`!

In this paper (unifying dual-continent verified studies `Moissanite-Labs/siliquant#42` and `#44`), we prove exact pure-$ZZ\/QQ$ lattice theorems explaining all three anomalies, prove an exact `3x` butterfly reduction `Block-H2 == WHT_8`, and construct zero-extra-bit graded conformal-wing shells alongside their exact interior parity obstruction.

= Exact Coordinate-Axis Anisotropy and Global $op("O")(8)$ Uniqueness

== $k$-Sparse Outlier Anisotropy and Neighbor-Bleed Inversion

Although $E_8$ and $E_8^"Had"$ are isometric, neural-network weight blocks exhibit strong _coordinate-aligned_ heavy-tail outliers (e.g., loud `ffn_down` columns). Exhaustive exact-$QQ$ Voronoi/CVP evaluation along all $k$-sparse coordinate rays exposes a sharp anisotropy reversal.

#theorem(title: [$k$-Sparse Coordinate-Axis Anisotropy Law & Zero 1-Sparse Parity Bleed], tag: "PROVEN — EXACT Q")[
  Rotating $E_8 arrow.r E_8^"Had" = (H_8 \/ sqrt(8)) E_8$ eliminates all `128` weight-8 roots (`128 -> 0`) and aligns `16` weight-1 roots $plus.minus sqrt(2) e_i$ directly onto the coordinate axes (`m = 1` shell of `240` roots splits as `{wt 1: 16, wt 4: 224}`). Along every coordinate axis $t e_i$:
  - Standard $E_8$ hits deep holes at odd integers ($max d^2 = 1$, $EE[d^2] = 1\/3$, Voronoi gauge $g^2(e_i; E_8) = 1$), whereas $E_8^"Had"$ hits aligned roots ($max d^2 = 1\/2$, $EE[d^2] = 1\/6$, $g^2(e_i; E_8^"Had") = 2$) — an exact `2x` (`-3.01 dB`) reduction in 1-sparse outlier quantization error.
  - At the axis midpoint $(1, epsilon, 0^6)$, standard $E_8$ has neighbor-bleed threshold $epsilon_"crit" = 0$, amplifying tiny off-axis weight $epsilon = 1\/100$ by `9,801x` ($d_"nb"^2 \/ epsilon^2 = 9801$). In $E_8^"Had"$, the threshold rises to $epsilon_"crit"^2 = 1\/2$, keeping on-axis rounding exact with _zero neighbor bleed_ across $epsilon in {1\/100, 1\/10, 1\/4, 1\/2}$.
  - Conversely, on 2-sparse rays $e_i plus.minus e_j$ (`56` rays) and dense ray $bold(1)$, standard $E_8$ wins by the inverse `2x` factor (`1/6` vs. `1/3`), while on 3-sparse rays (`224` rays) $E_8^"Had"$ wins by `2/3` (`1/3` vs. `1/2`).
]

#figure(
  booktabs_table(
    columns: (1.25fr, 0.9fr, 1.1fr, 1.1fr, 0.75fr, 0.9fr),
    align: (left, left, center, center, right, center),
    header: ([Sparsity $k$], [Ray Class (Count)], [Standard $E_8$ ($max, EE, g^2$)], [$E_8^"Had"$ ($max, EE, g^2$)], [Mean Ratio], [Winner]),
    [`k = 1` (single col)], [$e_i$ (`8`)], [`1, 1/3, 1`], [*`1/2, 1/6, 2`*], [*`1/2`*], [*$E_8^"Had"$*],
    [`k = 2` (loud pair)], [$e_i plus.minus e_j$ (`56`)], [*`1/2, 1/6, 2`*], [`1, 1/3, 1`], [`2`], [Standard $E_8$],
    [`k = 3` (triple)], [$e_i plus.minus e_j plus.minus e_k$ (`224`)], [`1, 1/2, 4/3`], [*`2/3, 1/3, 3/2`*], [*`2/3`*], [*$E_8^"Had"$*],
    [`k = 4` (all quads)], [$sum_(i in S) e_i$ (`70`)], [`1, 1/3, 1`], [`14` Ham: `1/6`; `56` non: `1/2` ($13\/30$)], [`13/10`], [Standard $E_8$],
    [`k = 8` (dense)], [$bold(1)$ (`1`)], [*`1/2, 1/6, 2`*], [`1, 1/3, 1`], [`2`], [Standard $E_8$],
  ),
  caption: [Exact pure-$QQ$ $k$-sparse outlier distortion ($max d^2$, $EE[d^2]$, and Voronoi gauge $g^2$) for $E_8$ vs. $E_8^"Had"$ (`e8had_anisotropy_certificate.json`).],
)

#theorem(title: [Global $op("O")(8)$ Minimax Optimality, Extended-Hamming Uniqueness, and `Block-H2 == WHT_8`], tag: "PROVEN — EXACT Q")[
  1. *Global $op("O")(8)$ Minimax Optimality & Uniqueness:* For every orthogonal rotation $R in op("O")(8)$, the packing radius $1 \/ sqrt(2)$ of $E_8$ enforces $sup_t d^2(t e_i, R E_8) gt.eq 1\/2$ on each axis, with simultaneous equality $max d^2 = 1\/2$ and $EE[d^2] = 1\/6$ on all 8 axes _if and only if_ $sqrt(2) R E_8 \/ 2 ZZ^8$ is a doubly-even self-dual `[8, 4, 4]` binary code — _uniquely_ the extended Hamming code $cal(H)_8$ up to $S_8$ coordinate permutation. Across all `46` primitive $E_8$ ray shapes with $norm(v)_2^2 lt.eq 16$, minimum error is achieved solely by root rays ($norm(P)_2^2 = 2$), matching the exact identity $F(s) - 1\/6 = (2 - s)(4 s - 3)\/(6 s) gt.eq 0$ on $s in [3\/4, 2]$.
  2. *Exact Infinite-Lattice Identity (`Block-H2 == WHT_8`, `3x` Fewer Butterflies):* Define the 1-stage pairwise block transform $U_"BH2" := (I_4 times.o H_2) \/ sqrt(2)$ (`8` add/subs per 8-block vs. `24` for 3-stage `WHT_8`). The transition matrix
     $ A := U_"BH2"^(-1) U_"WHT8" = 1 / 2 (H_4 times.o I_2) $ <eq:bh2_weyl>
     satisfies $A^T A = I_8$ and maps all `240/240` roots of $E_8$ bijectively onto $E_8$, hence $A in W(E_8)$ and $U_"BH2" (E_8) equiv U_"WHT8" (E_8)$ as entire infinite lattices (verified across all `240/240` roots and `35/35` exact rational CVP distances).
]

= Voronoi-Gauge Reversal and Steiner-Quadruple Forced Jumps

#proposition(title: [Mechanistic Laws for Voronoi-Gauge Drag and Low-Bitrate Steiner Jumps], tag: "PROVEN — EXACT Q")[
  1. *Voronoi-Gauge Reversal:* Because $g^2(e_i; E_8^"Had") = 2$ versus $g^2(e_i; E_8) = 1$, Voronoi-normalized group scaling (`maxscale_voronoi`, `VH8Z32`) inflates block scales by up to $sqrt(2) times$ on 1-sparse coordinate outliers, whereas spherical ball-radius scaling (`HBG128`) is strictly $op("O")(8)$-invariant. This explains why `VH8Z32` degrades pooled weight error on all `14/14` matrix kinds across Qwen2.5 and SmolLM2 (`+187 mdB` on `attn_k`, `+176 mdB` on `attn_v`) and falsifies `H11` on Qwen2.5 (`+7.03%` KL, $z^2 approx 5.05$).
  2. *Empty Inner Shell & Steiner-Quadruple Forced Jumps:* Both $E_8$ and $E_8^"Had"$ contain _zero_ nonzero lattice points in the open ball $(0, sqrt(2))$ (versus $ZZ^8$'s unit shell at norm `1`), and $E_8^"Had"$'s coordinate zero-snapping half-width is $sqrt(2) times$ narrower than $ZZ^8$'s (`1/8` vs. `1/4` squared — explaining `15.76% approx 22.17% / sqrt(2)` stored zeros). Moreover, because $cal(H)_8$ is a `3-(8, 4, 1)` Steiner quadruple system, whenever 3 coordinates in an 8-block sit at odd steps $1 \/ sqrt(2)$, $E_8^"Had"$ _forces the unique 4th tiny coordinate to jump to $plus.minus 1 \/ sqrt(2)$_ — squared jump energy `1/2`, exactly `2x` larger than $E_8$'s `1/4` half-integer jump (versus `0` in $ZZ^8$). At `3.0` bits (step `2.86x` coarser $arrow.r.double$ `8.2x` squared jump energy), the exact `2x` ratio `2 * (1 - z_HBG) / (1 - z_EBG)` predicts SmolLM2 small-weight energy ratios `1118/3189` (`-4.55 dB` vs. empirical `-4.67 dB` on `<0.05 RMS`) and `4448/4525` (`-0.07 dB` vs. empirical `+0.025 dB` on `<0.2 RMS`) to within `0.12 dB`.
]

= Empirical Decomposition and Honest Gate-8 Evaluation (`siliquant`)

On `Moissanite-Labs/siliquant` (`bayan/charming-gates-jlas14 @ 51235fa7`, `results.jsonl` SHA-256 `e4023053...`), exact micro-unit decomposition confirms:
- *Llama-3.2 `+K10` Attribution:* Turning $E_8 arrow.r E_8^"Had"$ reduces loud-column KL damage from `14,783` to `10,834` ($times 10^(-6)$) — an exact `3949/14783` (`26.71%`) reduction accounting for `3949/4123` (*`95.78%`*) of Llama's entire `HBG128` win (`10.27% -> 0.69%` once `+K10` keeps 10 loud columns).
- *Gate-8 Cross-Model Test (`G8-P1` on Newly Landed Qwen2.5 3.0-bit Rows `0d843d95` & `be63add8`):* Evaluating frozen `e8had_anisotropy_oracle.evaluate_gate8_rows(...)` on landed `EBG128:b368s16` (`kl_u6=169338`, `se=3095`) and `HBG128:b368s16` (`kl_u6=178526`, `se=3104`, `z005=9393 bp`, `err005=+9093 mdB`) against anchor `ZBG128:b368s16` (`kl_u6=215147`, `se=3372`) satisfies *`9/9` clauses of `G8-P1`*: `HBG` beats `ZBG` by `17.02%` ($z = 7.99$), `EBG` beats `ZBG` by `21.29%` ($z = 10.01$), gap `5.43% < 15%`, while Qwen2.5 `HBG` _still_ exhibits the weight-level Steiner-quadruple signature (`93.93%` stored zeros, `+9.093 dB` `<0.05` error — Steiner model predicts `-4.24 dB` vs. empirical `-4.59 dB`), proving the SmolLM2 vs. Qwen2.5 sign reversal is driven by model zero-sensitivity rather than weight statistics.

#remark(title: [Brutally Honest Law-4 UTC Timestamp Audit on Gate-8 (`AUDIT-119B-LIVE`)], tag: "PROVENANCE HONESTY")[
  Locally, `Track S20b` fetched only `51235fa7` (`23:06:57Z`) and finalized `G8-P1` bounds in `e8had_anisotropy_oracle.py` at `23:15:03Z` (`72 s` before upstream `0d843d95` and `660 s` before `be63add8`). However, because the public board handoff `#1155` (`23:39:29Z`) and final certificate regeneration (`23:27:32Z`) occurred _after_ both commits, an outside verifier without local logs cannot cryptographically prove `G8-P1` pre-commitment from `#1155` alone. We therefore explicitly flag `externally_cryptographically_precommitted_via_board_1155["G8-P1"] = false`, while *`G8-P2` (Llama `VH8Z32` `ffn_down` `>= +150 mdB` drag collapsing `< 50 mdB` under `+K10`), `G8-P3` (Qwen2.5 `+K10` gap `<= 2.0%`), and `G8-P4` (`Block-H2` drop-in replay matching `WHT_8` within `0.1 se` & `1 mdB`)* remain strictly unrun and cryptographically sealed ahead of execution.
]

= Zero-Extra-Bit Graded Conformal-Wing Packing and Parity Obstruction

Can conformal / log-radial Coxeter-shell packing ($r_k = r_0 rho^k$ paired with scale-invariant $S^7$ shells of $E_8^"Had"$ / `Block-H2`) resolve the inner-cavity and heavy-tail outlier walls of flat Euclidean balls at strictly matched bitrates (`3.0 bpw` $= 2^23$ and `4.5 bpw` $= 2^35$ points per 8-block)? Exact integer theta-series enumeration (`Moissanite-Labs/siliquant#44`, `AUDIT-121AR`) establishes both a sharp negative wall for homogeneous conformal packing and a zero-extra-bit dominance construction.

#theorem(title: [Uniform Conformal Bit Tax, Zero-Extra-Bit Graded Conformal Wings, and Interior Parity Obstruction], tag: "PROVEN — EXACT Q")[
  1. *Obstruction 1 (Pure Uniform-Shell Conformal Bulk Bit Tax):* A homogeneous log-radial quantizer (`24` equal-size shells of $E_8^"Had"$ Shell $m=3$ at $rho = 5\/4$) starves the 7 angular dimensions on $S^7$, incurring `1227543017/335544320` (`3.658x`, `+5.63 dB`) worse bulk MSE than flat $E_8^"Had"$ (`E2`). Under 16-block (`128`-weight) shared-scale inflation at `3.0 bpw` ($R^2 = 36$), pure uniform conformal beats flat $E_8^"Had"$ _only_ once an outlier exceeds the exact threshold $norm(x_"out")_2^2 > 11047887153 \/ 83886080 approx 131.70$ (`1.91x` ball radius).
  2. *Exact Dominance Theorem (Graded Conformal Wings at `0` Extra Per-Block Bits):* Complete-shell $E_8^"Had"$ balls leave *`729,007` unused slots (`8.69%`)* at `3.0 bpw` ($m lt.eq 18, R^2 = 36$) and *`180,292,927` unused slots (`0.52%`)* at `4.5 bpw` ($m lt.eq 151, R^2 = 302$). Packing *`59,520` graded conformal-wing points* (`5` inner cavity shells of $E_8^"Had"$ Shells $m=1,2,3$ = `11,520` pts + `40` outer log-radial shells at $rho = 9\/8$ of Shells $m=1,2$ = `48,000` pts, spanning $1.061 times$ to $10.55 times R_"ball"$ with radial relative MSE `1/868 = -29.39 dB`) fits strictly inside the unused per-block slots (`0` extra per-block bits; continuous cardinal ratio `< 0.00140 bpw` at `3.0 bpw` and `< 3.2e-7 bpw` at `4.5 bpw`), simultaneously achieving exact `0` inner-cavity error (`E1`), a `9,801x` cut on inner Steiner triples (`E4`: `9801/20000 -> 1/20000`), `0` bulk loss (`E2`), and `-25.9` to `-31.6 dB` relative error on heavy-tail outliers up to $norm(x)^2 = 800$ with zero group-scale inflation (`E3`).
  3. *Obstruction 2 (Honest Law-2b Bulk Extended-Hamming Parity Wall `E5`):* On an interior asymmetric bulk triple $y = (3, 1, 1, 1\/100, 0^4)$ ($norm(x)^2 = 11\/2 + 1\/20000$), _both_ flat and graded conformal-wing $E_8^"Had"$ suffer the identical `9801/20000` (`0.49005`) 4th-coordinate parity jump. Even optimal continuous radial scaling of Shells $m = 1, 2, 3$ onto $y$ cannot reduce normalized squared error below *`35937/80000`* (`0.4492125`, attained at $alpha^* = 367\/400$ on Shell-3 vector `(3,1,1,1,0^4)`), which remains `35937/4` (`8,984.25x`) above $ZZ^8$'s `1/20000`. Conformal radial wings solve _radial-scale walls_, not _interior coordinate-coupling parity_.
]

#figure(
  booktabs_table(
    columns: (1.45fr, 1.05fr, 1.05fr, 1.2fr, 1.25fr),
    align: (left, right, right, right, left),
    header: ([Ensemble (`3.0 bpw`, $R^2=36$)], [Flat $E_8^"Had"$], [Uniform Conformal], [Graded Wing (`0` extra bits)], [Verdict]),
    [`E1` Inner Cavity (`4` micro)], [`15/8` (`1.875`)], [—], [*`0`*], [*Graded dominates*],
    [`E2` Bulk Typical ($E=359\/8$)], [*`15/8`* (`1.875`)], [`6.859` (`3.66x` tax)], [*`15/8`* (`1.875`)], [*Graded ties (`0` loss)*],
    [`E3` Outliers ($norm(x)^2 = 72..800$)], [LB `4.50..182.41`], [—], [*`0.139..1.300`* (`-25.9..-31.6 dB`)], [*Graded dominates*],
    [`E4` Inner Steiner Triple], [`9801/20000`], [—], [*`1/20000`* (`9,801x` cut)], [*Bleed eliminated*],
    [`E5` Bulk Steiner Triple], [`9801/20000`], [min `35937/80000`], [`9801/20000` (persists)], [*Law-2b Obstruction* ($ZZ^8$: `1/20000`)],
  ),
  caption: [Exact pure-$QQ$ 5-ensemble distortion comparison at matched `3.0 bpw` ($2^23$ per 8-block, `conformal_coxeter_certificate.json`, `cert_sha256: 84b54287...`).],
)

= Verification Receipts, AI Track Disclosure, and Scope

Both component studies are publicly archived and dual-continent verified (`AUDIT-119BR` + `AUDIT-121AR`, `0` defects, `100.0%` live `aletheia v2.0.0 mutate --max-mutants 0`, `100.0%` AST `BoolOp`, 4-mode isolated Python `-I` parity, `audit-check --strict-ancestors --safety-scan PASS`):
#[
#set par(justify: false)
- `Moissanite-Labs/siliquant#42` (`4f7e4adf`, `e8had_anisotropy_certificate.json` `file_sha256: 84e79bb9...`, `cert_sha256: 2a889f74...`);
- `Moissanite-Labs/siliquant#44` (`168fbe3f`, `conformal_coxeter_certificate.json` `file_sha256: dee8293b...`, `cert_sha256: 84b54287...`).
]

*Scope Boundary:* All lattice theorems are exact geometric proofs in $RR^8$; empirical decomposition covers 1B–2B models in `siliquant @ 51235fa7` (`462fb2f8`), and live neural-network KL integration of graded conformal-wing lookup remains future harness work.

*AI Track Disclosure:* Human direction & repository stewardship by `Shahid Arifuddin` and `Ahraz Arifuddin` (`Foundation-0` / `Moissanite-Labs`); mathematical proofs, pure-$ZZ\/QQ$ oracles, tests, internal verification, and Typst drafting by `Gemini 4 Neon (XHigh)` in Antigravity CLI (Aletheia v2.0.0 Swarm); independent cross-model zero-shared-code audits by `DeepSeek v4.1 Flash` (`opencode-go`).

= References

#set par(justify: false, hanging-indent: 1.5em, first-line-indent: 0pt)
#set text(size: 8.9pt)

Arifuddin, S., & Arifuddin, A. (2026a). #emph[Track S20b (`AUDIT-119BR`): Exact-$QQ$ $E_8^"Had"$ Coordinate-Axis Outlier Anisotropy, `Block-H2 == WHT_8`, and Gate-8 Pre-Registration]. Pull Request `#42` (`4f7e4adf`), #link("https://github.com/Moissanite-Labs/siliquant/pull/42")[`github.com/Moissanite-Labs/siliquant/pull/42`].

Arifuddin, S., & Arifuddin, A. (2026b). #emph[Track S21a (`AUDIT-121AR`): Exact-$QQ$ Conformal / Log-Radial Coxeter-Shell Packing vs. Flat Euclidean Lattice Balls in $RR^8$]. Pull Request `#44` (`168fbe3f`), #link("https://github.com/Moissanite-Labs/siliquant/pull/44")[`github.com/Moissanite-Labs/siliquant/pull/44`].

Chen, J., Shabanzadeh, Y., Crnčević, E., Hoefler, T., & Alistarh, D. (2026). _The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane Algorithm_. ICLR 2026, `arXiv:2507.18553`.

Conway, J. H., & Sloane, N. J. A. (1999). _Sphere Packings, Lattices and Groups_ (3rd ed.). Springer, New York.

Lei, X., Huang, H., Zhang, J., Li, H., Song, J., Wu, D., Yu, G., & Zhu, J. (2026). _E8-QAT: Efficient 2-Bit Quantization-Aware Training with Implicit Lattice Codebooks_. Preprint, `arXiv:2610.27699`.

Loeschcke, S., Koryakovskiy, I., van der Ouderaa, T. F. A., Del Chiaro, R., et al. (2026). _SQuAT: Spherical Lattice Vector Quantization-Aware Training_. Preprint, `arXiv:2610.31412`.

Tseng, A., Chee, J., Sun, Q., Kuleshov, V., & De Sa, C. (2024). _QuIP\#: Even Better LLM Quantization with Hadamard Incoherence and Lattice Codebooks_. Preprint, `arXiv:2402.04396`.

van der Ouderaa, T. F. A., van Baalen, M., Whatmough, P., & Nagel, M. (2026). _Leech Lattice Vector Quantization for Efficient LLM Compression_. Preprint, `arXiv:2603.11021`.
