# What the Lean package proves

The [paper’s code directory](https://github.com/AI45Lab/Cryptography/tree/main/matrix-completion) contains a README, a manuscript PDF and a Lean archive. Its recovery theorem concerns a **fixed real matrix**. The algebraic identifiability argument over arbitrary fields in Appendix B lies outside this formalisation. A smaller sufficient constant follows by keeping the exponent used in the printed proof. This changes the numerical guarantee only.

## Source and dependencies

- [Paper](https://arxiv.org/html/2612.05894v1) → [directory revision](https://github.com/AI45Lab/Cryptography/tree/d28caf395af4279dd8d6d4e72512b9ce4608fdbddab9c1035d6f9db34393bae5/matrix-completion) → [Lean ZIP](https://raw.githubusercontent.com/AI45Lab/Cryptography/d28caf395af4279dd8d6d4e72512b9ce4608fdbddab9c1035d6f9db34393bae5/matrix-completion/matrix_completion_verification.zip). The revision and main downloads agreed byte for byte. The 118,289-byte archive contains 68 files, including 59 modules under `GrowingRank/`. The accompanying [PDF](https://github.com/AI45Lab/Cryptography/blob/main/matrix-completion/matrix_completion_jmlr.pdf) has different bytes from the arXiv PDF. The paper references here refer to arXiv v1.
- The README credits [Sage-Turing Agent](https://arxiv.org/abs/2611.21299) and links the [first author](https://github.com/FanPUYen). Neither is a proof dependency. At inspection the [branch list](https://github.com/AI45Lab/Cryptography/branches) contained only main, and the [open PR list](https://github.com/AI45Lab/Cryptography/pulls) was empty. Public metadata searches returned 74 repositories for [AI45Lab](https://github.com/AI45Lab) and 13 for the first author. No second matrix-completion package was evident by name. Hugging Face APIs returned empty lists of models, datasets and spaces by author and collections by owner for both exact handles. These searches cannot exclude other accounts.
- Lean 4.35.0, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and [CSLib](https://github.com/leanprover/cslib/tree/5b56df99362532c46e1175381fbbdd755bd56030). All ten dependency revisions matched `lake-manifest.json`. The run reused a matching Mathlib build. A partial local CSLib checkout was completed from the pinned public tarball and all 377 tracked file and symlink contents checked against Git’s index.

| Artifact | SHA-256 |
|---|---|
| Lean ZIP | `28d65766fb17fd333af4068c9edb7a7b90500beb9f4d7ddf18500ae7a4f89ac4` |
| ZIP `lake-manifest.json` | `a0729bc7012226e28f9cb23c80817e3c142edda22190d44110d9dbf8a6395c88` |
| ZIP `GrowingRank/ManuscriptTheorem.lean` | `5a6be6e4a960d345f39187d76e9b79cb80d7bceab68454c794f2641184060667` |
| Repository PDF | `32daeda02b752c19ac5509825537d75b6cc019a1ac77a762b46edfd148e26cc4` |

## Statement correspondence

All module names below are relative to `GrowingRank/`. The namespace is `MatrixCompletion.Manuscript`.

| Source | What was checked |
|---|---|
| `MatrixModel`, `RecoveryEvent`, `SamplingLaws` | `CompactSVD` supplies orthonormal columns, positive singular values and reconstruction. The leverage bound applies on both sides. The conclusion compares the sum of square roots of Gram eigenvalues strictly against every distinct feasible matrix. The three means use words with repeated positions, uniform fixed-cardinality masks, and weights $p^{\lvert\Omega\rvert}(1-p)^{n^2-\lvert\Omega\rvert}$. |
| `ManuscriptTheorem`, `ManuscriptOriginalTheorem`, `OriginalRecovery` | Theorem 1 uses $n≥2$, $r>0$, supplied SVD and $r/n≤μr/n≤1$. The declared witnesses are $C=2^{43}$ and $C'=4C$. With $t=Cμnr\log(2n)$, the thresholds are $m≥t$ for independent draws, $\min(\lceil t\rceil,n^2)≤m≤n^2$ without replacement and $p≥\min(1,4t/n^2)$ for $0≤p≤1$. Success is at least $1-n^{-3}$ for each model. |
| `TwoPoint`, `BlockLowerBound`, `BlockNormalization` | Proposition 3 supplies two targets with exactly $\ell$ differing entries and worst-case risk at least $(1-p)^\ell/2$, including randomised decoders. This is separate from the upper-bound proof. |
| `OrderedCertificate`, `DegreeRepresentation`, `SummedCertificate` | Uniform averages over injections, a permutation action on slots, and the uniform tail marginal give the batch representation and telescoping. In Lean, `Y S k` has degree $k+1$. Distinct labels can encode the same position. |
| `BatchEstimate`, `ManuscriptBatchTheorem`, `DegreeParameters` | `Moments.batch_at_1024` gives both estimates of Lemma 7 for arbitrary fixed $Z$ and real $s≥4$. Equation (10) is the maximum of the three normalised norms, and the terminal sum raises Gram eigenvalues to $s/2$. The packaged degree proof uses $d=2^{36}$ and weakens $1-1/s$ to $1/2$. |
| `DegreeConcentration`, `CertificateEvents`, `CorrectionBounds`, `ExactCertificate` | The moment and tail estimates feed a tangent inverse correction. From normal norm $≤1/3$ and Frobenius residual $≤n^{-3}/8$ the Lean proof uses a final normal cap $3/4<1$. Strict duality and tangent injectivity give uniqueness. |
| `SevenSamples`, `scripts/CheckExample.lean` | The source already contains a finite rational check. It uses $(3,4)/5$, $(5,12)/13$, positions $00,00,11,01,00,10,11$ and degrees 1 through 3. Its permutation equality alone is prior work. |

## Numerical strengthening

Keep $z=1-1/s≥3/4$ in [Proposition 9](https://arxiv.org/html/2612.05894v1#S4.SS3) and take $d=x^4$. For $h≥das$ with $a>0$, $s≥4$ and $x≥1$, the ZIP’s estimate is bounded by

$$1024\big(\sqrt{sa/h}+s(a/h)^z\big)≤1024(x^{-2}+2x^{-3}).$$

The second term uses $s^{1/s}≤2$. Requiring this upper bound to be at most $1/64$ gives $x^3≥65536(x+2)$. At 256 it fails by 131072. At 257 it clears by 769. Thus $d=4362470401$, $C=88d=383897395288$ and $C'=1535589581152$. The smaller constant still forces full observation in many finite cases. Failure of this sufficient test at 256 says nothing about recovery failure. The paper already supplies the exponent. The contribution here is an explicit instantiation and its propagation.

## Replay and trust boundary

The untouched upstream build succeeded with 9,112 Lake jobs, including cached jobs. Upstream has style and deprecation warnings. The audit checked 37 declarations against its three-axiom allowlist and required nine transitive dependencies. All passed. The seven-draw example matched 7, 42 and 210 ordered tuples against all 5,040 permutations at each degree. The authors’ replay checked 941 declarations across 58 modules with declarations.

The [local extension](verification/Tighter.lean) adapts the Apache-licensed proof, with [licence](verification/LICENSE-matrix-completion.txt) included. Its theorem `MatrixCompletion.Manuscript.Tighter.recovery` uses the hypotheses and conclusions above with the revised constants. It passed with warnings treated as errors and an explicit traversal requiring the revised contraction, the original `batch_at_1024`, tangent Chernoff and exact uniqueness, while rejecting any route through the original degree bound, iid failure theorem or headline theorem. The kernel checker replayed the extension over its imports. With the extension as root, the manuscript replay passed for 975 declarations across 59 modules with declarations.

Both recovery theorems report exactly `propext`, `Classical.choice` and `Quot.sound`. The supplied replay starts from Mathlib, CSLib’s probability module and the relevant Lean utilities, skips unsafe and partial declarations and rejects project axioms and incomplete proofs in the replay set. This checks manuscript declarations relative to those imports. It does not rebuild all dependencies from an empty kernel or formalise Appendix B. The proof is a numerical refinement of an existing argument. Optimal constants remain open.

## Reproduction

Run from the report directory in Bash with Elan, Git, GNU coreutils, unzip and network access. The cache retrieval step is for a clean installation. The original run used local pinned dependencies as described above.

```bash
set -eu
report=$PWD
work=$(mktemp -d "$report/.matrix-check.XXXXXXXX")
cd "$work"
rev=d28caf395af4279dd8d6d4e72512b9ce4608fdbddab9c1035d6f9db34393bae5
url="https://raw.githubusercontent.com/AI45Lab/Cryptography/$rev/matrix-completion/matrix_completion_verification.zip"
curl -fsSL "$url" -o source.zip
echo '28d65766fb17fd333af4068c9edb7a7b90500beb9f4d7ddf18500ae7a4f89ac4  source.zip' | sha256sum -c -
unzip -q source.zip
cd matrix-completion-lean
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib
lake build GrowingRank
lake env lean GrowingRank/ManuscriptAudit.lean
lake env lean --run scripts/CheckExample.lean
lake env lean --run scripts/ManuscriptReplay.lean
cp "$report/verification/Tighter.lean" GrowingRank/Tighter.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/GrowingRank/Tighter.olean GrowingRank/Tighter.lean
lake env leanchecker --verbose GrowingRank.Tighter
sed 's/GrowingRank.ManuscriptAudit/GrowingRank.Tighter/g;s/MatrixCompletion.Manuscript.manuscript_theorem/MatrixCompletion.Manuscript.Tighter.recovery/g' scripts/ManuscriptReplay.lean > scripts/TighterReplay.lean
lake env lean --run scripts/TighterReplay.lean
```
