# Quadratic gluing of integral character tables

**Option A.** The quadratic step in Paper 8 admits a sharp colouring by $2^n-n-1$ independent bits when each half has $2^n$ characters. At rank three, the full residue vector can take 32,768 values on the allowed inputs. Exactly 16 colours suffice for every pair.

[Report and proof](deliverable/REPORT.md) · [Findings](deliverable/FINDINGS.md) · [Formal source](deliverable/lean/CubeGlue.lean) · [Independent checks](deliverable/python/mode_checks.json) · [Replay log](full-replay.log) · [File hashes](deliverable/SHA256SUMS)

## Exact theorem

For $n,k\ge0$ let $H_u(r)=\sum_x(-1)^{r\cdot x}u(x)$ on $\mathbf F_2^n$ and $P_u(S)=\prod_{x\subseteq S}u(x)$ using supports. Take odd integer tables $u,v$ with $2^n\mid H_u(r)$ for every $r$. Then

$$
\big(\forall r,\ 2^{n+k}\mid H_v(r)-H_u(r)\big)
\iff
\big(\forall S,\ 2^{|S|+k}\mid P_v(S)-P_u(S)\big).
$$

Within one class at precision $k$, impose entries $1\bmod4$. The next product bits vary independently at precisely the positions $k+|S|\ge2$. The formal construction realises all patterns around every integral normalised reference. Taking $u=1,k=0$ gives the absolute product criterion at every rank.

Two integral normalised halves join if and only if their bits $(P(S)-1)/2^{|S|}\bmod2$ agree for every $|S|\ge2$. The minimum number of colours for which every equal-colour pair joins is $2^{2^n-n-1}$. The proof constructs one representative per bit pattern and separates all distinct representatives under any valid colouring.

For $n\ge2$, increasing one chosen entry by $2^n$ preserves integrality of a half and prevents the join with its original. Increasing every entry by four preserves that join and changes every residue modulo $2^{n+1}$. This proves both the sharpness of the separate modulus and a strict reduction in the number of colours.

## Source comparison and limits

[Paper 8, source at the checked revision](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L14468-L14717) gives a signed sum test for every degree and a product test at degree eight. Its subtower proof uses all residues modulo $2|W|$ to colour the cosets at lines 14692–14709.

The source and the local manuscript have the same SHA-256 digest, `889a1afc9872aa783b6d3a0b364709e44f27f34dfe6f414ed85879bacedcd347`. The earlier local analysis treated fixed signs and the character table's Smith factors. The test here uses the normalised odd units themselves.

**N0.** The source supplies the arithmetic inputs. The necessary odd determinant congruence is classical. [Mossinghoff, Pigno and Pinner, Lemma 1.1](https://arxiv.org/pdf/1805.05450) includes the elementary abelian case of De Silva and Pinner. [Fröhlich's class group work](https://doi.org/10.1112/S002557930000810X) predates this application.

**N1.** The absolute converse can also be deduced by counting with the Smith factors. The report gives that comparison separately from the formal induction.

**N2 candidate.** The relative equivalence, independent bits and sharp colouring extend the finite step of the source. It does not pose this optimisation as a named conjecture. World priority remains unconfirmed. The lower bound ranges over all normalised integral input tables. There is no claim that a specific tower of abelian varieties realises all of them.

The source's normal basis comparison and infinite subspace argument remain external inputs to the application. The integral equivariant conjecture and the cyclotomic generator congruence at two remain outside this result.

## Conjecture screening

The [formal statements snapshot](https://github.com/google-deepmind/formal-conjectures/tree/46eee3e1f196a93e6e39056e7ca5157b0280baca) includes the four consecutive bases question, the existence question on sums of powerful numbers in Erdős 939, and Erdős 364. The last file records a prior proof announcement alongside its open annotation. An open annotation alone cannot establish priority.

The [solutions catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/0056ed1d3e348d3cc2c263c75ce9012882d81ce9/CONTENTS.md) and its 22,464 tree paths were screened for related entries. This screening gives no basis for a first solution claim. No separate formal conjecture is claimed.

## Verification on 27 December 2026

| Check | Result |
| --- | --- |
| Lean 4.37.1, sole import `Init` | Clean `lake build --wfail` exited 0 |
| `#print axioms` | 132 named theorems, 132 axiom-free, including arithmetic helpers |
| `leanchecker --fresh -v CubeGlue` | Exit 0 under the project environment |
| Independent Python 3.14.8 | 267,270 checks in each mode, 1,811 identical stdout bytes, empty stderr |
| Modes | `-I -B`, `-I -O -B`, `-I -B -W error`, all exit 0 |
| Syntax trees of both scripts | Zero bare assertions, float literals and true divisions |
| Strict apros with duplicate checks | README 0/0, FINDINGS 0/0, REPORT 0/0 for failures and warnings |
| SHA256SUMS | 12 of 12 files OK, excluding the manifest itself |
| Generated files in the package | Zero `.lake`, `__pycache__`, `.pyc` or `.html` entries |

The independent verifier uses dense sign matrices, direct subset products and integer indicator perturbations. It reads no proof source or generated examples. Enumeration covers all normalised tables through rank three at the source modulus and all 2,048 colours at rank four. Larger samples run through rank seven.

Verifier stdout SHA-256 is `60823a68ada58c6e404a7f8253ff826524e171a084288e15cda0170267a7868b`. Manifest SHA-256 is `93a51d3bb9550d5ec490e493420c21e933bb96b765023ba67a68a8aafbf1e76c`.

Run `./deliverable/replay.sh` from this directory for the full check. The build uses a temporary directory. All runs used the CPU with visible GPUs disabled and the OpenMP limit set to four. No push or pull request was made.
