# Exact 2-adic valuations of binary Krawtchouk coefficients

This study proves when a binary Krawtchouk coefficient is nonzero and gives the exact power of two dividing it. The proof and two independent integer checks form a self-contained bundle for Foundation-0/math0.

Let $K(A,B,k)$ be the coefficient of $x^k$ in $(1-x)^A(1+x)^B$. Write $n=A+B$, $r=v_2(n)\ge1$, and $\delta=1+v_2(A)+v_2(k)-r$. If $1\le A\le k\le n$, $A<2^r$, at least one of $A,k$ is odd, and $\delta\ne0$, then

$$
v_2(K(A,B,k))=v_2\binom{n}{k}+\min(0,\delta).
$$

For power-of-two totals and $k<n$, the boundary consists of the admissible triples where $A=n/2$ or $k=n/2$. Every coefficient on that boundary vanishes. Other even totals admit both zero and nonzero boundary examples. The [manuscript](MANUSCRIPT.md) gives the proof, the boundary analysis and exact zero witnesses.

## Replay

Run from the bundle directory with Python 3.10 or later. The verifiers use the standard library.

```sh
python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The check rebuilds the certificate, checks all eight manifest entries and runs the mutation and guard controls. Temporary files go outside the bundle. Run `python3 -I -B verify_bundle.py --write` to regenerate the certificate, receipt and manifest after source edits.

| File | Purpose |
| --- | --- |
| [verify_krawtchouk_2adic.py](verify_krawtchouk_2adic.py) | Signed binomial convolution and term-by-term rational checks |
| [independent_oracle.py](independent_oracle.py) | Integer recurrence and binary digit counts |
| [mutate_krawtchouk_2adic.py](mutate_krawtchouk_2adic.py) | Live arithmetic mutations, certificate tampering and crash controls |
| [verify_bundle.py](verify_bundle.py) | Coverage, path, manifest and Python source checks |
| [CERTIFICATES.json](CERTIFICATES.json) | Exact coefficients, valuations and finite coverage counts |
| [BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) | Per-control outcomes and the replay output digest |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Digests of the other eight files |

Both engines checked 93,665 coefficients through $n=64$, with 3,568 qualifying triples and 1,184 zeros outside the theorem region. Eight additional qualifying triples reach $n=512$. The control suite measures 24 source mutations, 28 certificate rejections across the two engines, 16 crashes and 62 guard rejections.
