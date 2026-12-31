# Strong edge colouring of double covers of complete bipartite graphs

Every double cover of $K_{p,q}$ has a strong edge colouring with at most $pq$ colours. The strong chromatic index equals $pq$ exactly when the binary sign matrix, after switching its first row and column to zero, has rank at most one. At higher rank, a diagonal triple saves one colour. Edge-disjoint triples save one colour each.

The [manuscript](MANUSCRIPT.md) proves the criterion for every $p,q\ge 1$ and gives the colouring construction. At higher rank the construction certifies upper bounds. The general bipartite degree-product conjecture remains outside the scope of the proof.

## Classical foundations

Fouquet and Jolivet introduced strong edge colouring in 1983. Erdős and Nešetřil posed the strong chromatic index problem in 1985, and Erdős published it in 1988. The parameter counts the fewest colours whose classes are induced matchings. [Fouquet and Jolivet (1983)](https://combinatorialpress.com/ars/vol16a/) · [Erdős (1988)](https://webmail.math-inst.hu/~p_erdos/1988-27.pdf)

Faudree, Gyárfás, Schelp and Tuza studied the bipartite case, where $\chi'_s(K_{p,q})=pq$ gives the basic example. [Faudree et al. (1990)](https://combinatorialpress.com/ars/vol29b/)

The Brualdi–Quinn Massey conjecture, recorded by Mahdian, asks whether $\chi'_s(G)\le\Delta_A\Delta_B$ for every bipartite graph. [Brualdi and Quinn Massey (1993)](https://doi.org/10.1016/0012-365X(93)90286-3) · [Mahdian (2000)](https://www.cs.toronto.edu/dcs/theses/MSc/1999-00/Mahdian.msc.pdf)

The cover convention uses signed-graph switching. Changing the sheet labels over a vertex flips its incident signs and gives an isomorphic cover. [Zaslavsky (1982)](https://doi.org/10.1016/0166-218X(82)90033-6)

## Exact checks

The **primary verifier** uses binary row reduction, the projection to an eight-cycle at rank one, and a colouring built from a nonsingular minor. The **independent oracle** builds the cover and the square of its line graph, searches for maximum independent sets, and computes rank by counting the nullspace. The engines share the certificate format and use separate implementations.

Both engines exhaust 669 normalized matrices across ten shapes, including all 512 of shape $4\times4$. They verify equality in 117 cases and a strict upper bound in 552. Six explicit certificates include savings of two, three, and four colours for $K_{5,6}$, $K_{6,7}$, and $K_{8,8}$ covers, respectively.

## Reproduce

Run from the bundle directory with Python 3.10 or later. The verifier uses the standard library.

```sh
python3 -I -B verify_bundle.py --root . --check
sha256sum -c SHA256SUMS.txt
```

The check compares isolated, optimized, and warnings-as-errors replays. Temporary work stays outside the bundle. The receipt records the live counts and rejection outcomes. The colour table in each certificate is ordered by base row, base column, then left sheet, with the sheet varying fastest.

| File | Contents |
| --- | --- |
| `verify_ore_double_covers.py` | Primary verifier and colouring construction |
| `independent_oracle.py` | Independent graph and rank checks |
| `mutate_ore_double_covers.py` | Paired source faults, certificate alterations, and crash controls |
| `verify_bundle.py` | File and arithmetic checks, replay parity, and receipt verification |
| `CERTIFICATES.json` | Six sign matrices, ranks, triple packings, and colour tables |
| `BUNDLE_RECEIPT.json` | Computed verification results |
| `SHA256SUMS.txt` | Digests of the other eight files |

Either engine accepts `--math-only` or `--certificate-only`. Rejections use exit status 10 for mathematics, 11 for certificate data, 12 for file and environment guards, and 13 for timeouts.
