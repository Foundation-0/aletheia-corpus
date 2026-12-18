# The Collatz conjecture

Start with a positive integer. If it is even, halve it. If it is odd, multiply it by three and add one. Does every starting value eventually reach 1? **The conjecture remains open.**

This project seeks a written proof or disproof. One approach is *first descent*. If every start greater than 1 eventually falls below its starting value, strong induction gives convergence to 1. The difficulty is proving that the drop occurs for every start, however long it takes. [First-descent argument](research/first-descent.md) · [Current results and open steps](docs/STATE.md)

## Research and computations

- **Descent and merger.** An orbit that joins the orbit of a smaller positive start also gives an induction step. Applying published merger criteria covers 82 of the 226 residue classes left open by the depth-12 descent certificate below. [Descent-or-merger argument](research/descent-or-merger.md#applying-three-existing-tests-to-the-226-survivors)
- **Exhaustive verification.** A CUDA adaptation of Vigleik Angeltveit’s sieve verified every positive start below $2^{50}$ in 39.22 seconds on a GTX 1080 Ti. [Algorithm and correctness argument](research/exhaustive-verifier.md) · [Benchmarks and build instructions](verification/cuda/README.md)
- **Explicit positive lower density.** Written proofs with exact integer/rational replay scripts refine Kenny Lau’s explicit log-time positive-density constants (`AxiomMath/CollatzPositiveDensity`): lowering the tower denominator from $2^{2^{2^{163}}}$ to **$2^{2^{2^{32}}}$** (**$-131$ bits**, independently audited: $H\le 26$ Zero-Case-3 `B3` at $A^*=1.73$ with $D_F^{\mathrm{eff}}\le 267{,}293$ + coupling-free $q=13$ window + 24-phase VMVT seed; tower 33 earlier across 8 Opus lanes; 1-step $2^{2^{2^{43}}}$, Weyl $2^{2^{2^{39}}}$, $B < 2^{111}$; 100% Zero-Case-3 end-to-end with $B < 2^{122}$), bootstrap $\log_2 B_F(b)$ from $88.12$ to $38.29$, census $\log_2 B_F(o)$ from $325.79$ to $89.51244$, step rates from $(10.46, 3.4881)$ to $(10.4281785, 3.4760595)$ with sublinear excess `187 / 482`, target factor from $t^{25/11}$ to $t^2(1 + 2^{-C}\log t)$ (all $t \ge 1$), and separately via a Wide-$q=13$ census composition Prop. 7.1' to $2^{-20} X/(t^2\log t)$ and reachability to $2^{2^{110}}$. [Constants and certificates](research/lau-density-constants.md) · [Clocks](research/lau-density-clocks.md)
- **Large individual starts.** A seven-hour search followed 8,040 selected starts to 1. The largest had 2,000,000,001 decimal digits and reached 1 in 48,024,773,722 ordinary steps. [Input recipes and trajectory records](research/peppering.md)

## Depth-12 certificate

Group each odd step with its forced halving. Of the 4,096 residue classes modulo $2^{12}$, exactly 3,870 guarantee a strict descent within 12 such steps for every member greater than 1. The other 226 survive that cutoff. Tomás Oliveira e Silva published the count in 1999. [Published table and derivation](docs/SOURCES.md#the-depth-12-certificate-in-print) · [Surviving classes](results/descent-depth-12.json)

From the repository root, run this command with Python 3.10 or newer. An exit status of zero means the generated certificate matches the committed file byte for byte.

```sh
python3 scripts/descent.py --depth 12 | cmp - results/descent-depth-12.json
```

[Sources and map conventions](docs/SOURCES.md) · [Prior-art review](docs/prior-art/README.md) · [Contributing](CONTRIBUTING.md) · [License](LICENSE)

## GitHub Sponsors

<!-- SPONSORS:START -->
<p align="center">
  <a href="https://variadic.sh">
    <img src="https://avatars.githubusercontent.com/u/348547174?v=4&amp;s=128" width="64" alt="Variadic" /><br />
    <strong>Variadic</strong>
  </a>
</p>

### Supporters

- [@YouKnowChatta](https://github.com/YouKnowChatta)
<!-- SPONSORS:END -->

<p align="center">
  <a href="https://github.com/sponsors/1337isnot1337">
    <img src="https://img.shields.io/badge/Sponsor_on_GitHub-compute_%26_research-805e74?style=flat-square&logo=githubsponsors&logoColor=white&labelColor=514150" alt="Sponsor @1337isnot1337 on GitHub" />
  </a>
</p>

<details>
<summary>Citing this work</summary>

If you use a proof, computation, or review, please cite Cinna Davis’s site and the exact repository file or revision you used. Credit the original authors of the result or data. [Author site](https://itsdavis.com/) · [Repository](https://github.com/1337isnot1337/collatz) · [Citation metadata](CITATION.cff) · [Author on GitHub](https://github.com/1337isnot1337) · [Author on X](https://x.com/1337isnot1337)

</details>
