# Binary matroid circuit-splitting bundle receipt

- The all-rank proof splits every circuit of size at least $s+3$ and gives $b_k=r$ for $k\ge s+1$.
- For every point count, $\Phi=\Phi_{2r}\ge r(r-1-s)$ and $\Phi_t\ge (r-1-s)_+(t-r)_+$.
- Both engines covered 4, 92 and 31,232 spanning subsets in ranks 2, 3 and 4, with 2, 6 and 36 coordinate orbits.

- Both checked all 455 balanced rank-four subsets directly, with 20,160 long circuits and 201,600 two-deletion checks per engine.
- Named witnesses by rank 0, 1, 3, 4, 5 and 6 numbered 1, 1, 1, 10, 9 and 9. Fifteen rank-four through rank-six witnesses had at least $3r$ points.
- Both engines checked 1,891 prescribed chord patterns and the $\mathbb F_3$ and $\mathbb F_7$ examples.

- Live mathematical checks killed all 48 semantic mutants in 24 pairs. Zero survived or crashed.
- Both engines refused all 17 altered certificates, with 34 refusals and four clean acceptances.
- All 12 math crash controls, two certificate crash controls and two certificate-stage bypass checks passed. `crash_as_kill=0`.

- Guards passed for 36 path cases, nine manifest cases, 73 negative AST cases and one positive AST case.
- Isolated, optimized and warnings-as-errors checks exited `0` with empty stderr and byte-identical stdout.
- Shared stdout SHA-256 `4ea6873671f98c9b2a35861ba7b859ed24cd89cdaebd00c89f073513a9714a04`.

- Manifest verification passed `8/8`. The read-only copy passed with identical stdout and empty stderr.
- The four check runs took 10,773, 10,672, 10,559 and 13,397 milliseconds.
- APROS passed with `0` failures and `0` warnings. The bundle contains exactly nine files. `PYCACHE=0`.
