# Definition PR 22: audit findings and fix

Commit `62d11aedac4d843081fffe571d07d687f9dc88ab` (was `b5936ad9`), reply comment `8105607484`, PR description updated.

| Audit finding (comment `8105254902`) | Verdict | Exact result |
|---|---|---|
| `112.13x` comes from `q = 113` | Confirmed | `2.70x` (`Q<=6`), `6.16x` (`Q=7..112`), `112.13x` (`Q=113`); `pi` floor drops `18.19x` at `355/113` |
| `sqrt(2)` reaches `100.7x`; median about `5x` | Confirmed | `100.74x`; `phi/sqrt(2) = 1.11x`; exact median `phi/median = 5.0x` |
| Matched uniform grid ties or beats `phi` | Confirmed | ties at `N=34, 89`; uniform wins at `N=21, 55, 113`; `pi` beats `phi` at `N=113` |
| "Hurwitz floor" label | Confirmed | `1/phi^2 = 0.381966` (value at `q=1`) vs `1/sqrt(5) = 0.447214` (limit inferior) |
| `4/12` mutation kills | Same count, different set | the audit did not list its mutations; my 12 also score `4/12` on `b5936ad9`, now `12/12`, plus `12/12` on new controls |

**Proved or computed exactly:** both floors in `Q(sqrt 5)` and `Q(sqrt 2)`, the Fibonacci identity for `n=2..11`, the `1/N` lower bound for point sets containing `0`, and the median bracket.
**Cited, not proved:** Hurwitz optimality of `phi`. **Withdrawn:** "phi strictly wins" and `112.13x` as a merit of `phi`.

**Checks:** three modes byte-identical; `0` assert statements and `0` float literals (syntax tree scan); two tamper probes fail closed.
**Known limit:** a blind sweep of constants and operators still leaves survivors, mostly sample sizes and print lines. `check.sh` catches changed output only through the README hash.
**Hashes:** payload `636fa6f89b4e...`, verifier output `6ab0eebf3390...`, mutation output `28eaa1a5eed2...`.
