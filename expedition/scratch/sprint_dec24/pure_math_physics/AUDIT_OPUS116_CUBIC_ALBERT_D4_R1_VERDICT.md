VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 2 | P2: 10

**How this was checked.** This session had only file-reading tools, so I ran nothing. The audit is a full read of all 9 files plus hand recomputation. I did not recompute:
- the SHA-256 digests
- the large rank eliminations
- the 51,840-element closure
- the live mutation counts

I also did not look up the citations online.

## Mathematical verdict

The mathematics is sound, and I found no error in any stated theorem, count or certificate.

**Confirmed by hand**
- **Lines and roots:** the 27 classes, the 10/16 degrees (135 and 216 edges), the 30+15 tritangents, the 30+40+2 roots, and the $E_6$ diagram.
- **Cubic norm:** the Zorn composition identity, the quaternion-doubling frame orientation, and the Newton-trace derivation of the norm.
- **Bijection:** I mapped all 45 tritangents through the slot dictionary. They hit each of the 45 monomials exactly once.
- **$D_4$ certificate:** I expanded all 16 rows.
  - Every variable occurs an even number of times: 23 twice, 3 four times, 1 six times.
  - The only odd right-hand side is $P(5,1\,6\,12)$, so the sum is $0=1$.
- **Even-subgroup certificate:** I expanded all 21 rows.
  - The occurrence counts are 22 twice, 3 four times and 2 six times.
  - Five right-hand sides are odd, so the sum is again $0=1$.
- **Complex torus argument (§6):** correct. It properly uses $t_i^2\in T_i$, divisibility of $T_i$, joint surjectivity, and conjugation by $q^{-1}$.

**Checked for consistency only**
- **Lie dimensions:** 78/52/61/52 match the orbit dimensions 26, 17 and 26. Vector and covector equations are set up correctly in both engines.
- **$\mathbb F_2$ ranks:** 156/157, 102/103 and 129/130 are correctly encoded. The stored subset table has exactly four inconsistent subsets, all containing `(1,2,3,5)`. Every subset of size at most 3 is consistent.

## P0

None.

## P1

**P1-1. The README's lead claim is false as written.** (`README.md:3`)
- It says the simple reflections "cannot act together by signed permutations". The unsigned permutation matrices already give such an action.
- The obstruction exists only for lifts that preserve the cubic norm, as `MANUSCRIPT.md:96-100` correctly states.
- **Fix:** write "cannot act together by signed permutations preserving the norm". Add the same qualifier at `README.md:17`.

**P1-2. The AST exactness guard can be bypassed.** (`verify_bundle.py:165-176`, whitelist at `:93`)
- **Class patterns:** `ast.MatchClass.kwd_attrs` is never inspected, so attribute access through a pattern avoids the dunder and `st_*` checks. By my reading, this source is accepted and produces the float 0.5:
  ```python
  match 1:
      case object(__truediv__=d):
          x = d(2)
  ```
  `case object(st_mtime=t)` works the same way.
- **Literal parsing:** `ast.parse("0.5").body[0].value.value` also yields a float through whitelisted names.
- **Impact:** none of the four shipped scripts uses either route, so current results are unaffected. The guard still does not enforce what it is meant to.
- **Fix:** reject `ast.MatchClass`, or all `match` statements. Restrict `ast.parse` to its one call site. Add both snippets to `parser_controls` (`:217-248`).

## P2

**P2-1. "Reconstructs the full certificate" is overstated.** (`MANUSCRIPT.md:5`, `README.md:31`)
- The oracle embeds the slot dictionary and both XOR witnesses (`independent_oracle.py:272-288`) and emits them at `:415-417`.
- It does verify them directly and finds the rank gaps independently, so nothing is circular. The primary also embeds `SLOTS` and `D4_PROOF` (`verify_cubic_albert_d4.py:232-241`), but re-derives the latter at `:365-368`.
- **Fix:** say "reconstructs or directly verifies".

**P2-2. `crash_as_kill` cannot be nonzero.** (`mutate_cubic_albert_d4.py:197-199`)
- Line 197 requires exit code 1, then line 199 tests for exit code 10 or 11. The self-check (`:195-196`, `:267-270`) uses a different scoring branch, so it tests only the final comparison.
- The real protection is sound: `rejection` requires the exact code, tag and empty stderr.
- **Fix:** score each crash with `rejection` before authenticating it. The seven classes at `:21` also omit `AssertionError`, `AttributeError`, `ZeroDivisionError` and `RecursionError`.

**P2-3. Some malformed certificates crash instead of returning `CERT-REJECT`.** (`verify_cubic_albert_d4.py:57-61`, `independent_oracle.py:59-64`)
- Integers over Python's default digit limit raise plain `ValueError`, and deep nesting raises `RecursionError`. An unreadable file raises `OSError`.
- All three exit with status 1. That fails closed, but it falls outside the statuses listed at `README.md:29`.

**P2-4. Several mutations are killed by constant or count guards, not by the mathematics.**
- The diagonal sign is set and then immediately asserted (`verify_cubic_albert_d4.py:180,191`; `independent_oracle.py:213,227`).
- Dropped rows are caught by the 837 and 630 totals (`verify_cubic_albert_d4.py:304,372`; `independent_oracle.py:375,412`).
- Some pairs alter the checker's expectation, not a mathematical datum (`mutate_cubic_albert_d4.py:50-52,58-62,79-81`), despite the comment at `:23`.

**P2-5. The explicit `-O` parity comparison is redundant.** (`verify_bundle.py:399-403`)
- Each result has already been required to equal `PASS\n`. Real parity comes from the byte-exact certificate check run in each mode, so the property itself holds.

**P2-6. The engines share duplicated scaffolding.**
- The filename loop and command-line flow are near-identical (`verify_cubic_albert_d4.py:415-447`; `independent_oracle.py:466-500`).
- The rational eliminators are the same algorithm with opposite pivot order (`:195-212`; `:231-249`).
- There are no cross-imports, and the geometry, octonion and $\mathbb F_2$ constructions are genuinely different.

**P2-7. A standalone mutation run can linger after a timeout.** (`mutate_cubic_albert_d4.py:235-262`)
- Returning 13 inside the executor block still waits for queued jobs. Use `cancel_futures=True`. The bundle verifier's 600-second deadline covers the normal path.

**P2-8. Attribution and scope could be more complete.** (`MANUSCRIPT.md:165-175`)
- Adams–He is credited without overclaiming. Earlier work on normalizer splitting should also be cited: Tits (1966) and Curtis–Wiederhold–Williams (1974).
- State that the norm group is the simply connected form over $\mathbb C$. The adjoint case follows because the centre has odd order 3.

**P2-9. The projective-stabilizer remark is imprecise.** (`MANUSCRIPT.md:90`)
- Infinitesimal scaling is impossible for the identity, because its norm is nonzero.
- Projective stabilizer dimensions are 52 for the identity, 62 for $D_1$ and 53 for $D_1+D_2$. Listing them would settle the distinction.

**P2-10. Two wording points could mislead readers.**
- `MANUSCRIPT.md:9` uses $K$ for the anticanonical class, which is normally $-K$. It is declared, but a different symbol would be safer.
- `MANUSCRIPT.md:126` proves the 16 rows are minimal under deletion. Add that 16 is not claimed to be the smallest possible certificate size.

## Axis summary

| Axis | Result |
|---|---|
| Mathematics and scope | Sound; README qualifier needed (P1-1) |
| Engine independence | No shared imports, distinct core constructions; wording and scaffolding notes (P2-1, P2-6) |
| Exact arithmetic | Shipped code uses only `int` and `Fraction`, and every `json.loads` rejects floats; the guard has gaps (P1-2) |
| Path, temp, timeout and manifest controls | Path checks present in all four entry points; temp, timeout and manifest logic sound on reading; minor notes (P2-3, P2-7) |
| Mutation and crash controls | Receipt counts match the source: 17 pairs, 22 certificate cases, 28 crashes, 76 AST and 12 path rejections; quality notes (P2-2, P2-4, P2-5) |
| Prose and hygiene | No host paths, private lists or internal jargon found; attribution additions suggested (P2-8) |

Before publication, fix both P1 items and reseal. Then run the three replay commands at `README.md:24-26`, since this audit did not execute them.
