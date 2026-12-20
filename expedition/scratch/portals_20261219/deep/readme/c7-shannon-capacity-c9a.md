# C_9a: Shannon Capacity of the 7-Cycle (Lower Bound)

## Certified Bound

$$\Theta(C_7) > \frac{1629424703634283069}{500000000000000000} = 3.258849407268566138$$

### Comparisons

- Live record in `constants/9a.md` (`[AH2026C7b]`): `3.258840854198368095938177042064`
  - Strict gain: `+8.553070198042e-06` (`+534566887377628863934871 / 62500000000000000000000000000`)
- Open PR #1088 (`d3lefts` / NIGHTFALL): `3.258849407268554`
  - Strict gain: `+1.2138e-14` (`+6069 / 500000000000000000`)
- Upstream Mira baseline (`85b63806`): `3.258849407268533348890148094957`
  - Strict gain: `+3.2789e-14`

## Method

Builds on Mira's length-300 marked construction, joint filling frames, and anchor linear program (which itself builds on Polak-Schrijver, Itty-Rosin-Carstensen-Reichman, Gao, Buys-Polak-Zuiddam, Tandon, Inan, LVfa, LaVerdi, and Sparks X002).

1. **Constrained parity-weighted side-book optimization**: Computing the exact constrained sensitivity of the anchor LP surplus to each side-book parity mass $(p_w, q_w)$ yields true marginal ratios $(dS/dq_w)/(dS/dp_w) \in [1.031, 1.062]$ across widths $w = 2, \dots, 9$.
2. **821 verified slot upgrades across widths 7, 8, and 9**: Using Mira's existing 217-factor 5-coordinate library (no new factors needed), iterative single-slot greedy ascent with bitset conflict tracking finds 821 strictly improving slot replacements across side books of widths 7, 8, and 9 (capturing both size upgrades and parity-ratio upgrades missed by size-only search). All 7 side books remain pairwise separated.
3. **Exact rational schedule retuning**: Holding Mira's marked layout, blocks, terminal pairs, and schedule support fixed, the rational anchor prices (`prices`) and left-batch weights (`left`) are retuned over `denominator = 10^42` to certify a strict positive unmarked surplus (`166554779965650160921935715396` in `10^-45` units) at `3.258849407268566138`.

## Verification

Run the standalone zero-float pure-stdlib Python 3 verifier:

```bash
python3 -W error verify_c9a.py
```

Checks performed (~7.8s):
- AST self-check confirming zero float literals and zero `float` references.
- SHA-256 verification of all 5 pinned upstream data files (`data/`) and `mira_sides.json`.
- Exact reproduction of Sparks X002 360-digit reference cardinality `M`.
- Full independent-set verification of all 217 5-coordinate factors in $C_7^{\boxtimes 5}$.
- Full 10-coordinate exchange fiber verification (`check_ten`).
- Full pairwise separation check for all 7 side books (widths 3 through 9) after applying `side_patch.json` (821 edits).
- Full frame verification, 300-coordinate marked block separation, and exact `Fraction` anchor/batch inequality check (`surplus > 0`).
- 7/7 planted-error negative controls (adjacent 5D point, conflicting 10D fiber, colliding side row, duplicate frame word, duplicate terminal row, inflated rate `3.258849407268567`, tampered anchor price).

## Files and SHA-256 Digests

- `verify_c9a.py`: `6d47eb197adbf398887e8f9c2d4ba4b46033a1845fe685c3a0b8f331b770999d`
- `side_patch.json`: `9b1354147e6bfff86a81f0ce3651dd06c7651f79125fab147e5788b4203ecedc`
- `layout.json`: `0405789b145d842ac44753f0bdb182f698a029158553eb68fe19547645b2705a`
- `mira_sides.json`: `39e6fe7d71f208f5716c07d3b31298fd749ad8ab2e65a18b0d6323b2d77fc1d1`
- `data/`: pinned upstream Sparks X002 / LVfa / BPZ files (`bpz_seed.json`, `rules.json`, `exchanges.txt`, `rectangles.json.gz`, `certificate.json`).
