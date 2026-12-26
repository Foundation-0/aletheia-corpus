# Distinct multiples in every interval

**Partial result.** A length bound of $`n^{1+o(1)}`$ for the primes up to $`n`$ would give the same bound for the first $`n`$ integers and a subpower multiplier even for $`n`$ arbitrarily large moduli. The three subpower assertions are equivalent. None is proved unconditionally here.

[Proof of the quantitative comparison](transfer.md) · [Sources and scope](PRIOR.md) · [Proof audit](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1367)

The prime case allows arbitrary first residues by the Chinese remainder theorem. For bounded moduli one common translation gives enough prime steps. For unrestricted steps, a fractional rotation separates many of them, and a common change of scale sends a logarithmic fraction to primes of controlled size. An original point belonging to many progressions can then split into only a bounded number of new points in terms of the length of a progression.

## Checks

The written proof has an author-side check and has not had an independent review. It is not formalized in Lean. [The exact arithmetic script](check_transfer.py) checks the two changes of step, rounding and CRT endpoints on small examples. It includes repeated incidences, rational scales, exact separation at the cutoff and large common factors. Run `python3 -I -B check_transfer.py` from this directory. The run gave 288 rotation trials and 308 prime rows, along with the translation checks. These checks do not establish the asymptotic assertions.

The remaining task in [Erdős #711(i)](https://www.erdosproblems.com/711) is to control all simultaneous choices of prime residues. [Erdős #709](https://www.erdosproblems.com/709) also asks about the sharp order of its multiplier.
