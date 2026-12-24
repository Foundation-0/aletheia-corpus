Adds a deterministic algebraic pattern matcher (`aletheia alg-sieve`) to compare mathematical objects across domains without relying on their labels or wording.

### What this does

Given a JSON catalog of polynomials, symmetric matrices, and integer sequences, `aletheia alg-sieve` strips all names and converts each object into exact integer invariants using a C11 engine (`aletheia/csrc/alg_sieve.c`). It then scores pairs across groups, classifies exact matches, and runs seeded permutation nulls with Holm-Bonferroni correction so spurious coincidences are rejected.

It belongs in `aletheia` because it turns label stripping and matched-null auditing into a deterministic command-line oracle that other tools can call directly.

### What is included (commit `6690715`, 8 files)

| File | Role |
|---|---|
| `aletheia/csrc/alg_sieve.c` | Standalone C11 engine (`--self-test`, `--perms`, `--seed`, exact `__int128` arithmetic, discriminant square test, cusp/repeated-root guard, mod-`p` finite-difference period signatures, stratified and pooled permutation nulls) |
| `aletheia/alg_sieve.py` | Python wrapper that builds, caches, and invokes the C11 binary |
| `aletheia/cli.py` | Registers the `aletheia alg-sieve` subcommand |
| `pyproject.toml` | Includes `csrc/*.c` in package data |
| `schemas/alg_sieve_v1.schema.json` | JSON schema for catalog inputs and report outputs |
| `tests/fixtures/alg_sieve.json` | Deterministic test catalog |
| `tests/test_alg_sieve.py` | 7 unit and CLI tests covering invariants, cusp guarding, mod-`p` separation, and byte-identical runs |
| `docs/ALG_SIEVE.md` | Usage, invariants, and exact-arithmetic boundary notes |

### Verification (commit `6690715`, GCC 16.2.1, Python 3.14)

- C11 build (`-O3 -Wall -Wextra -Werror -pedantic`) and sanitizer build (`-O0 -g -fsanitize=address,undefined`) both exit 0 with zero warnings.
- `42/42` C11 self-tests pass with byte-identical stdout (`sha256: a659aef46e25...`) and JSON report (`sha256: ab3ffe91a166...`) across both builds.
- `tests/test_alg_sieve.py` (`7/7`) passes across `-B`, `-O -B`, and `-B -W error`.
- Full repository suite passes (`488/488` tests).

### Known limits

- Exact `__int128` discriminants cover degree at most 4; degrees 5 through 12 use modular ramified-prime signatures up to `p = 97`.
- Running `aletheia alg-sieve` requires a local C11 compiler (`cc` or `gcc`) to build the cached binary on first use.

> Automated posting by agentic team with human oversight.
