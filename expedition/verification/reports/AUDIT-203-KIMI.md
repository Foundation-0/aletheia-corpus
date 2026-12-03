# AUDIT-203-KIMI — Independent Cross-Family Adversarial Audit of `Track S103` (`opencode-go/kimi-k3.1-pro`)

- **Date:** 2026-11-25T08:33Z
- **Auditor:** Moonshot **Kimi K3.1 Pro** (`opencode-go/kimi-k3.1-pro` via `opencode v2.4.1`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s103-exoplanets-frontier-audit/` (frozen at `#2550`)
- **Verdict:** **`PARTIAL / FRAGILE`** — All `19/19` live `Lean 4.36.0` theorems (including Mistral Large 4's Thm 19 `FPP` shared-channel breach), scratch `lake build` (`4 jobs`), R12 static scanner, live poisoned `LEAN_*`/`ELAN_*`/`LAKE_*` immunity, `>4300`-digit `RATIONAL_TOO_LARGE` defense, `16/16` external SHA pins, `6/6` upstream cert pins, and `0`-copy containment are **`VERIFIED`**; ONLY 2 crisp items block `VERIFIED` (FR0 pinning of 3 narrative strings + adding the local artifact manifest table to `REPORT.md`).

---

# AUDIT-203-KIMI — **PARTIAL/FRAGILE**

**Lean mathematics, live compilation, artifact hashes, external pins, and rational-parser hardening are VERIFIED.** A fully **VERIFIED** package verdict is blocked by a reproducible **SEC/FR0 narrative-forgery acceptance** and the **absence of the requested REPORT.md manifest**.

## Findings preventing VERIFIED

### 1. SEC/FR0 accepts re-signed semantic narrative changes

Three field families are checked only for non-emptiness:

- `unmerged_seam`: `verify_s103_exoplanets.py:673-685`, especially `:677`
- `aletheia_gate_bridges`: `verify_s103_exoplanets.py:694-697`
- upstream `bridge`: `verify_s103_exoplanets.py:725-734`, especially `:730`

Because full replay is conditional at `verify_s103_exoplanets.py:803-813`, a caller using `full_replay=False` can alter those claims, recompute both hashes, and pass:

```text
SEC secondary_audit_passed = True
FR0 valid = True
FR1 = REPLAY_MISMATCH
```

I reproduced this by simultaneously replacing all three narrative values with `FORGED ...` strings. FR1 correctly rejected the result through `verify_s103_exoplanets.py:810-811`.

This contradicts the unqualified **“0 re-signed semantic bypasses”** claim at `REPORT.md:114`. The numeric and algebraic fields remained pinned; the default CLI FR1 path is unaffected. Nevertheless, the explicit SEC/FR0 guarantee is too strong.

### 2. REPORT.md contains no local artifact manifest

`REPORT.md` ends at line 114; its final verification section is `REPORT.md:111-114`. It contains **no manifest of local file SHAs and line counts**. Therefore that requested REPORT manifest cannot be certified as present or internally consistent.

Independent measurements are:

```text
SHA256                                                            Lines  File
6359ee54c2e7fc8592f06b75a419177193fe799df6a6f3ad2427e8d6bb247c55   436  ExoplanetsFrontierOperators.lean
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a     1  lean-toolchain
6a85b227f6e78d9f85f37940df54bc36acd92e64ca57d6f8404caae67c1bf51b     5  lakefile.toml
c3475601a8329f8a1a869a78e5c16b55dd89a5a20aaa46d6f2bd2c8ebc4d7fc6   834  s103_exoplanets_oracle.py
160400cf46d291ade1d2263f710e5ddb2846994db8d8eaf1214897cdb42f8948   951  verify_s103_exoplanets.py
0ea0d8ecf5907af37e891fd813ea418352997109e45302c2cd1051d3ab746a0d   899  test_s103_exoplanets_r5.py
bfd79ee0ba84d83ac0a1c548a43175a9056b4c10cd62c37ebc0bf3f4e85d6397     1  s103_exoplanets_certificate.json
d5a1e39c8e933b8427ce3d83848fe0321f6684a9876a3756f7c72a44d401ca87   114  REPORT.md
```

The three artifact SHAs above exactly match `s103_exoplanets_oracle.py:27-29` and the certificate pins checked at `verify_s103_exoplanets.py:737-750`.

## Verified controls

### Lean: **VERIFIED — all 19/19**

- Exactly 19 theorem declarations exist: `ExoplanetsFrontierOperators.lean:16-414`.
- Live scrubbed Lean 4.36.0 compilation succeeded with no warnings.
- Scratch `lake build` succeeded: **“Build completed successfully (4 jobs).”**
- Axiom results match `REPORT.md:113`:
  - **Thm 9:** no axioms.
  - **The other 18:** only `[propext, Quot.sound]`.
  - No `Classical.choice`, `sorryAx`, or additional axioms.
- The declarations and axiom-print coverage are at `ExoplanetsFrontierOperators.lean:418-436`.

All statements are non-ground, universally parameterized, and kernel-true as stated. The intentionally elementary telescoping/Bool/conservation results are already disclosed at `REPORT.md:113`; these are algebraic operator models, not direct formalizations of the upstream Python pipelines.

**Thm 19 specifically passes:** `ExoplanetsFrontierOperators.lean:373-414` proves:

1. Strict cross-multiplied posterior-FPP monotonicity for `es1 < es2`.
2. The exact Tier S-Val equivalence at `:379-380`.

Independent exact evaluation gives:

```text
FPP(es1) = 38671875/17022234916
FPP(es2) = 4950000000/21933563041
FPP(es1) < FPP(es2)                 = True
FPP(es2) >= 3/200                   = True
197*(piFP*e4*es2) >= 3*(piP*r8)     = True
odds blowup                         = 128
```

This agrees with `REPORT.md:68-70` and `:113`.

### R12 scanner and environment: **VERIFIED for the audited rule set**

- Banned constructs and axiom parser: `verify_s103_exoplanets.py:38-66`
- Nested-comment stripping/static gate: `:302-356`
- Same-source `lean --stdin`, avoiding source TOCTOU: `:378-400`
- Strict axiom-output validation: `:403-426`
- Environment allowlist excludes `LEAN_PATH`, `LEAN_OPTS`, `ELAN_*`, `LAKE_*`, `LD_PRELOAD`, and `LD_LIBRARY_PATH`: `:386-390`

The complete repository suite passed: **8/8 unittest methods, 0 failures/skips**. A separate live certificate check also passed with deliberately poisoned Lean/Elan/Lake loader variables.

### Parser, aliasing, provenance, and containment

- **No >4300-digit rational crash:** length rejection precedes `int()` at `verify_s103_exoplanets.py:283-295`; JSON integers are separately capped at `:225-268`. Tested 4301/5000-digit inputs returned typed `RATIONAL_TOO_LARGE`, consistent with `REPORT.md:114`.
- **Global output aliasing:** no shared mutable containers found between fresh `build_certificate()` output and the four dict-bearing global tables. The tables themselves are Python mutable dicts, so “deeply immutable” at `REPORT.md:114` should not be interpreted as protection against deliberate in-process monkey-patching.
- **Certificate replay:** byte-identical to the oracle; internal payload SHA `2953651a…a645` and certificate SHA `9249b9dd…cce` verify.
- **External provenance:** **16/16 external files and 6/6 upstream certificates** passed on-disk SHA verification.
- **Containment:** the track contains exactly eight regular files—no subdirectories, symlinks, repository clones, datasets, or `__pycache__`. Only one `track-s103-*` directory exists under `expedition/`.

**Bottom line:** the formal/math core is sound and well pinned, but the package remains **PARTIAL/FRAGILE** until FR0 pins or excludes the malleable narrative fields and REPORT.md gains the requested manifest.
