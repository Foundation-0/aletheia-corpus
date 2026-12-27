# Link DAG — `openai/math` Family 387 (December 25, 2026)

Depth-0 -> Depth-1 -> Depth-2 cycle-safe public link map (zero CAPTCHA bypass).

## Depth 0 (Seed)
- `https://github.com/openai/math/blob/main/history.md#december-25-2026` -> `raw_history.md`
  - Repo state (SOP-9): `default_branch=main`, `branches=[main]`, `tags=[]`, `open_prs=[]`, `closed_prs=11` (all merged; PR #11 `codex/update-12-25 -> main` @ `0364b3e06d`, commit `5fb5af031f`, `20,964` files, `+4,280,748/-130`), issues disabled, `pushed_at=2026-12-27T07:10:02Z`, `size_kb=1228557`.

## Depth 1 (Family 387 Releases & Edits)
- `CONTENTS.md#family-387` -> `raw_t0/CONTENTS.md`
- `lean/docs/387.md` -> `raw_t0/lean_doc_387.md` (and `lean/docs/386.md`)
- Paper I: `preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper II (SAC I): `preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper III (SAC II): `preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper IV (SAC III): `preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper V: `preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper VI (SAC IV): `preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper VII: `preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Paper VIII: `preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/{README.md,build/main.tex,paper.pdf}`
- Dec 19 Fix: `preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/README.md#correction-december-25-2026` (Prop. 18.3, p. 479: generator count bounded separately from station list; `log(#gen)=O((log d)^18)`)

## Depth 2 (Lean Comparator Statements, Proofs & Key Upstream Refs)
- Lean 4 Comparator Challenges (11/11 fetched in `raw_t0/lean_387/`, `sorry=1` challenge stubs; proofs live in `lean/OAI/...`):
  - `NumberFieldBSD.lean` <-> `OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean` (`sorry=0`)
  - `AbelianVarietyLFunctionNonvanishing.lean`
  - `StrongBSD.lean` <-> `OAI/NumberTheory/EllipticCurve/BSD/MinimalEquation.lean` (`sorry=0`)
  - `FCStrongBSD.lean`
  - `EllipticCurveRiemannHypothesis.lean`
  - `ConjugateEigenformRanks.lean`
  - `EquivariantBSDRank.lean` (rank only, NOT twisted leading coeff)
  - `SatoTate.lean`
  - `MonodromyIndependence.lean`
  - `PrescribedSha.lean`
  - `KatoMainConjecture.lean` (period-characterized zeta classes, height-1 primes not containing 2; ID w/ Kato's original classes outside Lean)
- Prior OpenAI / External Links Cited Inside Papers I–VIII (not re-downloaded; T1 cite-only):
  - Prior OpenAI families: `386` (Dec 19: `RankBSD`, `FullSha`, `SymPowerRH`, `PosCharTate`), `384` (Dec 11: `ERH`), `383` (`PeriodOrbit`, `OddZetaPeriods`, `PublicMT`), `385` (Dec 14: `Tensor`/Beal/EMW), Oct 6–7 (`TwoPrimary`, `PublicCM`, `PublicMilne`, low-Selmer-corank BSD)
  - External 2026 preprints/prior art: `https://x.com/__alpoge__/status/2130080183470411888`, `https://github.com/AndrewVSutherland/alpoge-anon-claude` (Project 14, Artin holomorphy + ERH), `https://alpo.ge/statements_only.tar.gz`, `https://arxiv.org/abs/2612.28560v1`, `https://arxiv.org/abs/2612.34058v1`, `https://arxiv.org/abs/2611.26750v1`, `https://arxiv.org/abs/2610.18914v1`, `https://hexagonmath.org/pdf/2612.03294v1`, `https://ultronozm.github.io/grh-workbook/artin-original-route/index.html`, `https://arxiv.org/abs/2606.23863v1` (KRS Goncharov Lie coalgebra)
