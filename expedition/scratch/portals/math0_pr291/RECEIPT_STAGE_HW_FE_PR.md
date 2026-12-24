# Hasse–Weil and modularity staging receipt
Commit `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57` · Base `cd2afeb94a6dcb611016da22cff71effddb48080` · Branch `feat/hasse-weil-fe-and-modularity-refutation`

- `.github/workflows/bsd-further-transfers-ci.yml`
- `studies/bsd-further-transfers/README.md`
- `studies/bsd-further-transfers/hasse-weil/CheckFE.lean`
- `studies/bsd-further-transfers/hasse-weil/HasseWeilFE.lean`
- `studies/bsd-further-transfers/hasse-weil/HasseWeilParity.lean`
- `studies/bsd-further-transfers/hasse-weil/ModularityObstruction.lean`
- `studies/bsd-further-transfers/hasse-weil/ModularityRat.lean`
- `studies/bsd-further-transfers/hasse-weil/lakefile.toml`

- `lake build HasseWeilFE ModularityObstruction HasseWeilParity ModularityRat CheckFE` exited 0 (10,312 jobs, 0 warnings).
- `lake env leanchecker -v` exited 0 for HasseWeilFE, ModularityObstruction, HasseWeilParity and ModularityRat (4/4).
- `RG_EXIT=1`; `.lake/` ignored and untracked; `git diff --cached --check` exited 0; `git status -sb` clean.
- `lake env lean CheckFE.lean` exited 0; 26 exact axiom-set checks passed, zero `sorry`, zero custom axioms. Exact headline output follows.
```text
'Math0.HasseWeilFE.functionalEquation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilFE.certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilParity.analyticParity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.HasseWeilParity.rootNumber_neg_one_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Math0.ModularityRat.modularity_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeierstrassCurve.eulerAp_of_goodReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ModularityConjecture.refute' depends on axioms: [propext, Classical.choice, Quot.sound]
```
