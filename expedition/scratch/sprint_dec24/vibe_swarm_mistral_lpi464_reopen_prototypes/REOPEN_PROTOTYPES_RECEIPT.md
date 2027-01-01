# REOPEN PROTOTYPES — INDEPENDENT ADVERSARIAL RECEIPT
- Auditor: independent exact oracle / falsifier / final sealer (third slot).
- Attacked: `reopen_feedback_and_bandpass_proto.py` (2957 checks, 38 nulls) + design doc;
  `reopen_passive_dtn_and_gates_proto.py` (869 checks) + design doc.
- Oracle `verify_reopen_prototypes_independent.py`: zero shared code, pure stdlib
  int/Fraction, 0 float literals (tokenized scan), 0 bare asserts,
  **16,355 exact checks, 0 failures -> PASS**.
- Kill gates enforced: KG-1 column-vs-operator norm (41/16 column; operator
  norm^2 certified in (45/16, 23/8)); KG-2 waterbed honesty (656/585 > 16/17;
  floor 45/41 > 1 for all c); KG-3 zero blowup (tail 18*(9/16)^k sharp k0=6);
  KG-4 boundary budget (Tellegen P=540 two exact ways; invF^2 160 -> 12318208/5329);
  KG-5 nonlinear-mixing accounting (Delta=-2 only via quadratic beat; nulls Delta=0);
  KG-6 no learned-weight attribution + NO_FORCED_LINK register present.
- Headline claims independently re-derived, CONFIRMED: guard counts 496/80/248/456;
  dwell unsafe [4..17] (full-matrix Sylvester k=1..30); bandpass unsafe [1..4];
  waterbed means 2651/795, 376/159 (Laurent tail < 1e-8); DtN det t(62-29t)/1584;
  kappa_2(T)=3 < 10^2; B-1 FSM 12/2/14; B-3 witness (0,0,1,0)->(0,0,1,1).
- Class C still dead: C-1 83646064/390625, C-3 32/25, C-4, C-5 1232>1024, C-6 -1.
- Findings: F-1 note (feedback script lacks in-stdout NO_FORCED_LINK print; doc
  carries it); F-2 wording nit; F-3 scope (stage-1 empirical gates OPEN, unclaimed).
  **ZERO KILLS.**
- 3-mode parity (`-I -B`/`-I -O -B`/`-I -B -W error`, PYCACHE=0): all THREE scripts
  byte-identical stdout, 0 B stderr, exit 0, no __pycache__. stdout SHA-256:
  feedback 0c51f71a...32177e, dtn 85acb56d...738ff782, oracle 2594fdff...6f671051.
- `sha256sum -c SHA256SUMS.txt`: PASS. Verdict: **SEAL GRANTED** (PR-ready in scope).
