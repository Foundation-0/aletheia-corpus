# Ship receipt: half-filled 2D Hubbard (U = 8, n = 1) exact SOS bounds to Foundation-0/physics0

- Live PR: https://github.com/Foundation-0/physics0/pull/38 (OPEN, base main); branch feat/hubbard-2d-halffilled-u8-exact-bounds,
  commit 06b1abdbcadcf59d03f84b4d4f8f3712732427d8; study folder studies/hubbard-2d-halffilled-u8-exact-bounds/ (114 files).
- Lean 4.37.1 kernel (flock lean.lock, prebuilt .lake kept): `lake env leanchecker --fresh HalfFilledHubbardU8` rc=0
  (2026-12-30 07:44:08Z-07:48:30Z); Controls.lean compiled to .lake/build/lib/lean/Controls.olean (rc=0; `lake build Controls`
  is "unknown target" at package root) then `lake env leanchecker --fresh Controls` rc=0, all 8 negative controls proved false
  in the kernel. Axioms of energy_std, energy_ph, energy_std_decimal, energy_std_rounded, energy_beats_565: exactly
  [propext, Classical.choice, Quot.sound]; zero sorry/native_decide/axiom in sources. Receipt: lean_receipt.txt.
- Witness A (cert_halffilled_u8.json.gz, 130+37 orbits, sha256 c5bc475b...93f02af): e_std >=
  -41933872420224234341557/75557863725914323419136 = -0.554990180404505525...; e_PH >=
  -193049599872052881179829/75557863725914323419136 = -2.554990180404505525...
- Witness B (cert_fF150.json.gz, 150+39 orbits, sha256 67dead30...730a4a): e_std >=
  -669497305724815777794505/1208925819614629174706176 = -0.553795191452054757...; e_PH >=
  -3087348944954074127206857/1208925819614629174706176 = -2.553795191452054757...
- Primary verifier on cert_fF150 rejects against its hardcoded module-level CLAIM constant (witness A target, not a JSON
  field): "above the claim by 0.001194988952450"; the reconstruction itself is correct. Confirmed.
- 3x R4 (-I -B / -I -O -B / -I -B -W error, byte-identical stdout): primary verifier (A) rc=0 x3, sha256
  be6f8bc6bf1da879328bb3db6999e69578a9a8305a1a25abdcf20a81aa2e0881, 80/80 mutations rejected; independent run_r4.py
  (fresh clone, outer 3x) rc=0 x3, sha256 4ab194f8a1686e95c5f88a1681421e22634e6283dc688e8dd443b7987bd1d1ab, inner
  programs byte-identical (verifier 7cba063e..., ED daff7fd3..., static 07755034..., mutations fc8bc049...; full values
  in ship_step2_verify.log). Mutation kills: primary 80/80; independent 51/51 per cert, 102/102 total, 0 survived.
- Fresh clone: SHA256SUMS 112 OK / 0 FAILED; 0 /home/ leaks, 0 forbidden IDs in studies/; both bounds and the static
  Lean replay reproduced.
- Prose gates (verify_apros_gate.py --dupes --strict): README.md 0/0; b3_cascade/ 4 files (local only) each 0/0;
  PR body staged 0/0; live body re-fetched via gh pr view: 0 failure(s), 0 warning(s).
- Cleanup: stage dir ~/.cache/pr_stage/hubbard_halffilled_u8_ship/ deleted; evidence logs kept locally
  (ship_step2_verify.log, ship_step4_fresh_replay.log, ship_pr_body.md, ship_live_pr_body.md).
