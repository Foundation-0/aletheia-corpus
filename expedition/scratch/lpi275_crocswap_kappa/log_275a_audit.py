from pathlib import Path

audit = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md")
entry = """
### 2026-12-21T22:43:30Z - LPI-275A `CrocSwap/integer-mult-bounds#8141` Optimal Joint Linear Covers Independent Replay (`N2` finite model / `N0` kappa)
- **Artifacts:** `scratch/lpi275_crocswap_kappa/strike_a/{Joint.lean,Residual.lean,verify.py,obstruction.py,dual.py,PROOF.md,replay.sh,SHA256SUMS,transitions.bin}`
- **Author model:** `codex/gpt-6.3-astra` (`task-76156`, elapsed `814.1s`).
- **Independent Replay (`task-76266`, `rc=0`, `62s`):**
  - `sha256sum -c SHA256SUMS`: `11/11 OK`.
  - 3-mode R4 Python (`-I -B`, `-I -O -B`, `-I -B -W error`): PASS, byte-identical, upstream `#8141` cuts & owner checks PASS.
  - Exact verified gains over `#8141` (`t=4`, Walsh `L=4, q=16`): `p=3` linear tests **`23 -> 19` optimal** (`-17.39%`, saving `4/23` triple incidences/label/side), `p=2` tests **`10 -> 8` optimal**, oriented groups **`184 -> 152`**, Walsh incidences **`108 -> 92`**, free groups **`142,848 -> 140,800`**, `13,824,000` ordered pairs, `65,536` Walsh difference classes (`11,900` broken without triple ownership), all `19` deletions + duplicate + hit-flip + late-owner mutations rejected.
  - Optimality (`>= 19`): 2 independent exact exhaustive programs (`obstruction.py` `3,850,560` trials / `0` completions; `dual.py` `1,792` extension trials + `4/8` positive controls) + `PROOF.md`.
  - Lean 4.34.1 `-DwarningAsError=true`: `Joint.size_and_legal` `[]`; `Joint.{covers,separates,ordered_pairs,walsh}` & `Residual.{puncture,tight,noHigh}` `[propext, Quot.sound]`; `Residual.multiplicity` `[propext, Classical.choice, Quot.sound]`.
- **Gate (`SOP-23`):** Blinded cross-family audit (`qwen/qwen4-max`, read-only snapshot) dispatched before requesting PI sign-off for any 3rd-party `CrocSwap/integer-mult-bounds` PR/comment.
"""
with audit.open("a", encoding="utf-8") as f:
    f.write(entry)

upq = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md")
upq_entry = """
### UPQ-275A | `CrocSwap/integer-mult-bounds` (3rd-Party Public, builds on PR `#8141`)
- **Status:** `INDEPENDENTLY_VERIFIED_PENDING_BLINDED_AUDIT_AND_PI_SIGNOFF` (`SOP-23`)
- **Finding (`N2` finite linear-cover model / `N0` asymptotic kappa):** Optimal joint linear covers for `t=4` (`p=3`: `23 -> 19` proven optimal `-17.39%`; `p=2`: `10 -> 8` proven optimal; Walsh incidences `108 -> 92`; oriented triple groups `184 -> 152`), Lean 4.34.1 kernel-checked (`Joint.lean`, `Residual.lean`) + 2 independent exhaustive optimality checkers (`obstruction.py`, `dual.py`) + `PROOF.md`, passing upstream `#8141` cuts and owner checkers.
- **License / Target check:** `CrocSwap/integer-mult-bounds` is public MIT/Apache (verify exact LICENSE before PR), `ahrazzle` has 5 prior merged PRs (`#5349,#5350,#5385,#7540,#7543`).
- **Artifacts:** `scratch/lpi275_crocswap_kappa/strike_a/` (`SHA256SUMS` 11/11 OK, `task-76266` replay PASS).
"""
with upq.open("a", encoding="utf-8") as f:
    f.write(upq_entry)
print("LOGGED_LPI275A_AUDIT_AND_UPQ")
