from pathlib import Path
import re,subprocess
v=Path('../.emad_verify')
files=['Derivations/ClockProjection','Limits','Derivations/Alike','Physics/Cascade/EightCurrent']
tests=['ClockExact','LimitTest','MirrorTest','KernelExact']
r="""# Signed clocks, spherical horizons, metric mirrors and hidden currents

**Initial status — isolated checks passed. Full verification is pending.** See the final section for any subsequent build and replay results.

Base `b073039c750e2f1dab7c817eacd229f091495a7a` on `proofs/signed-clock-horizons-mirror-kernel`. All four files below are modified. No new files in Git. The unstaged diff has 380 insertions and 32 deletions. Both `git diff --check` and `git apply --cached --check ../EMAD_PR_PATCH.diff` exited 0. No commit, push or PR.

## Peer PR outline

1. Classify moving affine clock readings for either cubic sign. Retain the positive-sign classification as a corollary.
2. Normalize the horizon equation and prove the two-root, double-root and no-root cases for positive scaled mass.
3. Characterize equality with the original mirror by the constant row sum condition. Include a diagonal counterexample and a five-cycle example.
4. Factor the ambient compression. Split complex hidden coefficients into scalar, skew and symmetric traceless coordinates using transpose. Prove the five-dimensional ambient kernel and rank 59 given EightCurrent.Facts. The unit history has rank 55.

Review the sine sign, strict inequalities at the critical mass, and transpose convention. Keep the optional Witt result separate. Require successful module builds, Checks and full replay before merging.

## Verification

Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Commands used `lean -j1 -M4096 -DwarningAsError=true` with the local dependency cache. The module builder also disables Elab.async. The patch adds zero occurrences of sorry, admit, native_decide or axiom. The initial cache contained 66 compiled modules. The first consumer attempts both stopped at missing Limits.olean before verification.

| Initial run | Exit | Seconds |
|---|---:|---:|
| ClockExact | 0 | 8.482 |
| LimitTest | 0 | 4.495 |
| MirrorTest | 0 | 4.995 |
| KernelExact | 0 | 38.296 |
| Checks.lean | 1 | 0.252 |
| --run Replay.lean | 1 | 3.155 |

These receipts come from isolated proof extracts in `.emad_verify` beside the worktree. KernelExact includes the required fields of Facts only. Early extract attempts with missing declarations or imports were corrected and rerun. The exact signatures below come from the patch. The existing classify theorem is included because its proof changed.

"""
audit=''.join('import '+f.replace('/','.')+'\n' for f in files)
for f,t in zip(files,tests):
 src=Path(f+'.lean').read_text()
 out=(v/(t+'.out')).read_text()
 names=re.findall(r"'([^']+)' depends",out)
 assert names and all(x.endswith('[propext, Classical.choice, Quot.sound]') for x in out.splitlines())
 r+='## '+f+'.lean\n\n`'+names[0].rsplit('.',1)[0]+'`\n\n```lean\n'
 if t=='MirrorTest':r+='variable {d : ℕ}\n'
 for n in names:
  audit+='#print axioms '+n+'\n'
  sig=re.search(r'^(?:def|theorem) '+n.split('.')[-1]+r'\b.*?(?= := by| where\n| :=\n)',src,re.M|re.S).group()
  r+=sig+'\n\n'
 r+='NOCODE\n\n`#print axioms`\n\n```text\n'+out+'NOCODE\n\n'
(v/'Audit.lean').write_text(audit)
Path('../EMAD_PR_STAGE_REPORT.md').write_text(r.replace('NOCODE','```')+'## Integrated verification\n\nBuild log in `emad_pr_worktree/.lake/rebuild.log`. Columns give module, elapsed seconds, peak RSS in KiB, exit code and running peak aggregate PSS in KiB.\n')
