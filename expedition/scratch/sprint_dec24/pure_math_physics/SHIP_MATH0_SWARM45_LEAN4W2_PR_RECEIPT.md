# SHIP_MATH0_SWARM45 LEAN4W2 PR receipt

PR: https://github.com/Foundation-0/math0/pull/608 (OPEN, base main)
Branch: studies/lean4-wave2-hitting-projection-ramsey-globular
Commit: 0d9a0df20081f6d6901c5e73fe3d3d8dd28e4f5d, 121 files (120 manifested + SHA256SUMS.txt)

Verifiers: static and independent pass standalone (no refs/) under -I -B,
-I -O -B and -I -B -W error: RC=0, byte-identical stdout, 0 B stderr, PYCACHE=0.
Detached stdout SHA-256 matches the sealed audit (static 80d20fc0..., independent ebe59f7b...).

SHA256SUMS.txt: 120 entries, LC_ALL=C sorted, sha256sum -c 100% OK.
Prose gate --dupes --strict: 0 failures, 0 warnings on all 5 study .md files,
the local PR body and the live PR body (fetched back, identical modulo trailing newline).
Leak greps: 0 em/en dashes, 0 host-home paths, 0 campaign IDs, 0 vendor names.

Notes: the four sealed .md reports were reformatted (blank lines inserted, long
lines split at sentence boundaries) to clear A8 paragraph warnings; whitespace-stripped
content is identical to the sealed originals. .lean and .py files are byte-identical
copies (pinned hashes match). README.md added. lake build not run; serialized
lake build + leanchecker --fresh remain pending; all Lean modules tagged uncompiled_source.
