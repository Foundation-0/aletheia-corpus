# math0 PR stage summary
Branch `study/erdos23-girth9-and-why-peels`, commit `3d77f612e5812e7621a3790a53234f0ef7e55f75` (author Ahraz Arifuddin). Not pushed.
Worktree `/tmp/wt_math0_girth9_cascade` is a SPARSE checkout (/tmp write cap ~48 MB; full tree 166 MB). The commit is still a normal commit on origin/main.
SHA-256 (relative paths):
- studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py 57a2a3248fde1badacff264c737bc87629f71e1047ab5812ba54eba9c4cc26cb
- studies/erdos23-odd-girth-9-and-stability/ERDOS23_NEIGHBORS_CERT.json d7747cd7af2bbb2198a492fc02cbab7af8b53675c21b28e880f3c62658b27ed1 (byte-identical to --write-cert output)
- studies/posdiff-small-n-exact-r2/verify_posdiff_why_peel.py c6437f06fe237e164f8cf6542b3c2f47b1a462b05639183daf6c23092dd06a39 (docstring file name only changed)
- studies/nonsplit-brouwer-k3-r3-multihub/verify_brouwer_k3_r3_multihub.py 4b9bb538d0092974512535815f58aa096d80c72827ffce8db1029a1cd5417b7f
R4 3-mode parity (-I -B, -I -O -B, -I -B -W error): all exit 0, stderr empty, stdout byte-identical.
- probe --check-only 97ccdf32...7780, --self-test ffb841b4...4c13
- posdiff 311ad3ab...58a4 (1758 B); brouwer 94448c9d...5ef (327 B)
verify_apros_gate.py --dupes: 8 new markdown files, 0 FAIL / 0 WARN (long paragraphs split, one duplicate ref reworded).
aletheia audit-check --safety-scan --include-host-hygiene: PASS on all 3 study dirs and the docs file.
Text scan: 0 em/en dashes, 0 /home/, 0 vendor names, 0 SOP/LPI/EXP/CS ids. Two base85 payload lines match case-insensitive vendor/ticket letters by chance (false positives). 0 asserts, 0 floats.
Edits vs sources: removed internal ticket names and cross-refs, dropped unshipped `work/label_cone_c4.cpp` hash, reworded refs to unshipped notes, refreshed the posdiff verifier hash in its report. The probe docstring lines 26-28 were left as is.
Commit has no co-author trailer (the brief forbids vendor names). No new CI workflow added.
PR title and body: MATH0_PR_BODY.md.
Caveat: report cites "pull request 309, commit 1b0c483" for the earlier girth 7 work; unverified here.
