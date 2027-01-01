# SHIP RECEIPT: kernels PR #115 (reopen prototypes)

- PR: https://github.com/Moissanite-Labs/kernels/pull/115
- Commit: 542f42d09e7b302895ffde857c45a239c0b7dedd
- Branch: studies/reopened-non-normal-feedback-dtn-gates
- Folder: studies/reopened-non-normal-feedback-dtn-gates/ (9 files)

## stdout SHA-256 (3-mode byte-identical, 0 B stderr, PYCACHE=0)

- reopen_feedback_and_bandpass_proto.py: 0c51f71abd400b6f38f47105870dcf397cf489e64f61d05ea8adf29da832177e (2,957 checks)
- reopen_passive_dtn_and_gates_proto.py: 85acb56dcdd4c01f540bb9d91753dd6271d58ff57fe5c9ff0fd2a006738ff782 (869 checks)
- verify_reopen_prototypes_independent.py: 666764fdb18dcf380201d41e400b93959d69e6744c7d777dc5a7e87dd7bba021 (16,355 checks)

## Gates

- 9/9 runs RC=0 (3 scripts x 3 modes: -I -B, -I -O -B, -I -B -W error)
- sha256sum -c SHA256SUMS.txt: 8/8 OK
- apros gate --dupes --strict: 0 failures on all 5 .md files + PR body (live re-fetch RC=0)
- Scrub: 0 em/en dashes, 0 KG-/SOP-/LPI-/home-/usernames, 0 vendor names
