PR: https://github.com/Foundation-0/math0/pull/447
Branch: study/init-lean-437-sft-v2
Head SHA: 529735bdec5f99a166800f88f36d28bedf928508
Author check: shahid arifuddin <shahid@askaconsult.com>; zero Co-Authored-By in commit message.
CI: gh pr checks 447 --repo Foundation-0/math0 -> 3/3 SUCCESS (Analyze (actions), Analyze (python), CodeQL all pass).
Live HF dataset: https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v2 at SHA 8453673fc204cde6eb048c38b84b7235f768700d (verified via HF API).
SHA256SUMS: 26/26 OK in working tree; 26/26 OK in clean git archive HEAD extraction.
R4: PYTHONDONTWRITEBYTECODE=1 bash miner/test.sh -> 27/27 PASS; 0 __pycache__/.pyc; git status clean.
Leak scan: 27 files, 0 hits (raw + decoded JSON strings); 0 weight/parquet blobs.
Apros gate --dupes --strict: 0 failure(s), 0 warning(s) on README.md, RUN.md, pr_body.md, and live_pr_body.md.
ship_work/: deleted completely and confirmed absent.
