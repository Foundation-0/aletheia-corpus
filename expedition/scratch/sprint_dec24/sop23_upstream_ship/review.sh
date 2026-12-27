set -e
snap=$(cat results/review_dir)
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py" --cli muse --model muse-wonder-1.0 --thinking low --read-only --cwd "$snap" --pool-wait 900 --timeout 300 --prompt "$snap/review.txt" --log "$PWD/verification/review.log" --receipt "$PWD/verification/receipt.md"
