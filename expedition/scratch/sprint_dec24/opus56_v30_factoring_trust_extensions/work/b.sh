cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/deliverable/lean
../../work/lk.sh lake build --wfail | grep -vE '^trace|^✔' | cut -c1-1500 | head -${1:-120}
