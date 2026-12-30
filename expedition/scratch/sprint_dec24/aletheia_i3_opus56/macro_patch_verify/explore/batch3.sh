LEAN_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/macro_patch_verify/explore/zoo/.lake/build/lib/lean python3 -B ask.py zoo_ask.txt 0 Zoo.A Zoo.B &
export UNRANGED=1
for k in 0 1 2 3; do timeout 85 python3 -B ask.py m$k.txt 1 $(cat mm_0$k) & done
wait
