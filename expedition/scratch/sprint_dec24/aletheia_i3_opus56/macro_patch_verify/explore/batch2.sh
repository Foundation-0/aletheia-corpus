export UNRANGED=1
for k in 0 1 2 3; do timeout 85 python3 -B ask.py m$k.txt 1 $(cat mm_0$k) & done
timeout 85 python3 -B ask.py core.txt 1 $(cat mods_core2.txt) &
wait
