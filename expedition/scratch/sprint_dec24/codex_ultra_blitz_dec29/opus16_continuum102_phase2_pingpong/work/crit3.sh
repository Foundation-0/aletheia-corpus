P="timeout 50 $HOME/.cache/door39-venv/bin/python -W ignore"
for E in 1e4 1e5 1e6 1e7; do $P crit2.py 0.996216774517378688 0 0 0.5620139232 $E 48 1e-11 & done
for E in 1e5 1e6 1e7; do $P crit2.py 0.9 0.432769621301 0 0.3303159883 $E 48 1e-11 & done
$P crit2.py 0.996216774517378688 0 0 0.5620139232 1e6 72 1e-11 & $P crit2.py 0.996216774517378688 0 0 0.5620139232 1e7 48 1e-12 &
wait
