set -eu
cd deliverable
time python3 -I -B -W error src/replay.py ../work/prove >results/cpp.csv
time python3 -I -B -W error src/replay.py ../work/prove find >results/discovery.csv
