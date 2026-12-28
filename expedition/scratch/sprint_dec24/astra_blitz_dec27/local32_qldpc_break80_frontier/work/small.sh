set -euo pipefail
bash work/pymodes.sh lastpy 720-60-13
cd deliverable
g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror src/ceiling.cpp -o ../work/census2
python3 -I -B -W error src/hardware.py ../work/census2 >results/hardware.csv 2> ../work/hwrc
python3 -I -B -W error src/ceiling.py ../work/census2 984-82-13 > ../work/extra.csv 2> ../work/extrarc
