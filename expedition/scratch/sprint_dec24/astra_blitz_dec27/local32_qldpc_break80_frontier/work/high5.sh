set -eu
cd work
g++ -std=c++17 -O3 -march=native wide.cpp -o wide
python3 hunt.py 940,31,12,11000,1,wide 940,32,12,10000,72,wide 940,30,12,9000,25,wide 154,37,13,8000,56,wide,1 154,33,13,7000,63,wide,1 154,34,13,6000,71,wide,1 154,31,13,7000,25,wide,1 154,41,13,7500,15,wide,1 > H.log 2>&1
