set -e
sed -i 's/640/1024/g;s/320/512/g' deliverable/src/linear.hpp
sed -i 's/n <= 640/n <= 1024/' deliverable/src/oracle.py
g++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror deliverable/src/prove.cpp -o work/prove
