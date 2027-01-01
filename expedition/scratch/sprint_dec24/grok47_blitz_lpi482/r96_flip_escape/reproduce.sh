set -eu
python prepare.py | tee prepare.log
bash run.sh
python check.py
g++ -O3 -march=native count.cpp -o count
./count main?.delta | tee count.log
python stats.py | tee stats.log
gcc -O3 -march=native low.c -o low
./low main?.delta >low.log
awk '/^low/{g+=$5;if(!m||$4<m)m=$4;if($4>M)M=$4}END{print g,m,M}' low.log
tail -3 low.log
python path.py
python witness.py | tee witness.log
