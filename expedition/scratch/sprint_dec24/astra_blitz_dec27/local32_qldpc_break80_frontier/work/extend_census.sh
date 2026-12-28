set -e
cd deliverable
sed -e 's/range(21,30)/range(2,21)/' -e 's/range(21,27)/range(2,21)/' src/ceiling.py > ../work/low.py
python3 -I -B -W error ../work/low.py ../work/census2 > ../work/low.csv 2> ../work/lowrc
