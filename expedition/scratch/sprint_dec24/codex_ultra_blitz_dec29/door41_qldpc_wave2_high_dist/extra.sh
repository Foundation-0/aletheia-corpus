set -eu
source env.sh
"$py" scheduling/third.py 79-16-7 53-7-7 >third.log 2>&1
"$py" geom.py 79-16-7 53-7-7
bash queue.sh 79-16-7 53-7-7
bash milp.sh 79-16-7 53-7-7
