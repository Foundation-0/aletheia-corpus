export PHS=1 CAP=100 TOL=2e-4 MEM=2500M
B='S2("g_110_40","m")'; T='S2("g_110_40","t")'
j(){ ZT="$3" TH=${TH:-1} ./run.sh $1 "$2" > /dev/null; echo "$1 $(tail -1 log/$1.log | cut -c1-55 | grep -o 'P .*') | $(head -1 log/$1.log | grep -o 'free [0-9]*') $(head -1 log/$1.log | grep -o 'dims [0-9]*') t $(tail -1 log/$1.log | grep -o ' t [0-9]* ')"; }
