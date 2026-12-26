export LEAN_PATH="$PWD/base:$PWD"
time lean -DwarningAsError=true Transpose.lean >tr.log 2>&1
head -80 tr.log
