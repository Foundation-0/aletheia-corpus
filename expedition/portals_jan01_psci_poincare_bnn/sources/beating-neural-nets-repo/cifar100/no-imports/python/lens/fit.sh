# Arguments are optional CPU IDs. With only a worker count, let the OS
# schedule within its existing cpuset. '-' also disables pinning that worker.
set -eu
if [ "$#" -eq 1 ];then count=$1;shift;for ((i=0;i<count;i++));do set -- "$@" -;done;fi
(( $# > 0 && $# <= $(wc -c <train.y) )) || exit 2
python3 -I -S sketch.py
mkdir team
echo $# > team/size
pids=()
trap 'for p in "${pids[@]}";do kill "$p" 2>/dev/null || :;done' EXIT
r=0
for cpu in "$@";do
    prefix=()
    if [ "$cpu" != "-" ];then prefix=(taskset -c "$cpu");fi
    mkfifo team/"$r".{in,out}
    echo "$r" >team/"$r".rank
    "${prefix[@]}" python3 -I -S worker.py <team/"$r".rank &
    pids+=("$!")
    r=$((r+1))
done
python3 -I -S coordinator.py
for p in "${pids[@]}";do wait "$p";done
trap - EXIT
