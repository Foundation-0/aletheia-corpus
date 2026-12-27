export WEIGHTS=0 CUDA_VISIBLE_DEVICES=""
sha256sum verify_cdqi_v4.py > "$root/tested_source"
run_verifier_mode() {
    name=$1
    shift
    "$py" "$@" verify_cdqi_v4.py > "$root/$name.out" 2> "$root/$name.err"
    result=$?
    echo "$result" > "$root/$name.status"
    cat "$root/$name.err"
    echo "$name $result"
    return "$result"
}
run_verifier_mode standard -I -B & s=$!
run_verifier_mode optimized -I -O -B & o=$!
run_verifier_mode warnings -I -B -W error & w=$!
wait "$s" && wait "$o" && wait "$w" || { wait; exit 1; }
sha256sum -c "$root/tested_source" && sha256sum "$root"/*.out && cmp "$root"/{standard,optimized}.out && cmp "$root"/{standard,warnings}.out
