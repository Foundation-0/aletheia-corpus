cd "$(dirname "$0")"; cp ../../silic0n_repo/studies/async-vlsi-interconnect/async_codec_ref.sv .
for t in encoder decoder; do cat > $t.ys <<X
read_verilog -sv async_codec_ref.sv
hierarchy -check -top s2x8_$t
proc; flatten; opt_clean; opt_expr; techmap; opt_expr; opt_merge; opt_clean
check
stat
write_json $t.json
X
../venv/bin/yowasp-yosys -l $t.log -q -s $t.ys 2>&1 | grep -v 'found logic loop\|^ \|loop' | head -20; sed -n '/=== /,$p' $t.log | tail -18; done
