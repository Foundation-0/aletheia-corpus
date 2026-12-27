cd $1; Y=../work/venv/bin/yowasp-yosys
$Y -q -p "read_verilog -sv di_cca.sv di_mac8.sv sync_mac8_baseline.sv; hierarchy -top $2; proc; flatten; opt; techmap; opt; abc -g AND,OR,XOR,NAND,NOR,XNOR,MUX; opt_clean; tee -a ../work/$2.txt stat -top $2; tee -a ../work/$2.txt ltp -noff $2; check" 2>&1 | grep -v 'Breaking' | cut -c1-300| head
grep -E 'cells|\$_|c2|Longest' ../work/$2.txt
