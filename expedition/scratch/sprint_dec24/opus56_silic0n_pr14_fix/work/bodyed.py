import sys
t=open(sys.argv[1]).read()
def R(a,b):
    global t
    if t.count(a)!=1: raise SystemExit("count %d %s"%(t.count(a),a[:70]))
    t=t.replace(a,b)
R("They win only when the synchronous side must pay for its own timing wire and words are short. With a free clock, every delay-insensitive code is strictly beaten.","With a free clock, every delay-insensitive code is strictly beaten. They can win only when the synchronous side must pay for its own timing wire, and then the winner depends on the wire count, the coupling and the kind of synchronous code.")
R("runs 73 exact checks, 13 SymPy checks and 9 negative controls in about 10 seconds","runs 89 exact checks, 13 SymPy checks and 11 negative controls in about 10 seconds\n- `verify_codec_faults.py`: injects wire flips and timed pulses into the codec gates, and checks that all 1348 gate mutants are caught\n- `yosys_check.py`: rebuilds the netlist from the RTL and proves eight decoder properties by SAT (needs Yosys)")
R("fourteen key results","fifteen key results")
R("Yosys gate netlist bound","Yosys gate netlist (254 cells) bound")
R("covers all nine files in the directory","covers the 13 other files in the directory")
R("4. When sync pays one strobe wire, DI codes win for short words and lose once a strobe is shared across two or more byte lanes.","4. When sync pays one strobe wire, a small DI code copied per lane loses its lead once two byte lanes share the strobe. A DI word as wide as the strobe's own word can still win (S5, S6).")
R("or when the async side also pays its acknowledge wire.","or when the async side also pays its acknowledge wire. With only the strobe charged, 1-of-16 x2 stays at every coupling tested and 4-of-11 only at zero coupling (F2).")
R("Distance-4 codes have zero exposure.","Constant-weight codes with distance 4 have zero exposure.\n7. After completion, the decoder refuses the word if any wire changes before the consumer takes it.")
R("9/9 OK","13/13 OK")
R("all three stdout hashes match `4cf1d00818bc95e64e7cecdf3dcf635c341b446c98c8c1a7c2c24d4fae320d7a`","all three stdout hashes match, for the main verifier `49b4596d21181a4cd4d8c55da7a3b05b1f3adf9a314001a33ce93b97536b169a` and for the fault tests `e41cecea56f9b5c2c3bdaae9cc01dde29234debb2ef2a44490cce0749792560d`")
R("pairs, 0 errors","pairs, 0 errors\n- Flips after completion: 16,776,960 cases, 0 accepted")
R("The tables rank a finite candidate list, not all possible codes.","The tables rank a finite candidate list, not all possible codes. Flips that arrive together with a word can still form another legal word.")
open(sys.argv[2],'w').write(t)
