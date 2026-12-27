import os
S=os.environ['S']
def ed(n,prs):
    t=open(S+'/'+n).read()
    for a,b in prs:
        if t.count(a)!=1: raise SystemExit("%s count %d: %s"%(n,t.count(a),a[:80]))
        t=t.replace(a,b)
    open(S+'/'+n,'w').write(t)
ed('README.md',[
 (" A delay-insensitive word as wide as the strobe's own word can still win:","\n\n   A delay-insensitive word as wide as the strobe's own word can still win:"),
 (" When only the strobe is charged, strobed codes","\n\n   When only the strobe is charged, strobed codes"),
 ("so no novelty is claimed. Two flips","so no novelty is claimed.\n\nTwo flips"),
 ("in our runs. Only the link","in our runs.\n\nOnly the link")])
P='\n*Proof.*'
ed('ASYNC_VLSI_INTERCONNECT_THEOREMS.md',[
 ("activity of wire i.\n*Proof.*","activity of wire i.\n\n*Proof.*"),("QED.\nEvery such code costs","QED.\n\nEvery such code costs"),
 ("worst-case Miller factor.\n*Proof.*","worst-case Miller factor.\n\n*Proof.*"),("on 4 wires]\n*Why DI","on 4 wires]\n\n*Why DI"),
 ("errors are detected.\n*Proof.*","errors are detected.\n\n*Proof.*"),
 (" The 35 grid points split as","\n\nThe 35 grid points split as"),
 ("n<=14).\nSince sum_m","n<=14).\n\nSince sum_m"),
 (" Phase-order carries more bits","\n\nPhase-order carries more bits"),
 ("It is not DI, since skew turns every symbol into another valid one.","It is not DI: with one of 4 wires late by 3/2 slots, 72 of 96 cases read as another valid symbol."),
 ("never from the live wires.\n`valid_o`","never from the live wires.\n\n`valid_o`"),
 ("Otherwise `illegal_o` is high.","If completion holds but either of the other two fails, `illegal_o` is high instead."),
 ("returned to zero.\n`cap` and","returned to zero.\n\n`cap` and"),
 ("Yosys also proves p1-p8","The \"first decoder\" columns come from this netlist with capture and the two checks switched off. That model gives the same 32 and 25 as the first published netlist.\n\nYosys also proves p1-p8")])
