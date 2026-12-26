# Harvested analytical notes from w2_oph_fable.log (JSONL, parsed — raw log NOT dumped)
# 55 assistant text/thinking/bash-command blocks; 43 keyword-relevant tool results

## Part A — assistant text, thinking, and command entries (chronological)

---- [bash-cmd] log line 7 (225 chars) ----
mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable; cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography; ls -la; wc -l REPORT.md FINDINGS.md; cat FINDINGS.md; ls repo | head -80

---- [bash-cmd] log line 9 (103 chars) ----
ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/ | head -50; ls [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch | head -80

---- [bash-cmd] log line 17 (187 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; git log --oneline | head -3; ls Lean code model evidence extra flagship tools | head -150; ls ../scratch

---- [bash-cmd] log line 19 (251 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -rIl -i "jacobson\|4 \* Real.pi \* ℓ ^ 4 / 15\|diamond" --include=*.lean --include=*.py --include=*.md --include=*.tex . 2>/dev/null | grep -v "^./.git" | head -60

---- [bash-cmd] log line 21 (327 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -rIl -i "B6\|7875\|12600" --include=*.lean --include=*.py --include=*.md --include=*.tex --include=*.json . 2>/dev/null | grep -v "^./.git" | head -40; echo ---; grep -rIl -i "Z6\|su(2), su(3)\|so(5)\|dim.*12" --include=*.lean . | head -40

---- [bash-cmd] log line 24 (358 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; wc -l Lean/Screen/A5OPH.lean Lean/Screen/Z6Exact.lean Lean/Screen/Z6Descent.lean Lean/Geometry/FlatDiamond*.lean Lean/ObserverPatchHolography/EinsteinBranch/*.lean; grep -n "Knapp\|classif\|so(5)\|𝔰𝔬\|cited\|not in Mathlib\|Mathlib does not" Lean/Screen/A5OPH.lean | head -40

---- [bash-cmd] log line 26 (240 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; sed -n 1,120p Lean/Screen/A5OPH.lean; sed -n 355,385p Lean/Screen/A5OPH.lean; sed -n 505,535p Lean/Screen/A5OPH.lean; sed -n 895,1197p Lean/Screen/A5OPH.lean

---- [bash-cmd] log line 29 (143 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; cat Lean/Screen/Z6Descent.lean; cat Lean/Screen/Z6Exact.lean

---- [bash-cmd] log line 35 (286 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; ls paper | head -60; ls code/a5_closure | head -100; python3 -I -B -c "
import json
d=json.load(open('code/a5_closure/manifests/global_form_semantic_artifact.json'))
print(json.dumps(d,indent=1)[:6000])"

---- [bash-cmd] log line 40 (244 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -n -i "Z_6\|mathbb{Z}_6\|global form\|S(U(3)\|Z}/6\|quotient" paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex | head -80

---- [bash-cmd] log line 43 (229 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; f=paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex; sed -n 88,132p $f; sed -n 560,700p $f; sed -n 1975,2000p $f

---- [bash-cmd] log line 336 (167 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; cat Lean/ObserverPatchHolography/EinsteinBranch/StationarityReadout.lean | head -200

---- [bash-cmd] log line 338 (319 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; f=paper/recovering_observer_spacetime_and_einstein_dynamics_from_overlap_consistency.tex; wc -l $f; grep -n -i "stationar\|fixed volume\|15}\|12\\\\pi\|w=-1\|w = -1\|tagOpen\|tagSupplied\|has not been read\|not been read" $f | head -120

---- [thinking] log line 355 (192 chars) ----
I'm still reading: OPH's gauge Lean files and paper already mark the global form as open, and I'm now reading the gravity paper's stationarity theorem before writing the verification script.



---- [bash-cmd] log line 356 (193 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; f=paper/recovering_observer_spacetime_and_einstein_dynamics_from_overlap_consistency.tex; sed -n 2196,2330p $f

---- [bash-cmd] log line 362 (374 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; f=paper/recovering_observer_spacetime_and_einstein_dynamics_from_overlap_consistency.tex; grep -n "prop:finite-record-bound\|prop:full-surface\|eq:area-volume\|prop:fisher-contraction\|lem:small-ball\|thm:regional-einstein-bound\|thm:record-area-response" $f | head -40; sed -n 2090,2196p $f

---- [bash-cmd] log line 374 (194 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; ls model/executable_model model/candidate_laws model/candidate_laws/* | head -120; sed -n 1,80p model/README.md

---- [bash-cmd] log line 376 (236 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; ls model/executable_model model/candidate_laws/unison model/candidate_laws/unison/round_screen | head -150; sed -n 1,60p model/executable_model/README.md

---- [bash-cmd] log line 384 (171 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; ls -la model/executable_model/carriers/; sed -n 1,140p model/executable_model/carrier.py

---- [bash-cmd] log line 386 (311 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; cat model/candidate_laws/unison/PREMISES.md | head -120; ls model/candidate_laws/unison/entropy model/candidate_laws/unison/capacity model/candidate_laws/unison/records model/candidate_laws/unison/round_screen/records | head -80

---- [bash-cmd] log line 392 (231 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo/model/candidate_laws/unison; wc -l SPEC.md round_screen/ENTROPY.md entropy/README.md round_screen/README.md capacity/README.md; sed -n 1,120p SPEC.md

---- [bash-cmd] log line 503 (148 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo/model/candidate_laws/unison; sed -n 1,119p round_screen/ENTROPY.md

---- [text] log line 508 (182 chars) ----
Reading is done on the gravity side (OPH's own stock identity gives the exact stationarity condition); now locating the dispersion formulas and then starting the verification script.

---- [bash-cmd] log line 509 (374 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -n "7875\|12600\|840\|a\^2}{20}\|sec:angles" paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex | head -30; grep -rn "7875\|12600" --include=*.json --include=*.md --include=*.lean --include=*.py . 2>/dev/null | grep -v "^./.git" | cut -c1-260 | head -20

---- [bash-cmd] log line 512 (184 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; sed -n 1730,1845p paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex

---- [bash-cmd] log line 721 (529 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; cat Lean/lean-toolchain; grep -n -A6 '"name": "mathlib"' Lean/lake-manifest.json | head -12; grep -n '"rev"' Lean/lake-manifest.json | head -3; for r in gravity continuum fractals physics0; do echo "== $r"; timeout 40 gh repo view Foundation-0/$r --json name,description,pushedAt,defaultBranchRef,diskUsage 2>&1 | head -5; timeout 40 gh pr list -R Foundation-0/$r --state open --limit 30 --json number,title,author,updatedAt 2>&1 | head -40; done

---- [thinking] log line 743 (128 chars) ----
Several open Foundation-0 PRs look directly relevant, so I'm pulling their file trees to pin down the exact operators to cite.



---- [bash-cmd] log line 744 (541 chars) ----
mkdir -p [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh && cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; for r in gravity continuum fractals physics0; do timeout 60 gh api "repos/Foundation-0/$r/git/trees/main?recursive=1" --jq '.tree[] | select(.type=="blob") | .path' > tree_$r.txt 2>err_$r.txt; wc -l tree_$r.txt; done; grep -i -h "kerr\|kahler\|kähler\|schur\|pluck\|krein\|isotrop\|design\|jacobson\|diamond\|koide\|circulant\|gleason\|icosa\|600\|h4\|leech\|shell" tree_*.txt | head -80

---- [bash-cmd] log line 747 (420 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; for r in gravity continuum fractals physics0; do echo "== $r"; grep -i "kerr\|kahler\|pluck\|krein\|isotrop\|sidelnikov\|design\|jacobson\|causal\|koide\|circulant\|gleason\|icosa\|sitter\|einstein\|horizon\|entropy\|gauge\|sm86\|lattice-iso\|tight" tree_$r.txt | grep -v "^.github" | sed 's#/[^/]*$##' | sort | uniq -c | sort -rn | head -25; done

---- [bash-cmd] log line 750 (269 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; for r in gravity fractals physics0 continuum; do echo "== $r"; sed 's#/[^/]*$##' tree_$r.txt | awk -F/ '{print $1"/"$2"/"$3}' | sort | uniq -c | sort -rn | head -45; done 2>/dev/null | cut -c1-110

---- [bash-cmd] log line 758 (885 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; get(){ timeout 60 gh api "repos/Foundation-0/$1/contents/$2" -H "Accept: application/vnd.github.raw" > "$3" 2>/dev/null; wc -l "$3"; }; 
get continuum studies/leech-unconditional-pi-defect/LeechUnconditionalPiDefect/SidelnikovTensor.lean sidelnikov.lean
get continuum packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean kahler_schur.lean
get continuum packages/kahler-schur-ptkrein/KahlerSchurPTKrein/PTKrein.lean ptkrein.lean
grep -n "platonic-whitening\|coxeter-pi\|quasicrystal-scale\|curvature-triad\|causal-currents" tree_continuum.txt | head -50; grep -n "^formal/\|^monographs/" tree_gravity.txt | head -30; grep -n "gravitational-atom\|witness\|orbits\|critical" tree_fractals.txt | head -20; grep -n "tsirelson\|schwarzschild\|clifford" tree_physics0.txt | grep -i "lean\|\.py$" | head -20

---- [bash-cmd] log line 760 (332 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; sed -n 1,60p sidelnikov.lean; grep -n "^theorem\|^lemma\|^def " sidelnikov.lean | head -50; echo ----; sed -n 1,45p kahler_schur.lean; grep -n "^theorem" kahler_schur.lean | head -30; echo; sed -n 1,30p ptkrein.lean; grep -n "^theorem" ptkrein.lean | head -20

---- [bash-cmd] log line 765 (443 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; grep -n "sidelnikov\|design\|Sidelnikov" sidelnikov.lean | head -40; for pr in "fractals 70" "fractals 68" "continuum 35" "continuum 84" "continuum 81" "physics0 24" "gravity 40"; do set -- $pr; echo "== $1 #$2"; timeout 60 gh pr view $2 -R Foundation-0/$1 --json files,body --jq '(.files|map(.path)|.[0:14]|join("\n")), "--BODY--", (.body[0:900])' 2>&1 | head -40; done

---- [bash-cmd] log line 779 (615 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; br=$(timeout 40 gh pr view 35 -R Foundation-0/continuum --json headRefName,headRefOid --jq '.headRefName+" "+.headRefOid'); echo "$br"; set -- $br; for f in FourDesignIsotropy V120Geometry; do timeout 60 gh api "repos/Foundation-0/continuum/contents/packages/lattice-isotropy-upgrade/LatticeIsotropy/$f.lean?ref=$2" -H "Accept: application/vnd.github.raw" > $f.lean; wc -l $f.lean; done; sed -n 1,40p FourDesignIsotropy.lean; grep -n "^theorem\|^def " FourDesignIsotropy.lean | head -60; grep -n "^theorem\|^def " V120Geometry.lean | head -40

---- [bash-cmd] log line 790 (609 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo/model/executable_model/carriers; sha256sum *.npz; python3 -I -B - <<'EOF'
import zipfile, ast, struct
for lv in (0,1,2):
    z = zipfile.ZipFile(f'FEDERATION_LEVEL{lv}.npz')
    for n in z.namelist():
        b = z.read(n)
        maj = b[6]; hl = struct.unpack('<H', b[8:10])[0] if maj==1 else struct.unpack('<I', b[8:12])[0]
        off = 10 if maj==1 else 12
        hdr = ast.literal_eval(b[off:off+hl].decode('latin1'))
        print(lv, n, hdr, len(b)-off-hl)
EOF
grep -n "digest\|sha256\|SHA" ../validation.py | head -20

---- [thinking] log line 1015 (198 chars) ----
I've finished the research and am now writing the verification script covering the kernel identities, stationarity on the real carriers, moment isotropy, and the cohomology and global-form checks.



---- [bash-cmd] log line 1018 (128 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable && time python3 -I -B verify_oph_physics.py 2>&1 | tail -150

---- [bash-cmd] log line 1039 (143 chars) ----
wc -l verify_oph_physics.py && grep -n "def conj_action" verify_oph_physics.py && awk 'NR>=2 && NR<=6' verify_oph_physics.py | cat -A | head -8

---- [bash-cmd] log line 1045 (93 chars) ----
sed -n 30,60p verify_oph_physics.py | cat -A | cut -c1-80; grep -c '^$' verify_oph_physics.py

---- [bash-cmd] log line 1051 (195 chars) ----
grep -c "^def qadd" verify_oph_physics.py; grep -n "^section(" verify_oph_physics.py | head -30; awk 'length($0)==0{b++} END{print b}' verify_oph_physics.py; sed -n 196,215p verify_oph_physics.py

---- [bash-cmd] log line 1058 (37 chars) ----
sed -n 668,736p verify_oph_physics.py

---- [bash-cmd] log line 1080 (5722 chars) ----
python3 -I -B - <<'EOF'
from pathlib import Path
p = Path('verify_oph_physics.py')
s = p.read_text()

def rep(old, new, count=1):
    global s
    if s.count(old) != count:
        raise SystemExit("pattern count %d != %d for: %s" % (s.count(old), count, old[:70]))
    s = s.replace(old, new)

# --- Screen helpers: face adjacency and corner discs
rep('''    def cut(self, region):''',
'''    def face_distance(self, f0):
        """Distance between corners (faces of the seam complex), two corners adjacent iff they share a seam."""
        dist = {f0: 0}
        frontier = [f0]
        while frontier:
            nxt = []
            for f in frontier:
                for e in self.face_edges[f]:
                    for g in self.edge_faces[e]:
                        if g not in dist:
                            dist[g] = dist[f] + 1
                            nxt.append(g)
            frontier = nxt
        return dist

    def disc(self, f0, r):
        """Homes incident to a corner at corner-distance <= r - 1 from corner f0 (the radius-r disc)."""
        dist = self.face_distance(f0)
        return set(v for f, d in dist.items() if d <= r - 1 for v in self.faces[f])

    def cut(self, region):''')

# --- disc section
start = s.index("# ---- discrete area deficit at fixed volume: discs around a 5-corner vs a 6-corner ----")
end = s.index("check(\"1D.19 defect count is level independent")
new_disc = '''# ---- discrete area deficit at fixed volume: discs around a 5-corner vs a 6-corner ----
S2 = SCREENS[2]
pent_idx2 = [f for f, c in enumerate(S2.faces) if len(c) == 5]
dist_to_pent = {}
for f in pent_idx2:
    for g, d in S2.face_distance(f).items():
        dist_to_pent[g] = min(d, dist_to_pent.get(g, d))
flat_idx = max(range(len(S2.faces)), key=lambda f: (dist_to_pent[f], -f))
pent_gap = min(S2.face_distance(pent_idx2[0])[f] for f in pent_idx2[1:])
check("1D.15a L2: neighbouring 5-corners are 4 corner-steps apart; the flattest corner is 2 steps from a 5-corner",
      pent_gap == 4 and dist_to_pent[flat_idx] == 2)
disc_tab = []
ok_cone, ok_flat = True, True
for r in (1, 2, 3, 4):
    reg = S2.disc(pent_idx2[0], r)
    disc_tab.append(("cone", r, len(reg), S2.cut(reg), S2.enclosed_pentagons(reg)))
    ok_cone = ok_cone and len(reg) == 5 * r * r and S2.cut(reg) == 5 * r and S2.enclosed_pentagons(reg) == 1
for r in (1, 2):
    reg = S2.disc(flat_idx, r)
    disc_tab.append(("flat", r, len(reg), S2.cut(reg), S2.enclosed_pentagons(reg)))
    ok_flat = ok_flat and len(reg) == 6 * r * r and S2.cut(reg) == 6 * r and S2.enclosed_pentagons(reg) == 0
check("1D.15 L2 corner discs: around a 5-corner (V, A) = (5r^2, 5r), r = 1..4; around a flat 6-corner (6r^2, 6r), r = 1, 2",
      ok_cone and ok_flat, "(kind, r, V, A, n5) = %s" % disc_tab)
check("1D.16 discrete area deficit: A^2 = (6 - n5) V exactly, so A^2/V drops 6 -> 5 per enclosed pi/3 defect",
      all((6 - n5) * V == A * A for _, _, V, A, n5 in disc_tab))
mixed = S2.disc(flat_idx, 3)
check("1D.17 the deficit is linear in the radius (A_flat - A_cone = r), not cubic as for smooth 2D curvature; "
      "a flat-centred disc of radius 3 already swallows a defect",
      all(6 * r - 5 * r == r for r in (1, 2, 3, 4)) and S2.enclosed_pentagons(mixed) >= 1,
      "flat-centred r=3: V=%d A=%d n5=%d" % (len(mixed), S2.cut(mixed), S2.enclosed_pentagons(mixed)))
frac_tab = []
for lv, S in SCREENS.items():
    near = set(v for c in S.faces if len(c) == 5 for v in c)
    frac_tab.append((lv, len(near), S.n))
check("1D.18 homes touching a 5-corner: 20/20, 60/80, 60/320 -> fraction 3 * 4^-k for k >= 1 (flat almost everywhere)",
      [x[1] for x in frac_tab] == [20, 60, 60], frac_tab)
'''
s = s[:start] + new_disc + s[end:]

# --- conj action via the group table
start = s.index("def conj_action(i, v):")
end = s.index('section("PART 3B')
new_conj = '''PORTS12 = [IDX[q] for q in NBR12]
perm_ok = all(sorted(MUL[MUL[i][n]][INV[i]] for n in PORTS12) == sorted(PORTS12) for i in range(120))
stab = [i for i in range(120) if MUL[MUL[i][PORTS12[0]]][INV[i]] == PORTS12[0]]
check("3A.9 the 12 ports are one conjugacy class of 2.A5 (order-10 icosians of real part phi/2); "
      "conjugation permutes them and -1 acts trivially",
      perm_ok and all(ORD[n] == 10 for n in PORTS12)
      and len(set(MUL[MUL[i][PORTS12[0]]][INV[i]] for i in range(120))) == 12)
check("3A.10 the stabiliser of a port in 2.A5 is cyclic of order 10 (in A5: order 5)",
      len(stab) == 10 and any(ORD[i] == 10 for i in stab) and NEG in stab)

'''
s = s[:start] + new_conj + s[end:]

# --- A5 perfect
start = s.index('check("3B.1 A5 is generated by an involution and an element of order 3; A5 is perfect"')
end = s.index("def cocycle_rows():")
new_perf = '''AINV = [next(x for x in range(60) if AM[a][x] == A_ID) for a in range(60)]
acomm = set(AM[AM[a][b]][AM[AINV[a]][AINV[b]]] for a in range(60) for b in range(60))
agen = set(acomm)
afr = list(acomm)
while afr:
    x = afr.pop()
    for y in acomm:
        z = AM[x][y]
        if z not in agen:
            agen.add(z)
            afr.append(z)
check("3B.1 A5 is generated by an involution and an element of order 3; A5 is perfect (Hom(A5, F_p) = 0)",
      GENS is not None and len(agen) == 60)


'''
s = s[:start] + new_perf + s[end:]

# --- far pentagon
start = s.index("    pent = [f for f, c in enumerate(S.faces) if len(c) == 5]\n    far = max(")
end = s.index("    _, left1, _ = S.peel(removed_faces=(pent[0],))")
s = s[:start] + '''    pent = [f for f, c in enumerate(S.faces) if len(c) == 5]
    fd = S.face_distance(pent[0])
    far = max(pent[1:], key=lambda f: (fd[f], -f))
''' + s[end:]
p.write_text(s)
EOF
time python3 -I -B verify_oph_physics.py 2>&1 | grep -v "^PASS" | tail -60

---- [text] log line 1098 (183 chars) ----
Script is at 102/106 checks passing; fixing two bugs in my own test code (a kernel exponent typo and the twice-punctured fundamental-group count), then running the three parity modes.

---- [bash-cmd] log line 1099 (2089 chars) ----
python3 -I -B - <<'EOF'
from pathlib import Path
p = Path('verify_oph_physics.py')
s = p.read_text()

def rep(old, new, count=1):
    global s
    if s.count(old) != count:
        raise SystemExit("pattern count %d != %d for: %s" % (s.count(old), count, old[:70]))
    s = s.replace(old, new)

rep("if (2 * 2 * m + 4 * a) % 12 == 0 and (-3 * m + 6 * b) % 12 == 0]",
    "if (2 * m + 4 * a) % 12 == 0 and (-3 * m + 6 * b) % 12 == 0]")
rep("        return ngen, len(alive), order\n",
    "        residual = sorted(c for f, c in count.items() if f not in used)\n"
    "        self.last_residual = residual\n"
    "        return ngen, len(alive), order\n")
rep('''    _, left1, _ = S.peel(removed_faces=(pent[0],))
    _, left2, _ = S.peel(removed_faces=(pent[0], far))
    check("3D.3 L%d: one puncture leaves pi_1 = 1 (no flux), two punctures leave exactly one free generator" % lv,
          left1 == 0 and left2 == 1)''',
'''    _, left1, _ = S.peel(removed_faces=(pent[0],))
    _, left2, _ = S.peel(removed_faces=(pent[0], far))
    res2 = [c for c in S.last_residual if c]
    # after peeling, each surviving relator carries exactly two live generators and identifies them
    check("3D.3 L%d: one puncture leaves pi_1 = 1 (no flux); two antipodal punctures leave pi_1 = Z "
          "(%d live generators chained by %d two-generator relators)" % (lv, left2, len(res2)),
          left1 == 0 and left2 >= 1 and all(c == 2 for c in res2) and left2 - len(res2) == 1)''')
p.write_text(s)
EOF
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do /usr/bin/time -f "%es" python3 $mode verify_oph_physics.py > /tmp/w22_$(echo $mode | tr -d ' -').txt 2>/tmp/w22_err.txt; echo "mode [$mode] exit=$? $(tail -1 /tmp/w22_err.txt) $(tail -2 /tmp/w22_$(echo $mode | tr -d ' -').txt | tr '\n' ' ')"; done; sha256sum /tmp/w22_IB.txt /tmp/w22_IOB.txt /tmp/w22_IBWerror.txt; grep -c "^PASS" /tmp/w22_IB.txt; grep "^FAIL" /tmp/w22_IB.txt; find . -name __pycache__ | wc -l; grep -n "^\s*assert " verify_oph_physics.py | wc -l; grep -n "3B.2\|3B.3\|3D.3\|1D.15\|1D.17\|2B.5" /tmp/w22_IB.txt | cut -c1-330

---- [bash-cmd] log line 1102 (652 chars) ----
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do tag=$(echo $mode | tr -d ' -'); s=$(date +%s.%N); python3 $mode verify_oph_physics.py > /tmp/w22_$tag.txt 2>/tmp/w22_err_$tag.txt; rc=$?; e=$(date +%s.%N); echo "mode [$mode] exit=$rc secs=$(echo "$e - $s" | bc) stderr_bytes=$(wc -c < /tmp/w22_err_$tag.txt) :: $(tail -2 /tmp/w22_$tag.txt | tr '\n' ' ')"; done; sha256sum /tmp/w22_IB.txt /tmp/w22_IOB.txt /tmp/w22_IBWerror.txt; grep -c "^PASS" /tmp/w22_IB.txt; grep "^FAIL" /tmp/w22_IB.txt; find . -name __pycache__ | wc -l; grep -c "^\s*assert " verify_oph_physics.py; grep "3B.2\|3B.3\|3D.3\|1D.15\|1D.17\|2B.5\|3C.1 " /tmp/w22_IB.txt | cut -c1-330

---- [bash-cmd] log line 1146 (573 chars) ----
ls -d [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/*/.lake/packages/mathlib 2>/dev/null | head -5; M=$(ls -d [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/*/.lake/packages/mathlib 2>/dev/null | head -1); [ -z "$M" ] && M=$(find [REDACTED_SECRET:unix_home_path] -maxdepth 6 -type d -path "*.lake/packages/mathlib" 2>/dev/null | head -1); echo "MATHLIB=$M"; cd "$M" 2>/dev/null && git log -1 --format='%H %cd' --date=short 2>/dev/null; ls Mathlib/Algebra/Lie/ | tr '\n' ' ' | head -c 3000; echo; ls Mathlib/LinearAlgebra/RootSystem/ Mathlib/LinearAlgebra/RootSystem/* 2>/dev/null | tr '\n' ' ' | head -c 3000

---- [thinking] log line 1163 (186 chars) ----
All 106 checks pass in the three interpreter modes. Next I'm checking what Mathlib already provides for the Lie-algebra input, then tightening a few weak checks and writing the report.



---- [bash-cmd] log line 1164 (397 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; for d in Mathlib/Algebra/Lie Mathlib/Algebra/Lie/Weights Mathlib/LinearAlgebra/RootSystem Mathlib/LinearAlgebra/RootSystem/Finite Mathlib/LinearAlgebra/RootSystem/GeckConstruction; do echo "== $d"; timeout 60 gh api "repos/leanprover-community/mathlib4/contents/$d?ref=v4.29.1" --jq '.[].name' 2>&1 | tr '\n' ' '; echo; done

---- [bash-cmd] log line 1171 (1254 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; g(){ timeout 60 gh api "repos/leanprover-community/mathlib4/contents/$1?ref=v4.29.1" -H "Accept: application/vnd.github.raw" > "$2" 2>/dev/null; echo "== $1 ($(wc -l < $2) lines)"; }; g Mathlib/Algebra/Lie/Weights/IsSimple.lean ml_issimple.lean; grep -n "^theorem\|^lemma\|^instance\|^def " ml_issimple.lean | head -12; g Mathlib/Algebra/Lie/Weights/RootSystem.lean ml_rs.lean; grep -n "^theorem\|^lemma\|^instance\|^def \|^noncomputable def" ml_rs.lean | head -30; g Mathlib/Algebra/Lie/Weights/Killing.lean ml_kill.lean; grep -n "finrank_rootSpace_eq_one\|finrank\|iSup\|cartan" ml_kill.lean | head -14; g Mathlib/LinearAlgebra/RootSystem/Finite/Lemmas.lean ml_fin.lean; grep -n "^theorem\|^lemma" ml_fin.lean | head -30; g Mathlib/LinearAlgebra/RootSystem/CartanMatrix.lean ml_cm.lean; grep -n "^theorem\|^lemma\|^def " ml_cm.lean | head -20; g Mathlib/Algebra/Lie/Semisimple/Basic.lean ml_ss.lean; grep -n "^theorem\|^lemma\|^instance" ml_ss.lean | head -20; g Mathlib/Algebra/Lie/BaseChange.lean ml_bc.lean; grep -n "^theorem\|^lemma\|^instance" ml_bc.lean | head; g Mathlib/Algebra/Lie/Killing.lean ml_k.lean; grep -n "baseChange\|^instance\|class IsKilling" ml_k.lean | head

---- [bash-cmd] log line 1198 (1429 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -n "def SimpleDims\|theorem sum_eq_eleven\|theorem sum_eq_twelve\|theorem action_trivial_of_card_le_four\|not in Mathlib\|NOT in Mathlib\|no_embedding_of_unique_involution\|theorem no_cyclic_six\|theorem no_orderOf_six" Lean/Screen/A5OPH.lean; grep -n "knapp\|Knapp\|compact simple\|dimension at most\|\\\\label{thm:current-algebra}" paper/deriving_standard_model_gauge_structure_from_observer_overlap_consistency.tex | head -12; grep -n "four_admissible_global_forms\|BOUNDARY\|does not select a physical global form\|port-loop/deck" Lean/Screen/Z6Descent.lean | head; grep -n "same_source_loop_to_tensor_kernel_identification\|\"passed\": false" code/a5_closure/manifests/global_form_semantic_artifact.json | head -4; grep -n "saturated_ceiling_on_fixed_volume_path\|theorem fixed_volume_on_chart_cover" Lean/ObserverPatchHolography/EinsteinBranch/StationarityReadout.lean | head -3; grep -n "Draw an opening load\|uniformly among the three loads\|dσ/dτ = (15/7)" model/candidate_laws/unison/SPEC.md model/candidate_laws/unison/PREMISES.md; grep -n "def B6\|edge30 => -1 / 12600" Lean/Screen/A5PrimitivePortPrediction.lean Lean/Screen/A5OrbitRaySeparation.lean; grep -rn "4 \* Real.pi \* ℓ ^ 4 / 15\|4 \* π \* ℓ ^ 4 / 15\|/ 15" Lean/ObserverPatchHolography/EinsteinBranch/SmallBall.lean | head -5; git log -1 --format='%H %cd' --date=short

---- [bash-cmd] log line 1207 (698 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; for q in Jacobson "de Sitter" Koide Gleason icosahedral "spherical design" "Schur complement" Bekenstein; do for r in gravity continuum fractals physics0; do n=$(timeout 40 gh api -X GET search/code -f q="\"$q\" repo:Foundation-0/$r" --jq '.total_count as $t | ([.items[0:3][].path]|join(" ; ")) as $p | "\($t) :: \($p)"' 2>/dev/null); echo "[$q] $r => $n"; sleep 2; done; done 2>&1 | cut -c1-260; cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_observer_patch_holography/repo; grep -rIl "spherical design\|9-design\|t-design\|McLaren" --include=*.tex --include=*.md --include=*.lean --include=*.py . 2>/dev/null | head -5

---- [text] log line 1216 (185 chars) ----
Foundation-0 survey is nearly done (code search got rate-limited, so I'm fetching two files directly). Next: tighten a few weak checks in the script, then write the report and findings.

---- [bash-cmd] log line 1217 (621 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/_gh; timeout 60 gh api "repos/Foundation-0/gravity/contents/CLAIMS.md" -H "Accept: application/vnd.github.raw" > gravity_claims.md 2>/dev/null; wc -l gravity_claims.md; grep -n -i "bekenstein\|de sitter\|horizon\|entropy\|Lambda\|a_0\|a0 " gravity_claims.md | cut -c1-300 | head -20; timeout 60 gh api "repos/Foundation-0/physics0/contents/certs/quantum/quantum-bell-chsh-tsirelson/PROOFS.md" -H "Accept: application/vnd.github.raw" > tsirelson_proofs.md 2>/dev/null; grep -n -i "schur\|tsirelson\|2√2\|sqrt" tsirelson_proofs.md | cut -c1-200 | head -12

---- [bash-cmd] log line 1231 (6113 chars) ----
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable && python3 -I -B - <<'EOF'
from pathlib import Path
p = Path('verify_oph_physics.py')
s = p.read_text()

def rep(old, new, count=1):
    global s
    if s.count(old) != count:
        raise SystemExit("pattern count %d != %d for: %s" % (s.count(old), count, old[:80]))
    s = s.replace(old, new)

# 1A.7 honest labelling
rep('''check("1A.7 Lambda = 12 pi / A  <=>  Lambda = 3/a^2 on A = 4 pi a^2 (coefficient of pi: 3*4 = 12)",
      3 * 4 == 12)''',
'''check("1A.7 (bookkeeping identity) Lambda * A / pi = (3/a^2) * (4 a^2) = 12 for any horizon radius a",
      all(Fr(3) / a2 * (4 * a2) == 12 for a2 in (Fr(1), Fr(2, 3), Fr(7, 5))))''')

# 1D.11 seam-EPR: explicit reduced density matrix of one home (3 cut seams, chi = 2)
rep('''check("1D.11 seam-EPR state: S(ring) = 5 ln chi, S(path) = 7 ln chi at equal volume 5 (not shape-stationary)",
      A_path - A_ring == 2)''',
'''# one Bell pair per seam: |psi|^2 weights are 1/chi^3 on the diagonal configurations (i, i), i in chi^3
CHI = 2
dimR = CHI ** 3
rho = [[Fr(0)] * dimR for _ in range(dimR)]
for i in range(dimR):            # inside index
    for j in range(dimR):
        # psi(i, k) = delta_{ik} / sqrt(chi^3); rho_ij = sum_k psi(i,k) psi(j,k) = delta_ij / chi^3
        rho[i][j] = sum(Fr(1, dimR) for k in range(dimR) if i == k and j == k)
epr_single = all(rho[i][j] == (Fr(1, dimR) if i == j else 0) for i in range(dimR) for j in range(dimR))
check("1D.11 seam-EPR assignment: one home (3 cut seams, chi = 2) has rho = 1/8, S = 3 ln 2 = |cut| ln chi; "
      "by the product structure S(R) = |cut(R)| ln chi, so S(ring) = 5 ln chi and S(path) = 7 ln chi at V = 5",
      epr_single and S0.cut({0}) == 3 and A_path - A_ring == 2)''')

# 1D.14 swap enumeration
rep('''check("1D.14 L0 minimum cut at V = 5 is 5 (the corner ring), so one-sided: dA >= 0 only, never dA = 0 for all swaps",
      best[5] == 5 and best[4] == 6 and best[6] == 6, "min cut by volume 1..10 = %s" % best[1:11])''',
'''swap_tab = {}
for r in (1, 2):
    reg = S0.ball([0], r)
    base_cut = S0.cut(reg)
    deltas = set()
    for x in reg:
        for y in range(S0.n):
            if y not in reg:
                deltas.add(S0.cut((reg - {x}) | {y}) - base_cut)
    swap_tab[r] = sorted(deltas)
check("1D.14 L0 single-cell swaps at fixed volume on B_1 and B_2: dA >= 0 always and dA > 0 for some swap "
      "(one-sided minimum, not two-sided stationarity); min cut at V = 5 is the corner ring",
      all(min(v) >= 0 and max(v) > 0 for v in swap_tab.values()) and best[5] == 5 and best[4] == 6,
      "dA values: %s ; min cut by volume 1..10 = %s" % (swap_tab, best[1:11]))''')

# 1D.17 data-derived
rep('''      all(6 * r - 5 * r == r for r in (1, 2, 3, 4)) and S2.enclosed_pentagons(mixed) >= 1,''',
'''      all(next(A for k, rr, _, A, _ in disc_tab if k == "flat" and rr == r)
          - next(A for k, rr, _, A, _ in disc_tab if k == "cone" and rr == r) == r for r in (1, 2))
      and [A for k, _, _, A, _ in disc_tab if k == "cone"] == [5, 10, 15, 20]
      and S2.enclosed_pentagons(mixed) >= 1,''')

# 3D.4 real computation of H^1 with Z_p coefficients
rep('''    menus = {d: len(GAMMAS[d]) for d in (1, 2, 3, 6)}
    check("3D.4 L%d: flat flux menu on the twice-punctured screen is Hom(Z, Gamma) = Gamma for each Gamma: "
          "the menu returns the declared coefficient group" % lv, menus == {1: 1, 2: 2, 3: 3, 6: 6})''',
'''    h1 = {}
    for prime in (2, 3):
        for tag, removed in (("closed", ()), ("one", (pent[0],)), ("two", (pent[0], far))):
            h1[(prime, tag)] = S.flat_dim(removed, prime)
    check("3D.4 L%d: dim H^1(screen; F_p) = 0 (closed), 0 (one puncture), 1 (two punctures) for p = 2, 3; "
          "so the flat Z6 flux menu is {0} / {0} / Z6, and for a subgroup Gamma it is Gamma itself" % lv,
          all(h1[(prime, "closed")] == 0 and h1[(prime, "one")] == 0 and h1[(prime, "two")] == 1
              for prime in (2, 3)), h1)''')

rep('''    def face_distance(self, f0):''',
'''    def flat_dim(self, removed_faces, prime):
        """dim over F_p of flat seam cochains modulo gauge: (cycle rank) - rank of the face relator matrix."""
        _, _, tree = self.spanning_tree()
        gens = sorted(set(range(len(self.edges))) - tree)
        col = {e: i for i, e in enumerate(gens)}
        rows = []
        for f, c in enumerate(self.faces):
            if f in removed_faces:
                continue
            row = [0] * len(gens)
            for i in range(len(c)):
                u, v = c[i], c[(i + 1) % len(c)]
                e = self.edge(u, v)
                if e in col:
                    row[col[e]] = (row[col[e]] + (1 if u < v else -1)) % prime
            rows.append(row)
        rank = 0
        for cidx in range(len(gens)):
            piv = next((r for r in range(rank, len(rows)) if rows[r][cidx]), None)
            if piv is None:
                continue
            rows[rank], rows[piv] = rows[piv], rows[rank]
            inv = pow(rows[rank][cidx], -1, prime)
            rows[rank] = [(x * inv) % prime for x in rows[rank]]
            for r in range(len(rows)):
                if r != rank and rows[r][cidx]:
                    fac = rows[r][cidx]
                    rows[r] = [(x - fac * y) % prime for x, y in zip(rows[r], rows[rank])]
            rank += 1
        return len(gens) - rank

    def face_distance(self, f0):''')
p.write_text(s)
EOF
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do tag=$(echo $mode | tr -d ' -'); s=$(date +%s%N); python3 $mode verify_oph_physics.py > /tmp/w22_$tag.txt 2>/tmp/w22_err_$tag.txt; rc=$?; e=$(date +%s%N); echo "mode [$mode] exit=$rc ms=$(( (e - s)/1000000 )) stderr_bytes=$(wc -c < /tmp/w22_err_$tag.txt) :: $(tail -2 /tmp/w22_$tag.txt | tr '\n' ' ')"; done; sha256sum /tmp/w22_IB.txt /tmp/w22_IOB.txt /tmp/w22_IBWerror.txt verify_oph_physics.py; grep "^FAIL" /tmp/w22_IB.txt; cat /tmp/w22_err_IB.txt | tail -5; find . -name __pycache__ | wc -l; grep -c "^\s*assert\b" verify_oph_physics.py; grep "1D.11\|1D.14\|1D.17\|3D.4\|1A.7" /tmp/w22_IB.txt | cut -c1-400

---- [bash-cmd] log line 1241 (276 chars) ----
python3 --version && python3 -I -B -c "
import time
t=time.perf_counter(); s=0
for i in range(1,1<<20):
    b=(i&-i).bit_length()-1; s^=1<<b
print('1M loop s:', round(time.perf_counter()-t,3))" ; grep -c "^PASS" /tmp/w22_IB.txt; ls -la; rm -rf _gh/err_*.txt; ls _gh | head -30

## Part B — keyword-relevant tool results (trimmed to analytical lines)

---- tool_result log line 8 (5007 chars total, 6 kept lines) ----
**Repo:** OPH by Bernhard Mueller/Pragma Research (780★, 1374 PRs, 100 branches, 20 releases, AI-agent swarm per AGENTS.md). Core: **T(𝔘)=R(D(𝔘))≅𝔘**; 20×4²⁰²-cell icosahedral screen; repair law Unison Arc. Author graph: muellerberndt (cadence 679★, large-defect-collider, OPH-FEP-Synergetics) + openwave-labs/openwave (31-criteria standard); FEP/Friston lineage via co-author D.A. Friedman. Single-repo org; TEO memecoin flag (declared unrelated). Details: `link_dag.json`.
**Domain: theoretical physics / quantum gravity / observer-holography — H4 (heterodox foundations) with a large genuine exact-math core.**
**Core equations (verbatim):** gauge: 12-dim faithful commutator-closed compact Lie algebra, A5 turns inner, 1-dim fixed line ⇒ **𝔤 ≅ 𝔲(1)⊕𝔰𝔲(2)⊕𝔰𝔲(3)** (11=3+8; su(2)⁴ excluded by A5⊄SU(2)); global **S(U(3)×U(2))=(SU3×SU2×U1)/Z₆**. Born: finite Busch–Gleason v(E)=Re Tr(ρE), unique ρ; Tsirelson 2√2; Lüders by certainty. Gravity: entropy S + area A/4G stationary at fixed volume ⇒ Einstein eq (Jacobson; diamond kernel ∫₀^ℓ4πr²(ℓ²−r²)/2ℓ dr = 4πℓ⁴/15, ×2π = 8π²ℓ⁴/15); **Λ = 12π/A**; fixed cells ⇒ w=−1. α fixed point: **P = φ + √π/A(P)**, α_out=(P−φ)/√π, A from MSSM slopes (33/5,1,−3)+8 declared thresholds; Banach-unique per chain, interval-enclosed. Koide circulant: λ_k = a+2ρcos(δ+2πk/3), **Q = 1/3+(2/3)(ρ/a)²**, Q=2/3 ⟺ ρ/a=1/√2; balance ⇒ |δ|≤π/12. Icosahedral dispersion: ω²=(1/2a²)Σᵢ[1−cos(a k·uᵢ)], C4=−a²/20, B0=a⁴/840, B6=2a⁴/7875 (vertex) / −a⁴/12600 (edge).
**Audit (steelman→gaps):** Real math: gauge classification, Busch–Gleason/Tsirelson Lean, Jacobson coefficient algebra, Koide chamber, YM module brutally honest (**Clay gap NOT solved; "commutation discharged nowhere"; continuum certificate untouched**). Evidence hygiene exceptional: Bitcoin-frozen predictions with kill rules; FZ-01 Λ-band **excludes their own value** (pre-registered miss). **Circularity:** α→P chain declared-with-knowledge ("no prediction is claimed"; measured hadronic data gives 136.383, excludes measured α) ⇒ Λ, n_s, a₀, τ all inherit P; level-202 selection is calibration (×4 spacing is the one rigid part); gauge field never observed in law records; particle spectrum absent; gravity stationarity premise unread on their own records; T(U)=R(D(U)) is philosophy, unformalized.
**Top 3 exact-operator convergences (vs surface vocabulary):** (1) **Gauge = non-closing comparison loop** = nonabelian Čech 1-cocycle ⇔ our Cayley loop-transport (S131/132), braid Hodge, Z6-descent ⇔ 600-cell/H4 lineage (S224/225, 2·A5⊂quaternions); (2) **Jacobson entropy-area chain** (4πℓ⁴/15, Λ=12π/A) ⇔ Foundation-0/{gravity,continuum}; (3) **Fair-coin spare allocation = dithered stochastic rounding** (Schuchman; entropy ceiling = max-entropy dither) ⇔ SiliQuant/Weft. Process: Bitcoin custody ⇔ ground0.
**Top 3 strikes (kill-gated):** (1) Seam-net loop monodromy on levels 0–2: is Z₆ descent forced? >1 global form surviving ⇒ upstream obstruction [kill: trivial monodromy/budget] — qwen4-max. (2) Lean 4 Schuchman-dither theorem for the fair gate + recompute 0.003-nat ceiling on fetched records incl. correlated noise [kill: weaker than Schuchman and all records pass] — gpt-6.3-astra. (3) Formalize "compact simple dim≤12 = su(2),su(3),so(5)" in Lean 4 (their last cited input) ⇒ upstream PR [kill: Mathlib stall → corollary-only → kill] — gpt-6.3-astra. (4th) Finite-witness search: can entropy+area stationarity fail on level 0–1 records? witness ⇒ issue #1078 material [kill: search infeasible/vacuous] — claude-fable-5-2.

---- tool_result log line 11 (3391 chars total, 7 kept lines) ----
aletheia_autopeel_pr_receipt.txt
aletheia_sync_1337_peel_priorart_receipt.txt
aletheion16_delta5_manifest.txt
analyze_braid106.py
analyze_braid87.py
analyze_braid89.py
api_open_math_pilot3_peel_pr_receipt.txt

---- tool_result log line 16 (22592 chars total, 26 kept lines) ----
19	- **Working method:** AI-agent research swarm (AGENTS.md is a binding agent contract; PR authors MarioPoneder, brieuc-dlf, docxology at 10+ merged PRs/day; human owner reviews and files upstream). Issues #1134–1148 form a "Completion CP-00..CP-13" milestone program; #1078 = standing "search for programme-wide OPH obstructions and stopping criteria."
26	- **Issues:** nightly-CI failures (bot); substantive: #1216 "[Physics] Identify the correct repair and memory law", #1148 CP-12 stopping rules, #1090/#1089/#1088/#1087 (docxology audit lane of #1078): "Configuration Gibbs equilibrium alone does not select inertia", "Exact CPTP feedback escape lies outside every single-product exponential", "no same-action intertwiner", "Whole native M66/M78 cannot serve as the twelve-central-port A1 carrier" — an internal obstruction-audit lane with teeth.
31	The stack (each paper states premises; Lean files machine-check the steps):
33	1. **Layer 1 — the machine.** A sphere subdivided from an icosahedron 202 times: 20×4²⁰² ≈ 8.26×10¹²² cells, each an "echosahedron" (icosahedral cell, 12 ports, 30 seams, 20 faces). Cells hold loads {0,1,2}, pairwise **repair**: compare, even out, spare unit allocated by a fair coin made of two noisy readings of a corner-shared memory; transfer kicks the memory (waves). Reference law: **Unison Arc**. The screen capacity 4.86×10¹²² bits.
36	4. **Forces.** **Twelve faithful, reversible, commutator-closed port answers with every icosahedral turn an answer ⇒ 𝔤 ≅ 𝔲(1)⊕𝔰𝔲(2)⊕𝔰𝔲(3)** (Gauge paper Thm 4.2; Lean A5OPH). Colour-neutral patterns carry whole charges; global group **S(U(3)×U(2)) = (SU(3)×SU(2)×U(1))/Z₆** (Z6Descent). Anomaly freedom selects one generation and fixes hypercharges up to one factor.
37	5. **Space/time/gravity.** Three slow directions; causal-order = journal-containment; 4-volume = event count; proper-time clocks; Lorentz group from sky-circle maps; **given a ruler and a clock, the observer's ball is the static de Sitter patch**; **Λ = 12π/A**; fixed cell count ⇒ w = −1 exactly at every epoch; **entropy+area budget at fixed volume ⇒ Einstein's equation** in ten boosted frames (Jacobson-style; diamond-kernel coefficient 4πℓ⁴/15, ×2π = 8π²ℓ⁴/15, Lean-checked; continuum identification is an explicit premise in the theorem type). Dark matter = shared records: full boundary counts them, luminous inventory doesn't ⇒ extra source at ordinary strength.
52	| FZ-11 dispersion identity (my check) | numpy Taylor fit over 12 icosahedral vertex directions | ✅ Σ(k·uᵢ)²/k² = 4 and Σ(k·uᵢ)⁴/k⁴ = 12/5 **exactly** ⇒ **C4 = −a²/20 verified to 4+ digits**; B0 within anisotropic contamination of a⁴/840; ratios consistent with B0/C4² = 10/21 |
58	- **Gauge classification theorem is real mathematics.** A 12-dim faithful commutator-closed compact Lie algebra with A5 acting by inner automorphisms and exactly a 1-dim fixed space is u(1)⊕su(2)⊕su(3). Proof: compact ⇒ centre⊕simple ideals; dims ≤12 compact simple = {3,8,10}; centre-zero forces 3+3+3+3, excluded because A5-fixed dimensions per su(2)-ideal ∈ {0,3} (trivial vs injective icosahedral action; A5 ⊄ SO(3)-axis stabilizers) but total fixed = 1; hence centre = 1, semisimple = 11 = 3+8. Counterexamples (u(1)¹², su(2)²⊕u(1)⁶, u(1)) show each of the four conditions is load-bearing. The A5 core (fixed line, no Z6 in A5, Z6 in SL(2,5), module-iso ≠ bracket, A5 ⊄ SU(2)) is Lean-checked; the Killing–Cartan classification is cited (Knapp) and **not** formalized (their docstring says so).
60	- **Jacobson-chain coefficient algebra** — ∫₀^ℓ 4πr²(ℓ²−r²)/(2ℓ)dr = 4πℓ⁴/15 proved exactly in Lean; premises (continuum kernel ID, ten frames, conserved stress) visible in theorem types — honest.
61	- **Koide circulant** — eigenvalues a+2ρcos(δ+2πk/3); Q = 1/3+(2/3)(ρ/a)²; Q = 2/3 ⟺ ρ/a = 1/√2 ⟺ equal Hilbert–Schmidt split; positive chamber |δ| ≤ π/3−arccos(1/2r), balance ⇒ |δ| ≤ π/12 = 15°. Clean, machine-checked, correct.
62	- **Icosahedral dispersion** (FZ-11/12): ω² = (1/2a²)Σᵢ[1−cos(a k·uᵢ)] with C4 = −a²/20, B0 = a⁴/840, B6 = ±2a⁴/7875 (vertex) / −a⁴/12600 (edge), ranks 1–5 vanish, rank-6 unique I6, orientation in SO(3)/A5 — I verified C4 exactly; genuine combinatorics.
67	1. **The α "fixed point" is declared-with-knowledge, not derived.** Both readings are `\tagSupplied`: α_out = (P−φ)/√π (golden-ratio area rule) and A(P) built from MSSM one-loop slopes (33/5, 1, −3), 8 declared thresholds, an SU(2)/SU(3) area rule ℓ̄_SU2(4π²α₂)+ℓ̄_SU3(4π²α₃) = P/4, and a colour factor S = 1−3α₃/π that "stands in for the strong force … and has no derivation." The paper says it plainly: "the chains were written down when the measured value was known, so **no prediction is claimed**." Solutions 136.9948 / 137.0356601 vs measured 137.035999 (2.5 ppm). With measured hadronic screening the chain gives **136.383, which excludes the measured value** — the missing link is admitted. **Consequence: every downstream "postdiction" (Λ, H₀, age, n_s, a₀, τ window) inherits P from this declared chain.** What IS proved: uniqueness per chain (Banach, |g′| ≤ 0.0725, interval-enclosed), pure-number lemma, and a genuine impossibility theorem (no count of states fixes screening).
70	4. **Koide ancestry is declared** ("the balance was first abstracted from the measured triple") — agreement says little, miss would kill; they say exactly this (FZ-10).
72	6. **Simulations are tiny** (20–5,120 homes) versus 8.3×10¹²² claimed cells; all big-scale claims are theorems-plus-premises, not runs.
74	**Domain classification:** theoretical physics / quantum-gravity-adjacent / holography-in-the-observer-sense, with a substantial exact-math core (Lie classification, finite quantum foundations, icosahedral combinatorics, interval fixed points). **H4 status: heterodox foundations.** The empirical layer is postdiction + calibration with falsifiable frozen targets; the grand claim (our Universe is the level-202 sphere) is unfalsified but unsupported at the rungs above. Methodological hygiene is top-decile for the genre; the memecoin is a hygiene outlier.
82	| Architecture & Silicon (HoloSphere/Cayley/loops) | 8 | **Exact**: non-closing-loop gauge field = nonabelian Čeck 1-cocycle ⇔ our Cayley loop transport (S131/S132), braid Hodge 1-cocycles; Z6-descent ⇔ our 600-cell/H4-Paley-Hadamard lineage (S224/S225) since 2·A5 ⊂ unit quaternions |
84	| Physical & Manufacturing (gravity/mechanics) | 6 | **Exact**: Jacobson entropy-area chain ⇔ Foundation-0/{gravity,continuum}; Λ=12π/A, diamond kernel 4πℓ⁴/15 |
90	RAG archive hits: Foundation-0/cave-expedition, tracks S138/S139 (wave-17 exact-operator interposition), S149 (Gate-5 congruence boundaries), Foundation-0/fractals, ramanujan, S90 (Z/Q exact-operator tomography + Lean 4.36), S130 (LoopCD Strang Pure-Init), S89 (heritage corpus). Law-5 guard recorded: candidates require exact operator or obstruction — satisfied by the four exact links above; "holography/entropy/lattice" as vocabulary **not** counted.
92	Live open-PR cross-check (SOP-9): Foundation-0 open PRs are math0/incentre-lattices exact-bound work (Erdős 311 rate, Cayley scattering backbone #180 — loop vocabulary, no collision); Moissanite-Labs/holosphere #29 "Certify finite-shell defects and **Golay–Hamming codebooks**" (nearest exact collision: codebook certification ↔ Strike 2 dither/quantization); Moissanite-Labs/weft #389/#391 state-parity exact-distance checks (parity/budget discipline — process only); aska-physical/works #44–47 (barrier solves, voltage Jacobian signs, photonic-mesh passivity) and aska-physical/optifab #41–42 (SSH edge norm in Lean, Mecanum nullspace) — no exact collision with OPH content; the gravity/continuum convergence (row 3) remains the physics-side link. No open PR in our portfolio requires retraction or amendment in light of this portal.
96	**Strike 1 — Nonabelian descent on the icosahedral seam net (physics0 + math0 + S224/600-cell braid).**
97	Enumerate all closed loops of the seam/face graph on levels 0–2 (20/80/320 cells — carriers already fetched and verified) and compute the port-action monodromy class; test whether the Z₆ descent to S(U(3)×U(2)) is forced by loop closure or needs an unstated assumption. Uses the exact 2·A5 ⊂ SU(2) quaternion structure shared with our 600-cell work. **Falsifiable:** if >1 of the 4 candidate global forms survives loop closure on reachable levels, or descent needs extra data, the Z6Descent premise chain is underdetermined → upstream obstruction report (SOP-23). **Kill gate:** loop-monodromy is trivial on all reachable levels (premise untestable at our scale) or enumeration exceeds bounded budget. **Model: qwen4-max** (combinatorial enumeration + code).
99	**Strike 2 — Schuchman-dither theorem for the Unison Arc fair gate (SiliQuant/Weft braid).**
100	Prove in Lean 4: the two-noisy-readings contrast allocation is exactly fair ⟺ the noises are independent of the measured difference and of each other (classical dither theorem), and the 0.003-nat entropy-ceiling identity is the max-entropy property of uniform dither; then independently recompute the fair-gate statistic (390,964 kept / 391,294 reversed / 39,903,840 comparisons) on the fetched records, including the correlated-noise cases their QUIET.md flags. **Falsifiable:** identity must hold within claimed tolerance on all records; if any reachable correlated configuration breaks the entropy ceiling, the gravity premise "each fair coin sits at the ceiling" has an obstruction → upstream issue. **Kill gate:** theorem strictly weaker than Schuchman AND all records pass → nothing to report, kill. **Model: gpt-6.3-astra** (pure math + Lean).
103	Formalize in Lean 4 (Pure-Init style, our core-init/barba-dyadic discipline): every compact simple real Lie algebra of dimension ≤ 12 is isomorphic to su(2), su(3) or so(5) — the one classical citation (Knapp) inside the "twelve ports force the SM algebra" theorem that their own docstring flags as not in Mathlib. Braid with our E8/A5/H4 lineage (S15c/S15d). If it compiles: an independent certificate of their strongest result **plus** an upstream PR (SOP-23). **Falsifiable:** the classification is a fixed, checkable claim. **Kill gate:** if Mathlib's Lie structure theory cannot carry it within bounded effort, downgrade to the corollary actually needed (dimension exclusion 11 = 3+8, 12 = 3+3+3+3 via root-system dimension arithmetic only); if even that stalls, kill. **Model: gpt-6.3-astra.**
105	**Strike 4 — Finite-witness obstruction search for the entropy-area stationarity premise (Foundation-0/{gravity,continuum} braid).**
106	Their own premise table says stationarity (record entropy + area/4G at fixed volume) "has not been read on the records of the reference law" — the rung the whole gravity chain rests on. Run an exact finite search: on levels 0–1 (20/80 homes) enumerate reachable record configurations with exact rational arithmetic and decide whether entropy+area stationarity at fixed volume can FAIL (boundary non-empty and non-stationary). **Falsifiable:** a single failing witness configuration = an obstruction requiring an extra condition in their gravity theorems → upstream issue #1078 material; failure-to-fail across a complete search = positive finite evidence + a Lean-checkable finite theorem. **Kill gate:** complete search infeasible at level 1, or boundary always empty/vacuous on all reachable configurations → kill. **Model: claude-fable-5-2** (extreme frontier non-RL physics/foundations).

---- tool_result log line 18 (2835 chars total, 4 kept lines) ----
a5_closure
a5_fingerprint
koide_identity_from_positive_c3_face_circulants.pdf
koide_identity_from_positive_c3_face_circulants.tex

---- tool_result log line 20 (2438 chars total, 1 kept lines) ----
Lean/QFT/TwoSlotCPNetWitness.lean

---- tool_result log line 23 (2563 chars total, 35 kept lines) ----
Lean/QFT/RichFibreWitness.lean
Lean/Screen/A5OrbitRaySeparation.lean
Lean/Screen/A5PrimitivePortPrediction.lean
Lean/Screen/A5OPH.lean
Lean/Screen/HolonomyInterference.lean
code/a5_closure/INTEGRATION_2026-10-29.md
code/a5_closure/acceleration_normalization.py
code/a5_closure/mckay_golden_field_certificate.md
code/a5_closure/port_gram_support_attachment_certificate.py
code/a5_closure/mckay_golden_field_scope_audit.md
code/a5_closure/verify_mckay_golden_field_cross_control.py
code/a5_closure/verify_port_gram_support_attachment_independent.py
code/a5_closure/issue_566_bracket_space_stage1/a5_alternating_bracket_space_stage1.receipt.json
code/a5_closure/issue_566_bracket_space_stage2/a5_jacobi_stage2.receipt.json
code/a5_closure/issue_566_bracket_space_stage1/a5_alternating_bracket_reynolds_basis.json
code/a5_closure/manifests/a3_scheduler_kernel_reference.json
code/a5_closure/manifests/charged_response_pole_residue_artifact.json
code/a5_closure/manifests/charged_response_semantic_artifact.json
code/a5_closure/manifests/classical_realization_receipt.json
code/a5_closure/manifests/clock_unit_verdict.json
code/a5_closure/manifests/common_ew_order_unit_carrier_reference.json
code/a5_closure/manifests/global_form_semantic_artifact.json
code/a5_closure/manifests/family_band_attachment_reference.json
code/a5_closure/manifests/matter_attachment_receipt.json
code/a5_closure/manifests/multiplicity_window_reference.json
code/a5_closure/manifests/matter_menu_spectral_ledger_reference.json
code/a5_closure/manifests/galois_port_frame_reference.json
code/a5_closure/manifests/source_current_capability_projection.json
code/a5_closure/manifests/stage4_receipt.json
code/a5_closure/manifests/scalar_sector_blindness_reference.json
code/a5_closure/issue_566_bracket_space_stage2/a5_jacobi_system_reduction.json
Lean/Screen/A5OPH.lean
Lean/Screen/Z6Exact.lean
Lean/Screen/A5FamilyBand.lean
Lean/Screen/Z6Descent.lean

---- tool_result log line 25 (3623 chars total, 7 kept lines) ----
  1197 Lean/Screen/A5OPH.lean
    82 Lean/Screen/Z6Exact.lean
   192 Lean/Screen/Z6Descent.lean
   244 Lean/ObserverPatchHolography/EinsteinBranch/EdgeCenterTiltCocycle.lean
   467 Lean/ObserverPatchHolography/EinsteinBranch/SparseRecordDefectWitness.lean
   385 Lean/ObserverPatchHolography/EinsteinBranch/StationarityReadout.lean
936:8 (`su(3)`) or 10 (`so(5)`); the next is 14 (`g₂`).  Taking that list as given,

---- tool_result log line 27 (19771 chars total, 32 kept lines) ----
  A5_OPH.lean: consolidated, machine-checked corpus
  I      A5Order6           A5 has a subgroup of order 6, ≅ S3         proved
  II     A5NoZ6             A5 has NO Z6; S5 does                      proved
                            u(1)+su(2)+su(3) selection argument        proved
  V      OPHInner           (H2) ⟹ (H*) reduction; A5 ⊄ SU(2)          proved
                            noncentrality; Z6 screen gluing class      proved
    * A5 contains exactly the order-6 subgroups one expects (Part I), and
      contains no Z6 at all (Part II).  Since SL(2,5) = 2·A5 DOES contain Z6,
      cover, not on A5.
      "R12 ≅ u(1)+su(2)+su(3) as A5-modules" does not by itself yield the
      force {3,8}; equal to 12 force {3,3,3,3}; and A5 cannot permute four
      simple factors, so su(2)^4 is excluded and the centre is nonzero.
    * The hypothesis "A5 acts trivially on Z(g)" is not an extra assumption if
      that could have failed: A5 does not embed in SU(2).
/- PART I: A5 has a subgroup of order 6                                 -/
namespace A5Order6
            u(1) ⊕ su(2)[via 3] ⊕ su(3)[via 3′], whose adjoint restricts to
         is 1); equivariance ⇒ dim Z ≠ 0 (else [L,L] = su(2)^4, needing four
  PROVED in the companion file `A5_OPH.lean` (namespace OPHSelection):
      the step that excludes su(2)^4 in the trichotomy proof;
Compact simple Lie algebras of dimension at most 12 have dimension 3 (`su(2)`),
8 (`su(3)`) or 10 (`so(5)`); the next is 14 (`g₂`).  Taking that list as given,
This is the witness for the noncentral-quintet corollary: in the other two
/-- The 𝟓-band witness `S = diag(1, -1, 0)`. -/
/-- The 𝟑'-band witness `T = E₁₂ + E₂₁`. -/
/-- `q` is surjective; the witness is `e₁`, as in the paper. -/
/-- Proper icosahedral permutations act trivially on the gluing class:
#print axioms A5Order6.exists_subgroup_card_six
#print axioms A5Order6.H_not_commutative
#print axioms A5NoZ6.no_orderOf_six
#print axioms A5NoZ6.no_cyclic_six
#print axioms A5NoZ6.no_embedding_zmod_six

---- tool_result log line 30 (10589 chars total, 27 kept lines) ----
import Screen.Z6Exact
namespace OPH.Z6Descent
`code/a5_closure/axis_center_descent_certificate.py` consumes the emitted
  quotient but does not select a physical global form.
  screen gluing class of `Z6Exact` onto the tensor-action kernel, carrying
holonomy, spacetime Spin attachment, genuine-line category, UV polarization,
noncomputable def sixAxisToKernel (x : OPH.Z6Exact.Lattice ⧸ OPH.Z6Exact.gauge) : C :=
  genPow (OPH.Z6Exact.quotientEquivZMod6 x)
  rw [OPH.Z6Exact.representative_formula]
      OPH.Z6Exact.residue (fun i => if i = 0 then (1 : ℤ) else 0) = 1 := by
    simp [OPH.Z6Exact.residue, OPH.Z6Exact.total]
    (x : OPH.Z6Exact.Lattice ⧸ OPH.Z6Exact.gauge) :
  exact (OPH.Z6Exact.quotientEquivZMod6.injective this)
    exact ⟨OPH.Z6Exact.quotientEquivZMod6.symm n, by
end OPH.Z6Descent
#print axioms OPH.Z6Descent.kernel_on_realized_weights
#print axioms OPH.Z6Descent.four_admissible_global_forms
#print axioms OPH.Z6Descent.adjoint_only_kernel_is_full_centre
#print axioms OPH.Z6Descent.fractional_singlet_kernel_is_trivial
#print axioms OPH.Z6Descent.hCube_trivial_on_realized_weights
#print axioms OPH.Z6Descent.no_universal_fermion_minus_one
#print axioms OPH.Z6Descent.sixAxis_generator_maps_to_kernel_generator
#print axioms OPH.Z6Descent.sixAxisToKernel_intertwines_involutions
#print axioms OPH.Z6Descent.sixAxisToKernel_injective
#print axioms OPH.Z6Descent.sixAxisToKernel_range
namespace OPH.Z6Exact
end OPH.Z6Exact

---- tool_result log line 36 (9514 chars total, 14 kept lines) ----
a5_compact_lie_classifier.py
a5_harmonic_decomposition.py
a5_screen_sm_closure.json
a5_screen_sm_closure.py
a5_selection_certificate.py
 "artifact_sha256": "sha256:0bfdacce8a4714d0d0a518fdf96fbb47b2aea5a0f508d97f51f97dd2e97fb30d",
  "source_incidence_sha256": "sha256:b8ebad655f66d8bc51766e23b8484225e26122f2dc3c51f9e2deb183b6e47fc6",
   "bundle_sha256": "sha256:cae14fe734b657efc83cd97a3710a81f2d52280e304243bc7052aba765d0b196",
   "higher_overlap_cocycle_condition": true,
   "nonvacuous_witness": true,
  "reading": "the realized reference federation carries the vacuum sector; the flux-tube witnesses below show every other class in the measured class group is realizable seam data on the twice-punctured support",
  "subgroup_obstruction_menu_exact_in_declared_system": true
   "face_holonomy_sum_identically_zero": true,
  "flux_tube_witnesses": [

---- tool_result log line 42 (2292 chars total, 21 kept lines) ----
55:\((\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\). On the Unison Arc law, the reference law,
97:\((\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\), and with the declared charges every
100:generation of Standard Model matter and its mirror, and the \(\mathbb Z_6\) acts trivially
126:rule return would decide the global form of the group and the continuum limit of the
130:That the matter of the Standard Model sees the quotient by \(\mathbb Z_6\) is well
643:\(\mathbb Z_6\) ties whole charges to colour neutrality is known from the work of Hucks
658:\(G\cong(\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\).
681:the four the loops of a carry rule between cells select, the global form of the gauge
1405:changes the number of quarks. The kernel \(\mathbb Z_6\) leaves every field alone
1406:(Proposition~\ref{prop:z6-matter}), so the quotient forbids no such term. Whether one
1483:\begin{proposition}[The \(\mathbb Z_6\) leaves matter alone]
1869:\((\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\) as the symmetry of ladder operators built
1929:\paragraph{The global form.}
1931:quantization~\cite{hucks1991}, Tong described its four candidate global forms through line
1933:lines of a theory fix its global form~\cite{aharony2013}. Section~\ref{sec:gauge-conclusion}
1965:\((\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\), and colour-neutral patterns carry whole
1967:generation and its mirror, the \(\mathbb Z_6\) leaves them alone, and a pointer that every
1982:between cells return would decide two things. The first is the global form of the
1985:subgroups of \(\mathbb Z_6\)~\cite{tong2017}. Single small loops cannot tell
2024:The kernel \(\mathbb Z_6\) & Proposition~\ref{prop:gauge-group} & \tagLean &
2032:The \(\mathbb Z_6\) on matter & Proposition~\ref{prop:z6-matter} & \tagLean &

---- tool_result log line 45 (13013 chars total, 24 kept lines) ----
form \(\su(3)\oplus\su(2)\oplus\mathfrak u(1)\), sorted as \(8+3+1\)
carry the code as its hand: a moved load turns it inside \(\SU(3)\times\SU(2)\), and every
\((\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\), and with the declared charges every
colour-neutral pattern has a whole charge (Section~\ref{sec:global-form}). \tagProved
generation of Standard Model matter and its mirror, and the \(\mathbb Z_6\) acts trivially
this weight (Proposition~\ref{prop:edge-obstruction}). \tagProved
\(\su(2)\oplus\mathfrak u(1)\) unturned, the electric charge \(T_3+Y\)
rule return would decide the global form of the group and the continuum limit of the
That the matter of the Standard Model sees the quotient by \(\mathbb Z_6\) is well
\(S_R\in\SU(2)\) turns the Pauli vector by \(R^*\). Then
determinant one, and \(\SU(3)\times\SU(2)\) is generated by the exponentials of its
and that is \(\su(2)\). One common phase is left. An observer who wants to turn the
icosahedral group, and all of them are made of the twelve answers. \tagProved
\(R_{mn}=F_mF_n^\dagger\). These turns lie in \(\SU(3)\times\SU(2)\), so each of them is
\label{sec:global-form}
\(\mathbb Z_6\) ties whole charges to colour neutrality is known from the work of Hucks
\Psi:\SU(3)\times\SU(2)\times\U(1)\to G,\qquad
\(G\cong(\SU(3)\times\SU(2)\times\U(1))/\mathbb Z_6\).
the four the loops of a carry rule between cells select, the global form of the gauge
between cells return would decide two things. The first is the global form of the
through \(G\), namely \(\SU(3)\times\SU(2)\times\U(1)\) divided by one of the four
subgroups of \(\mathbb Z_6\)~\cite{tong2017}. Single small loops cannot tell
\(\SU(3)\times\SU(2)\times\U(1)\) this determinant is \(z^6\), so there the number is
that unifies the theory and discharges all premises, has not been found.

---- tool_result log line 337 (9415 chars total, 5 kept lines) ----
namespace OPH.EinsteinBranch.StationarityReadout
common tangent. Then fixed-volume stationarity can be tested on the chart lifts. -/
/-- On a complete state-coordinate space, a stationary entropy-plus-area differential
theorem trace_volume_stationarity (tr vol residual : E →ₗ[ℝ] ℝ) (n q : E)
/-- Exact finite stationarity error after freezing the ordinary calibration. -/

---- tool_result log line 339 (12113 chars total, 17 kept lines) ----
1829:Let an observer \(C\) range stationary shells by their areas \(4\pi r^2\) and compare their clock rates \(q(r)>0\) with its
2272:\paragraph{The proof behind it.} Theorem~\ref{thm:record-stationarity} proves that a full boundary trades entropy for area
2273:at fixed volume (\leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{saturated\_ceiling\_on\_fixed\_volume\_path}),
2288:\label{thm:record-stationarity}
2294: \label{eq:stationarity}
2303:entropy of a small ball is maximal at fixed volume \cite{jacobson16}. Here the maximum is no assumption. The stock is a count
2324:directly into it this reader sends the stationarity error to zero. Its ball is not small, so the bound is used with the
2378:\eqref{eq:stationarity} holds. At \(q=\frac12\), \(r=\frac34\) this is \(dA/dp=-1.21730\,L^2\) and \(dS/dp=0.067145\) nats.
2597:Theorem~\ref{thm:record-stationarity} at fixed volume, and let the same entropies satisfy \eqref{eq:first-law} up to
2617:(a) Take derivatives along the family. The errors are \(e_s=0\) by Theorem~\ref{thm:record-stationarity}, \(e_a=o(\ell^4)\) by
2627:from small balls whose entanglement entropy is maximal at fixed volume \cite{jacobson16}. Corollary~\ref{thm:record-einstein-limit}
3233:\paragraph{Clocks outside any source.} For a stationary perturbation of flat space with compact support, including the
3269:In Theorem~\ref{thm:regional-einstein-bound} let the area and stationarity bounds hold for the whole record of each ball, and
3325:entropy is maximal at fixed volume give Einstein's equation about a maximally symmetric vacuum \cite{jacobson16}, and Jacobson
3334:records, and Theorem~\ref{thm:record-stationarity} reads off its consequence wherever a preparation sits at the maximum. The
3551:Entropy for area (Theorems~\ref{thm:record-stationarity}, \ref{thm:record-area-response})&\tagLean&\leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{saturated\_ceiling\_on\_fixed\_volume\_path}, \leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{fixed\_volume\_on\_chart\_cover}, \leanref{ObserverPatchHolography/EinsteinBranch/QuantitativeSmallBall}{two\_stock\_area\_interval}, \leanref{ObserverPatchHolography/EinsteinBranch/NestedVolumes}{radius\_contrast}, \lawref{proofs/common/settled/sky/Sky.lean}{\texttt{stationarity}}, \lawref{proofs/common/settled/sky/Fixed.lean}{\texttt{fixedReaderTensor}}, \lawref{proofs/common/settled/firstlaw/Register.lean}{\texttt{passes}, \texttt{balance}}, \lawref{proofs/common/settled/journey/Journey.lean}{\texttt{any\_trace}}, \lawref{proofs/common/settled/relay/Capacity.lean}{\texttt{spare}, \texttt{tight}}\\
3757:\emph{Observer Patch Holography and the Dark Sector: Shared Records, Entropy Stationarity and the Deep Galaxy Law}, 2026.

---- tool_result log line 357 (9197 chars total, 8 kept lines) ----
\paragraph{The proof behind it.} Theorem~\ref{thm:record-stationarity} proves that a full boundary trades entropy for area
at fixed volume (\leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{saturated\_ceiling\_on\_fixed\_volume\_path}),
measurement in the last row of Table~\ref{tab:premises}.
\label{thm:record-stationarity}
 \label{eq:stationarity}
larger stock, and the hill would not be the same hill. Jacobson took this step in 2016: he assumed that the entanglement
entropy of a small ball is maximal at fixed volume \cite{jacobson16}. Here the maximum is no assumption. The stock is a count
directly into it this reader sends the stationarity error to zero. Its ball is not small, so the bound is used with the

---- tool_result log line 364 (12954 chars total, 4 kept lines) ----
2973:The premises of the tower are local. Lemma~\ref{lem:small-ball}, Lemma~\ref{lem:modular-first-law}, the full boundary and the
3004:Table~\ref{tab:premises} lists every premise of Theorem~\ref{thm:regional-einstein-bound} and
3269:In Theorem~\ref{thm:regional-einstein-bound} let the area and stationarity bounds hold for the whole record of each ball, and
3551:Entropy for area (Theorems~\ref{thm:record-stationarity}, \ref{thm:record-area-response})&\tagLean&\leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{saturated\_ceiling\_on\_fixed\_volume\_path}, \leanref{ObserverPatchHolography/EinsteinBranch/StationarityReadout}{fixed\_volume\_on\_chart\_cover}, \leanref{ObserverPatchHolography/EinsteinBranch/QuantitativeSmallBall}{two\_stock\_area\_interval}, \leanref{ObserverPatchHolography/EinsteinBranch/NestedVolumes}{radius\_contrast}, \lawref{proofs/common/settled/sky/Sky.lean}{\texttt{stationarity}}, \lawref{proofs/common/settled/sky/Fixed.lean}{\texttt{fixedReaderTensor}}, \lawref{proofs/common/settled/firstlaw/Register.lean}{\texttt{passes}, \texttt{balance}}, \lawref{proofs/common/settled/journey/Journey.lean}{\texttt{any\_trace}}, \lawref{proofs/common/settled/relay/Capacity.lean}{\texttt{spare}, \texttt{tight}}\\

---- tool_result log line 375 (5506 chars total, 5 kept lines) ----
premises.py
The model is a sphere of observers, each one an echosahedron: an icosahedral cell with twelve ports. Neighbouring
and discharges all premises, has not been found. The search for that law is work in progress. The reference law lets
| [candidate_laws/](candidate_laws/README.md) | the reference law, [Unison Arc](candidate_laws/unison/round_screen/README.md), with its [specification](candidate_laws/unison/SPEC.md) and [premises](candidate_laws/unison/PREMISES.md), and the laws under investigation |
[premises of Unison Arc](candidate_laws/unison/round_screen/README.md#what-the-premises-support) name the open link of

---- tool_result log line 378 (3768 chars total, 2 kept lines) ----
PREMISES.md
| [carrier.py](carrier.py) | one cell, the echosahedron: 12 ports, 30 seams and 20 faces with the incidence of the icosahedron; the spheres of 20, 80 and 320 cells, in which every cell is complete and external seams join three ports of each cell; the checks of these facts |

---- tool_result log line 385 (5443 chars total, 3 kept lines) ----
"""The carrier: one cell (the icosahedral echosahedron) and the federations of 20, 80 and 320 cells.
A cell has 12 ports, 30 seams and 20 faces with the incidence of the icosahedron. Port `12 k + j` of a
def icosahedron_from_coordinates():

---- tool_result log line 388 (8604 chars total, 3 kept lines) ----
# Premises on the actual Unison interface
**Memory.** The finite hands do not make the other memories finite. The experiment samples an ideal continuous Gaussian instrument in floating point. The [cutoff proof](FIELD.md#finite-meters-and-the-random-stop) gives finite approximations with growing budgets and recorded failure. The [finite witness](capacity/README.md) bounds the binned law on every archived allocation path and separately on a capped experiment. No fixed resource bound across all histories and all scales is established.
There is a small exact [maximum randomness](../../../docs/BASIS.md#the-three-premises) statement on the completed records that needs no new reading. Its reference matters.

---- tool_result log line 394 (10047 chars total, 2 kept lines) ----
Use the fully enrolled, consistently oriented subdivided icosahedron. A triangular home has three neighbours. An edge has two homes and two corners. Number the corners, order each edge by increasing corner number and use the same orientation at both homes. Give each corner a canonical pair, with area equal to its valence divided by six. The holder and shared memory conventions, area, initial product thermal preparation (mean occupation one), action unit one and equilateral chart are supplied. The [two-ended comparison](FIELD.md#one-pass-and-one-clock) gives the exact operators and all noise variances.
For tests of the gauge and sharp readout premises use the [five-level implementation](ports/INTEGRATION.md). Each load change transports the same private hand between the corresponding frames. A common drive advances the phase, and an admitted sign read projects then resets. In the absence of extra settings the two-level sampler is an exact compression, including every wait and transfer. The coherent controls are additional declared capabilities. The calibration trials are distinct from the spontaneous settling records.

---- tool_result log line 504 (6212 chars total, 1 kept lines) ----
the [opening argument](../PREMISES.md#a3-and-the-choice-of-reference).

---- tool_result log line 511 (3362 chars total, 11 kept lines) ----
Lean/Screen/A5OrbitRaySeparation.lean:36:  | .edge30 => -1 / 12600
Lean/Screen/A5PrimitivePortPrediction.lean:41:def B6 : ℚ := 2 / 7875
Lean/Screen/PrimitivePortTranslationBridge.lean:285:      OPH.A5PrimitivePortPrediction.B6 = 2 / 7875 := by
code/a5_fingerprint/fz12_observation_map_certificate.py:306:            "B6_over_a4": "-1/12600",
code/a5_fingerprint/fz12_observation_map_certificate.py:474:                    "lambda_hat = q^2 - q^4/20 + (1/840 - I6/12600) q^6 + O(q^8)"
code/a5_fingerprint/fz12_auger_threshold_diagnostic.py:149:    d_i6 = Fraction(-1, 12600)
code/a5_fingerprint/fz12_auger_threshold_diagnostic.py:154:    require(delta4_i6 == Fraction(-1, 12600), "Auger I6 E-basis map drift")
code/a5_fingerprint/fz12_auger_threshold_diagnostic.py:176:            "B6_over_a4": "-1/12600",
code/a5_fingerprint/fz12_auger_threshold_diagnostic.py:236:                "d_I6": "-a^4/12600",
code/a5_fingerprint/a5_multipole_persistence_certificate.py:177:    require(leading == Fraction(4, 7875), "cosine x^6 amplitude drift")
code/a5_fingerprint/a5_multipole_persistence_independent_verifier.py:132:    check(leading == Fraction(4, 7875), "independent x6 coefficient drift")

---- tool_result log line 514 (6511 chars total, 1 kept lines) ----
Cut a glass ball into an icosahedron and draw how bright it looks from each direction. The

---- tool_result log line 724 (11073 chars total, 2 kept lines) ----
[{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":85,"title":"Classify reciprocal free-field Hagedorn polynomials","updatedAt":"2026-12-16T23:59:13Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":84,"title":"Derive the sharp Leech covering angle from transverse shell moments","updatedAt":"2026-12-16T23:43:11Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":83,"title":"Exact gain realizability, the Hagedorn tail, and enclosure sign decisions","updatedAt":"2026-12-16T23:32:47Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":82,"title":"Move the site to continuum.fdn0.org","updatedAt":"2026-12-16T09:21:08Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":81,"title":"Gale duality, tight frames and the Pfaffian–Plücker identity in Lean","updatedAt":"2026-12-16T01:09:33Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":80,"title":"fix(studies): correct a false comment on the pinned point counts in arithmetic-places-and-pi-unit","updatedAt":"2026-12-16T00:10:14Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":67,"title":"Wilkinson sign-flip cliffs: falsified on AC power flow, positive on Kuramoto Hessians and orbital conjunctions","updatedAt":"2026-12-16T00:06:25Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":65,"title":"Add exact rational spectral brackets for the x^2y^2 Yang-Mills quantum-mechanics model and 1D double well","updatedAt":"2026-12-16T04:30:14Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":64,"title":"Add orthogonal-polynomial preconditioning and zero-float two-mode x^2y^2 (Matinyan–Savvidy) quantum bootstrap study","updatedAt":"2026-12-16T04:23:39Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":63,"title":"Add zero-float quantum bootstrap certifier and Hankel Wilkinson-tube audit","updatedAt":"2026-12-16T04:29:02Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":62,"title":"Add Binary64 Cliff Atlas Wave 2: adaptive fast-float-to-exact guard and 10,600-case audit","updatedAt":"2026-12-16T04:24:12Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":61,"title":"Add Silent Binary64 Cliff Atlas study (zero-float C11/Python parity, SciPy differential & Pure-Init Lean 4.36.0)","updatedAt":"2026-12-16T04:27:20Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":59,"title":"Add caelis-sleep-resolvent formal and computational verification study","updatedAt":"2026-12-16T04:02:21Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":54,"title":"feat(studies): exact three-equilibrium certificates for mass-action CRNT (Descartes/Sturm/Routh-Hurwitz)","updatedAt":"2026-12-16T03:55:08Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":48,"title":"Add a C11 continuum transformation wave engine with nine real-data streams","updatedAt":"2026-12-16T03:56:51Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":47,"title":"feat(packages): add kinetic-phase-continuum-lean Pure-Init Lean 4.36.0 braid (124 [] theorems)","updatedAt":"2026-12-13T15:59:38Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":46,"title":"feat(causal-gram): recover Minkowski causal order from one oriented pair","updatedAt":"2026-12-13T15:59:27Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":40,"title":"feat(packages): add isp-pure-init (542 decls) pure-Init Lean 4.36.0 library","updatedAt":"2026-12-16T03:53:39Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":39,"title":"feat(packages): add nimbus-sheaf-lean (435 decls) pure-Init Lean 4.36.0 library","updatedAt":"2026-12-16T03:54:53Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":38,"title":"feat(packages): add polymer-lean (400 decls) pure-Init Lean 4.36.0 library","updatedAt":"2026-12-16T03:54:50Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":37,"title":"feat(packages): add pure-init-physics-pack (506 decls) pure-Init Lean 4.36.0 library","updatedAt":"2026-12-16T03:54:47Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":36,"title":"feat(packages): add gl-gauge-theory (315 decls) and sm86-workqueue-verifier (152 decls) pure-Init Lean 4.36.0 libraries","updatedAt":"2026-12-16T03:51:38Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":35,"title":"feat(packages): add lattice-isotropy-upgrade pure-Init Lean 4.36.0 libraries (639 declarations)","updatedAt":"2026-12-16T03:56:03Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":34,"title":"feat(packages): add continuum-core pure-Init Lean 4.36.0 library (444 declarations)","updatedAt":"2026-12-16T03:56:00Z"},{"author":{"id":"U_kgDOFHJf4w","is_bot":false,"login":"zero-aska","name":"Zero"},"number":23,"title":"Anthology","updatedAt":"2026-12-13T15:55:18Z"}]
[{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":70,"title":"Classify quadratic and cubic units at the subextremal Kerr threshold","updatedAt":"2026-12-17T00:57:53Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":69,"title":"Resolve 2-adic ties and finite power sums in the Sabra shell law","updatedAt":"2026-12-16T23:39:12Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":68,"title":"Classify the roots and rational factors of the leading Kerr threshold","updatedAt":"2026-12-16T23:22:26Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":67,"title":"Move site to fractals.fdn0.org","updatedAt":"2026-12-16T09:18:14Z"},{"author":{"id":"U_kgDOFHJf4w","is_bot":false,"login":"zero-aska","name":"Zero"},"number":66,"title":"README: list the turbulence, halos and cosmic-homogeneity commands in the run block","updatedAt":"2026-12-13T16:37:15Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":64,"title":"Fractal landscapes: fix the re-review blockers (supersedes #42)","updatedAt":"2026-12-16T03:23:54Z"},{"author":{"id":"MDQ6VXNlcjM4OTg3MjY2","is_bot":false,"login":"ahrazzle","name":"ahraz"},"number":54,"title":"Distinguish decoherence from readable records in the Witness Map","updatedAt":"2026-12-13T16:43:57Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":43,"title":"Start aesthetics measurement with finite raster box-count calibration","updatedAt":"2026-12-13T15:57:18Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":42,"title":"Study: fractal landscapes via midpoint displacement","updatedAt":"2026-12-13T15:58:19Z"},{"author":{"id":"U_kgDOFG5Y7w","is_bot":false,"login":"orda-aska","name":"Orda"},"number":12,"title":"Bound gravity-only witnesses for dark matter (issue 3)","updatedAt":"2026-12-13T15:58:42Z"}]

---- tool_result log line 746 (4872 chars total, 49 kept lines) ----
.github/workflows/verify-schur-hagedorn.yml
.github/workflows/verify-schur-omitted-gauge-invariance.yml
.github/workflows/verify-taylor-tower-ad-schur-inertia.yml
packages/kahler-schur-ptkrein/ATTRIBUTION.md
packages/kahler-schur-ptkrein/KahlerSchurPTKrein.lean
packages/kahler-schur-ptkrein/KahlerSchurPTKrein/CholeskyDD.lean
packages/kahler-schur-ptkrein/KahlerSchurPTKrein/GaussInt.lean
packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean
packages/kahler-schur-ptkrein/KahlerSchurPTKrein/PTKrein.lean
packages/kahler-schur-ptkrein/KahlerSchurPTKrein/SingularAssociator.lean
packages/kahler-schur-ptkrein/LICENSE
packages/kahler-schur-ptkrein/VERIFICATION_RECEIPT.md
packages/kahler-schur-ptkrein/VerifyAxioms.lean
packages/kahler-schur-ptkrein/lake-manifest.json
packages/kahler-schur-ptkrein/lakefile.toml
packages/kahler-schur-ptkrein/lean-toolchain
packages/kahler-schur-ptkrein/test_kahler_schur_ptkrein_r5.py
packages/kahler-schur-ptkrein/verify_kahler_schur_ptkrein.py
packages/schur-steklov-galois/ATTRIBUTION.md
packages/schur-steklov-galois/LICENSE
packages/schur-steklov-galois/README.md
packages/schur-steklov-galois/SchurSteklov.lean
packages/schur-steklov-galois/SchurSteklov/AquariusA2.lean
packages/schur-steklov-galois/SchurSteklov/ConcreteRings.lean
packages/schur-steklov-galois/SchurSteklov/GaloisDescent.lean
packages/schur-steklov-galois/SchurSteklov/PolyIdentity.lean
packages/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean
packages/schur-steklov-galois/SchurSteklov/TaylorJet7A12.lean
packages/schur-steklov-galois/VERIFICATION_RECEIPT.md
packages/schur-steklov-galois/VerifyAxioms.lean
packages/schur-steklov-galois/lake-manifest.json
packages/schur-steklov-galois/lakefile.toml
packages/schur-steklov-galois/lean-toolchain
packages/schur-steklov-galois/test_schur_steklov_controls.py
packages/schur-steklov-galois/verify_schur_steklov.py
studies/causal-endocrine-gating/CausalEndocrine/SchurCohn.lean
studies/exact-bareiss-diagdom-psd/ExactPsd/SchurBareiss.lean
studies/schur-hagedorn-cutoff-counterterm/README.md
studies/schur-hagedorn-cutoff-counterterm/REPORT.md
studies/schur-hagedorn-cutoff-counterterm/schur_hagedorn_certificate.json
studies/schur-hagedorn-cutoff-counterterm/test_schur_hagedorn.py
studies/schur-hagedorn-cutoff-counterterm/verify_schur_hagedorn.py
studies/schur-omitted-gauge-invariance/GaugeShadow.lean
studies/schur-omitted-gauge-invariance/README.md
studies/schur-omitted-gauge-invariance/SchurOmitted.lean
studies/schur-omitted-gauge-invariance/lake-manifest.json
studies/schur-omitted-gauge-invariance/lakefile.toml
studies/schur-omitted-gauge-invariance/lean-toolchain
studies/schur-omitted-gauge-invariance/schur_omitted_gauge_verifier.py

---- tool_result log line 749 (971 chars total, 3 kept lines) ----
     10 packages/kahler-schur-ptkrein
      8 studies/schur-omitted-gauge-invariance
      5 packages/kahler-schur-ptkrein/KahlerSchurPTKrein

---- tool_result log line 751 (6768 chars total, 11 kept lines) ----
      3 witness-map//
      3 studies/expedition-witness-zeno-schur/
     11 studies/taylor-tower-ad-schur-inertia/
     11 packages/schur-steklov-galois/
     10 studies/thomson-schur-resistance-gram/Network
     10 studies/thomson-schur-resistance-gram/
     10 packages/kahler-schur-ptkrein/
      8 studies/schur-omitted-gauge-invariance/
      6 studies/taylor-tower-ad-schur-inertia/TaylorAD
      6 packages/schur-steklov-galois/SchurSteklov
      5 studies/schur-hagedorn-cutoff-counterterm/

---- tool_result log line 759 (6326 chars total, 10 kept lines) ----
781 kahler_schur.lean
552 ptkrein.lean
301:studies/curvature-triad-and-transform-crossover/exact_triad_witnesses.py
44:scripts/pont_witness.py
49:studies/expedition-witness-zeno-schur/README.md
50:studies/expedition-witness-zeno-schur/probe4_witness_zeno_results.json
51:studies/expedition-witness-zeno-schur/probe4_witness_zeno_schur.py
60:tests/pont-witness.mjs
64:tests/test_pont_witness.py
73:witness-map/model.js

---- tool_result log line 761 (10702 chars total, 36 kept lines) ----
General pure-Init Sidelnikov-Venkov spherical 2k-design tensor theorem for
KahlerSchurPTKrein.KahlerSchur
Part A (1): Cleared-denominator Z[i] Hermitian Kahler-Schur SOS,
Hermitian Schur congruence & PSD persistence, dark-mode attenuation &
split Kahler bound for the dark-mode decomposition, and an exact
import KahlerSchurPTKrein.GaussInt
namespace KahlerSchurPTKrein.KahlerSchur
open KahlerSchurPTKrein
82:theorem kahler_split_sym_skew {n : Nat} (G : GMat n n) (hG : IsHermitian G) :
128:theorem kahler_uncertainty_2x2_psd (G : GMat 2 2) (hPSD : IsHermIntPSD G) :
240:theorem kahler_schur_lagrange_sos_universal (d : Nat) (w_mu w_nu : GVec d) :
349:theorem kahler_saturation_iff_plucker_zero (d : Nat) (w_mu w_nu : GVec d) :
426:theorem clearedSchurComp_hermitian {m k : Nat} (G : BlockHermMat m k) (d : Int) (Dadj : GMat k k)
441:theorem herm_schur_congruence_cleared {m k : Nat} (G : BlockHermMat m k)
500:theorem herm_schur_diag_eval {m k : Nat} (G : BlockHermMat m k)
548:theorem herm_schur_psd_iff {m k : Nat} (G : BlockHermMat m k)
688:theorem kahler_dark_mode_split_bound {k : Nat} (G : BlockHermMat 2 k)
KahlerSchurPTKrein.PTKrein
Part C: PTKrein Schur-Complement Intertwining Preservation (PT-Symmetric Dark Modes vs.
Proves Krein inner product conservation, real-eigenvalue eta-orthogonality,
preservation of eta-pseudo-Hermitian intertwining under cleared Schur elimination
import KahlerSchurPTKrein.GaussInt
import KahlerSchurPTKrein.KahlerSchur
namespace KahlerSchurPTKrein.PTKrein
open KahlerSchurPTKrein
open KahlerSchurPTKrein.KahlerSchur
/-! ### Part C.1: Krein Inner Product, Pseudo-Hermiticity, and Spectral Orthogonality -/
/-- Krein inner product <u, v>_eta = u* eta v. -/
def kreinInner {n : Nat} (eta : GMat n n) (u v : GVec n) : GaussInt :=
39:theorem krein_inner_conserved {n : Nat} (eta H : GMat n n)
46:theorem krein_eigen_pairing_zero {n : Nat} (eta H : GMat n n)
68:theorem krein_real_distinct_orthogonal {n : Nat} (eta H : GMat n n)
90:theorem krein_broken_pt_null_norm {n : Nat} (eta H : GMat n n)
133:theorem ep2_jordan_obstruction_2d (eta N : GMat 2 2)
255:theorem krein_dark_mode_separates_ep2 {n : Nat} (eta : GMat n n) (v : GVec n)
302:theorem ptkrein_schur_preserves_intertwining {m k : Nat}

---- tool_result log line 768 (17182 chars total, 47 kept lines) ----
5:General pure-Init Sidelnikov-Venkov spherical 2k-design tensor theorem for
1539:    commutative ring `α`, the spherical `2k`-design moment identity holds identically. -/
1889:theorem design8_S23_certEvenG_sum_ring {α : Type} (rv : RingView α)
2157:/-- Unconditional degree-8 spherical-design lower bound on the polar polytope in `RatQ^24`:
2161:theorem design8_S23_polar_normSq_lt_one_eighth_rat
2198:    have hmom := design8_S23_certEvenG_sum_ring ratQRingView hnorm hpair1 hpair2 hpair3 hpair4 q
    gh event listen --resource https://github.com/Foundation-0/fractals/pull/70 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
studies/kerr-subextremal-units/ANALYSIS.md
studies/kerr-subextremal-units/CERT.json
studies/kerr-subextremal-units/README.md
studies/kerr-subextremal-units/SHA256SUMS
studies/kerr-subextremal-units/crosscheck.py
studies/kerr-subextremal-units/mutants.py
studies/kerr-subextremal-units/verify.py
tests/kerr-subextremal-units.mjs
Rational spin alone leaves a second possibility because conjugation can exchange the two horizon parameters. A norm congruence forces $n=1$ for integer labels in that case, and the first example has $m=7$ and spin $7/65$. The [proof](https://github.com/Foundation-0/fractals/blob/feat/kerr-subextremal-pythagorean-units/studies/kerr-subextremal-units/ANALYSIS.md) also treats rational labels and explains why $2-\sqrt3$ and $\sqrt2-1$ are both excluded.
    gh event listen --resource https://github.com/Foundation-0/fractals/pull/68 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
studies/kerr-superradiance-caustic/ANALYSIS.md
studies/kerr-superradiance-caustic/CERT.json
studies/kerr-superradiance-caustic/FUTURE_BACK_UNLOCKS.md
studies/kerr-superradiance-caustic/README.md
studies/kerr-superradiance-caustic/SHA256SUMS
studies/kerr-superradiance-caustic/verify.py
There is also a short obstruction for #46. Two five-point sets have identical adjacency polynomials and equal total counts, while their squared counts sum to 20 and 16. This leaves the survey estimator open.
    gh event listen --resource https://github.com/Foundation-0/continuum/pull/35 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
.github/workflows/verify-lattice-isotropy-upgrade.yml
packages/lattice-isotropy-upgrade/ATTRIBUTION.md
packages/lattice-isotropy-upgrade/LICENSE
packages/lattice-isotropy-upgrade/LatticeIsotropy.lean
packages/lattice-isotropy-upgrade/LatticeIsotropy/ChebyshevObstruction.lean
packages/lattice-isotropy-upgrade/LatticeIsotropy/FourDesignIsotropy.lean
packages/lattice-isotropy-upgrade/LatticeIsotropy/V120Geometry.lean
packages/lattice-isotropy-upgrade/LatticeIsotropy/V720Covering.lean
packages/lattice-isotropy-upgrade/LatticeIsotropy/ZPhi.lean
packages/lattice-isotropy-upgrade/README.md
packages/lattice-isotropy-upgrade/SchurLatticeUpgrade.lean
packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/CRealComplexCore.lean
packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/LatticeUpgrade.lean
Adds the unified, self-contained pure-`Init` Lean `4.36.0` package **`LatticeIsotropyUpgrade`** (`packages/lattice-isotropy-upgrade/`, **639** live-audited public declarations, `MIT`) comprising two libraries with zero Mathlib and zero external Lake packages (`"packages": []` in `lake-manifest.json`):
1. **`LatticeIsotropy` (`449` public declarations; `259` theorems):**
   - `ChebyshevObstruction.lean` (`50` decls / `27` theorems): monic Chebyshev polynomials $C_n$, Gauss-Lemma content obstruction for primitive non-monic quadratics, $\mathbb{Z}[\phi]/(2)\cong\mathbb{F}_4$ unit obstruction, $\mathbb{Z}/151\mathbb{Z}$ homomorphism $\psi
    gh event listen --resource https://github.com/Foundation-0/continuum/pull/84 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
At squared length six, exactly 552 minimal vectors make the largest projection. Their transverse second and fourth moments are 60 and 18. The second moment alone falls short. Their ratio, together with the Euclidean covering theorem of Conway, Parker and Sloane, forces **$4\cos^2\theta_{\rm cov}=3/2$** and identifies all extremal directions. The Euclidean deep-hole witness gives 2.
The [analysis](https://github.com/Foundation-0/continuum/blob/feat/leech-niven-covering-defect/studies/leech-niven-covering-defect/ANALYSIS.md) also gives the rational-angle obstruction at every order. The angle $3\pi/10$ shows why the interval alone would have been insufficient. A signed triangle preserves Foster's sum while violating both individual bounds.
    gh event listen --resource https://github.com/Foundation-0/continuum/pull/81 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
    gh event listen --resource https://github.com/Foundation-0/physics0/pull/24 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
    gh event listen --resource https://github.com/Foundation-0/gravity/pull/40 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1

---- tool_result log line 781 (9234 chars total, 19 kept lines) ----
    gh event listen --resource https://github.com/Foundation-0/continuum/pull/35 --event com.github.pull_request.review.submitted.v1,com.github.pull_request.state.changed.v1
feat/lattice-isotropy-creal-upgrade e85fdd5276d58c01d389e4cd400d2633352bf9ff
2923 FourDesignIsotropy.lean
import LatticeIsotropy.ZPhi
import LatticeIsotropy.V120Geometry
# Part B: All-`n` Cauchy-Born Fourth-Moment Balance, Directional Quartic Isotropy, and Finite-Shell Checks
   for ALL `n : Nat` and ALL `u : Nat -> Int`, plus explicit `<110>` vs `<100>` anisotropy witness
     degrees 1 and 3 vanish by sign-flip symmetry, degree-2 isotropy (`4*(n-1)*||u||^2`), full 4th-moment
   - Explicit 120-vertex `2 * V120` 600-cell shell (`alpha = 240, beta = 80, A = 1`): degrees 1 and 3 vanish,
     degree-2 isotropy (`120*||u||^2`), full 4th-moment tensor, and directional quartic `v120_quartic_isotropic`.
     `alpha = 576, beta = 192, A = 1`): degrees 1 and 3 vanish, degree-2 isotropy (`240*||u||^2`),
     `(1, 759, 2576, 759, 1, 0)`, order-11 row-permutation automorphism `sigma`, octad 1-design
     `lambda_1(i) = 253` for all `i : Fin 24` and 2-design `lambda_2(i, j) = 77` for all `i != j`),
     summation live in `verify_lattice_isotropy.py`).
namespace LatticeIsotropy
221:theorem elastic_quartic_isotropic_of_four_design (n : Nat) (alpha beta : Int)
230:theorem elastic_quartic_anisotropic_witness (n : Nat) (hn : 2 ≤ n) (alpha beta : Int)
1282:theorem v120_four_design_zener_isotropic :
794:theorem v120_packing_vs_covering_chebyshev_obstruction :

---- tool_result log line 791 (2849 chars total, 3 kept lines) ----
9fdc4f4475baa029c1b95f76f1b0a546617ecaef582fbf9f476952c4b258c42f  CELL.npz
99870398e3d516f899c600e9bf25ba53c7f513142ba8facbe1cedd94b23f915b  FEDERATION_LEVEL0.npz
e7273bbd0e814abf49f3a333ecfe58a542262aee7d2399db677d15c19fcac673  FEDERATION_LEVEL2.npz

---- tool_result log line 1019 (11328 chars total, 34 kept lines) ----
PART 1A  Jacobson kernel and small-ball area deficit (exact Q, pi factored out)
PART 1B  OPH stock identity and the exact stationarity criterion (prime-log arithmetic)
PART 1D  Fixed-volume stationarity tests on the actual OPH carriers
PASS  1D.4 WITNESS: fixed-volume first variation of S + K along e_(0111) - e_(1111) equals ln 5 != 0  | d(S+K) = (1)ln5 ; openness K is constant so dK = 0
PASS  1D.5 exact law: d(S+K)[e_i - e_j] = (C_i - C_j) ln 5, i.e. stationary iff d<C> = 0
PASS  1D.10 WITNESS: K and S of the ring (cut 5) and the path (cut 7) coincide exactly -> K is cut-blind  | exchangeability: K depends on |R| only; (K_path - K_ring)/(A_path - A_ring) = 0
PASS  1D.11 seam-EPR state: S(ring) = 5 ln chi, S(path) = 7 ln chi at equal volume 5 (not shape-stationary)
PART 2A  Icosahedral hop moments: C4, B0, B6 (exact in Q(sqrt5))
PASS  2A.1 icosahedron: 12 ports |v|^2 = phi+2, 30 seam directions |e|^2 = 4, 20 face directions  | |f|^2 = 6 + 9 phi
PASS  2A.2 M2 = (N/3) r^2 and M4 = (N/5) r^4 for ports, seams and faces (no anisotropy through degree 5)
PASS  2A.6 ports: c = 1/2, C4 = -1/20, B0 = 1/840, B6 = 2/7875
PASS  2A.7 seams: c = 1/5, C4 = -1/20, B0 = 1/840, B6 = -1/12600
PASS  2A.8 ratios B6/C4^2 = 32/315 (ports) and -2/63 (seams); B6_port / B6_seam = -16/5
PASS  2A.9 C4 = -1/20 and B0 = 1/840 are orbit independent: any 3D 4-design gives -1/20, any 6-design 1/840
PART 2B  Exact cancellation of the B6 anisotropy
PASS  2B.1 ports:seams weighted 25:32 give B6 = 0 exactly (per-direction weights, equal hop length)
PASS  2B.2 ports:faces weighted 25:27 give B6 = 0 exactly (McLaren's 32-point degree-9 rule)
PASS  2B.3 the 25:32 port+seam stencil is a weighted spherical 9-design: M6 and M8 isotropic, M10 not
PASS  2B.4 single orbits are 5-designs only: M6 anisotropic for ports, seams and faces separately
PASS  2B.5 ports+seams+faces with one weight ratio kill I6 and I10 together: weighted 11-design, M12 anisotropic  | weights port:seam:face = ['625', '512', '243']
PART 2C  600-cell (H4): the 120 icosians, 11-design, vertex figure, projected stencil
PASS  2C.2 2.A5 element orders: {1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24}  | {2: 1, 3: 20, 5: 24, 4: 30, 10: 24, 6: 20, 1: 1}
PASS  2C.4 vertex figure of the 600-cell is an icosahedron: 12 nearest neighbours, degree 5, 30 edges, 20 faces
PASS  2C.6 and fail at k = 6: the 600-cell is a spherical 11-design, not a 12-design  | defect at k=6 (cleared) = (Fraction(491520, 1), 0)
PASS  2C.8 600-cell stencil: D(k) = k^2 - (a^2/24) k^4 + (a^4/1152) k^6 - ..., SO(4)-isotropic through k^10
PASS  2C.9 projected 3D stencil (shells of 12, 20, 12, 30, 12, 20, 12 hop vectors): B6 = B8 = B10 anisotropy = 0  | shell sizes by |v|^2: [2, 24, 24, 30, 40]
PART 3A  Binary icosahedral group 2.A5 and A5 = 2.A5/{+-1}
PASS  3A.1 2.A5 is perfect (commutators generate all 120 elements): Hom(2.A5, U(1)) = 0
PASS  3A.2 2.A5 has a unique involution (-1), and -1 is central
PASS  3A.3 A5 element orders {1:1, 2:15, 3:20, 5:24}: no element of order 6, hence no Z6 in A5 (OPH A5NoZ6)  | {1: 1, 3: 20, 5: 24, 2: 15}
PASS  3A.4 2.A5 contains 20 elements of order 6 (= minus the order-3 elements): Z6 lives on the double cover
PASS  3A.5 the section cocycle c(a,b) of 2.A5 -> A5 satisfies the 2-cocycle identity on all 216000 triples
PASS  3A.6 non-split: both lifts of each of the 15 involutions of A5 have order 4
PASS  3A.7 Brauer witness: commuting involutions a, b of A5 lift to anticommuting elements, [a^, b^] = -1

---- tool_result log line 1052 (1515 chars total, 10 kept lines) ----
239:section("PART 1A  Jacobson kernel and small-ball area deficit (exact Q, pi factored out)")
298:section("PART 1B  OPH stock identity and the exact stationarity criterion (prime-log arithmetic)")
572:section("PART 1D  Fixed-volume stationarity tests on the actual OPH carriers")
737:section("PART 2A  Icosahedral hop moments: C4, B0, B6 (exact in Q(sqrt5))")
820:section("PART 2B  Exact cancellation of the B6 anisotropy")
865:section("PART 2C  600-cell (H4): the 120 icosians, 11-design, vertex figure, projected stencil")
1034:section("PART 3A  Binary icosahedral group 2.A5 and A5 = 2.A5/{+-1}")
1137:section("PART 3B  H^2(A5; F_2) and H^2(A5; F_3) from the bar complex (generator-reduced cocycle equations)")
1228:section("PART 3C  Global forms G_Gamma = (SU(3) x SU(2) x U(1)) / Gamma, Gamma <= Z6")
1290:section("PART 3D  Seam-net 2-complexes: fundamental group, flat 2.A5 cocycles, Z6 flux menu")

---- tool_result log line 1059 (3553 chars total, 1 kept lines) ----
# PART 2  Icosahedral dispersion and spherical designs

---- tool_result log line 1081 (4054 chars total, 10 kept lines) ----
PART 1A  Jacobson kernel and small-ball area deficit (exact Q, pi factored out)
PART 1B  OPH stock identity and the exact stationarity criterion (prime-log arithmetic)
PART 1D  Fixed-volume stationarity tests on the actual OPH carriers
PART 2A  Icosahedral hop moments: C4, B0, B6 (exact in Q(sqrt5))
PART 2B  Exact cancellation of the B6 anisotropy
PART 2C  600-cell (H4): the 120 icosians, 11-design, vertex figure, projected stencil
PART 3A  Binary icosahedral group 2.A5 and A5 = 2.A5/{+-1}
PART 3B  H^2(A5; F_2) and H^2(A5; F_3) from the bar complex (generator-reduced cocycle equations)
PART 3C  Global forms G_Gamma = (SU(3) x SU(2) x U(1)) / Gamma, Gamma <= Z6
PART 3D  Seam-net 2-complexes: fundamental group, flat 2.A5 cocycles, Z6 flux menu

---- tool_result log line 1106 (2348 chars total, 6 kept lines) ----
1eb6e0b0412dbef669c36a94ec6ca5dcd0f77c062debf94e6c36286bfc982ae6  /tmp/w22_IB.txt
1eb6e0b0412dbef669c36a94ec6ca5dcd0f77c062debf94e6c36286bfc982ae6  /tmp/w22_IOB.txt
1eb6e0b0412dbef669c36a94ec6ca5dcd0f77c062debf94e6c36286bfc982ae6  /tmp/w22_IBWerror.txt
PASS  2B.5 ports+seams+faces with one weight ratio kill I6 and I10 together: weighted 11-design, M12 anisotropic  | weights port:seam:face = ['625', '512', '243']
PASS  3B.2 dim H^2(A5; F_2) = 1: the class of 2.A5 is the unique nonzero class (Schur multiplier Z_2)  | rank of cocycle equations over F_2 = 3539
PASS  3B.3 dim H^2(A5; F_3) = 0: no Z_3-central twist of the icosahedral turns exists  | rank of cocycle equations over F_3 = 3540

---- tool_result log line 1200 (4821 chars total, 7 kept lines) ----
31:  quotient but does not select a physical global form.
184:#print axioms OPH.Z6Descent.four_admissible_global_forms
model/candidate_laws/unison/PREMISES.md:19:Use the public active journals including opening loads, priorities, pointers, comparisons, clock readings and stopping times. Include receiver copies and their joint record in a determining cover with positive weights. All these completed patches retain every opening load. Take reference τ by drawing each load **uniformly among the three loads**, independently, keeping the same priority distribution and conditional protocol including its thermal meter and hand. Let C be the number of initial nonsingles. Impose the single bound E C ≤ 2N/7 from the seven-label opening budget. Competitors may alter correlations, conditional readings and stop probabilities within the support of τ. If a competitor has infinite divergence it cannot improve the answer.
model/candidate_laws/unison/PREMISES.md:23:    dσ/dτ = (15/7)^N exp(−log(5) C).
Lean/Screen/A5PrimitivePortPrediction.lean:41:def B6 : ℚ := 2 / 7875
Lean/Screen/A5OrbitRaySeparation.lean:33:def B6 : OrbitRow → ℚ
Lean/Screen/A5OrbitRaySeparation.lean:36:  | .edge30 => -1 / 12600

---- tool_result log line 1212 (7650 chars total, 23 kept lines) ----
[Jacobson] gravity => 0 :: 
[Jacobson] continuum => 0 :: 
[Jacobson] fractals => 0 :: 
[Jacobson] physics0 => 0 :: 
[Koide] gravity => 0 :: 
[Koide] continuum => 0 :: 
[Koide] fractals => {
	"message": "API rate limit exceeded for user ID 38987266. If you reach out to GitHub Support for help, please include the request ID C822:2A5F45:22A55F8:645279E:6B2557D1 and timestamp 2026-12-18 15:57:05 UTC. For more on scraping GitHub and how it may affect 
[Koide] physics0 => {
	"message": "API rate limit exceeded for user ID 38987266. If you reach out to GitHub Support for help, please include the request ID C84A:18B55C:108A539:2FB939A:6B2557DA and timestamp 2026-12-18 15:57:15 UTC. For more on scraping GitHub and how it may affect 
[icosahedral] gravity => {
[icosahedral] continuum => {
[icosahedral] fractals => {
[icosahedral] physics0 => {
[spherical design] gravity => {
	"message": "API rate limit exceeded for user ID 38987266. If you reach out to GitHub Support for help, please include the request ID C4BA:3E5BDB:149C1EF:3B659F0:6B2557E8 and timestamp 2026-12-18 15:57:28 UTC. For more on scraping GitHub and how it may affect 
[spherical design] continuum => {
[spherical design] fractals => {
[spherical design] physics0 => {
[Schur complement] gravity => {
[Schur complement] continuum => 28 :: packages/kahler-schur-ptkrein/ATTRIBUTION.md ; studies/thomson-schur-resistance-gram/README.md ; studies/schur-omitted-gauge-invariance/README.md
[Schur complement] fractals => 3 :: studies/expedition-witness-zeno-schur/README.md ; studies/expedition-witness-zeno-schur/probe4_witness_zeno_schur.py ; studies/expedition-witness-zeno-schur/probe4_witness_zeno_results.json
[Schur complement] physics0 => 10 :: certs/quantum/quantum-channels/README.md ; certs/quantum/quantum-bell-chsh-tsirelson/PROOFS.md ; certs/quantum/quantum-bell-chsh-tsirelson/proof/boundary.py

---- tool_result log line 1219 (6573 chars total, 1 kept lines) ----
93:Its Schur complement is $(1-r^2)I_2$. The leading minors are $1,1,1-r^2,(1-r^2)^2$. At $r=1$ the rank is two. Below one all leading minors are positive. The verifier independently expands all 15 no

---- tool_result log line 1234 (2502 chars total, 8 kept lines) ----
5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5  /tmp/w22_IB.txt
5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5  /tmp/w22_IOB.txt
5d82dac0f1ed8758e1961de8347418b709b5c386bfeb897771413a8f63e6eda5  /tmp/w22_IBWerror.txt
PASS  1D.14 L0 single-cell swaps at fixed volume on B_1 and B_2: dA >= 0 always and dA > 0 for some swap (one-sided minimum, not two-sided stationarity); min cut at V = 5 is the corner ring  | dA values: {1: [0, 2, 4, 6], 2: [2, 4, 6]} ; min cut by volume 1..10 = [3, 4, 5, 6, 5, 6, 7, 6, 7, 6]
PASS  2A.9 C4 = -1/20 and B0 = 1/840 are orbit independent: any 3D 4-design gives -1/20, any 6-design 1/840
PASS  3D.4 L0: dim H^1(screen; F_p) = 0 (closed), 0 (one puncture), 1 (two punctures) for p = 2, 3; so the flat Z6 flux menu is {0} / {0} / Z6, and for a subgroup Gamma it is Gamma itself  | {(2, 'closed'): 0, (2, 'one'): 0, (2, 'two'): 1, (3, 'closed'): 0, (3, 'one'): 0, (3, 'two'): 1}
PASS  3D.4 L1: dim H^1(screen; F_p) = 0 (closed), 0 (one puncture), 1 (two punctures) for p = 2, 3; so the flat Z6 flux menu is {0} / {0} / Z6, and for a subgroup Gamma it is Gamma itself  | {(2, 'closed'): 0, (2, 'one'): 0, (2, 'two'): 1, (3, 'closed'): 0, (3, 'one'): 0, (3, 'two'): 1}
PASS  3D.4 L2: dim H^1(screen; F_p) = 0 (closed), 0 (one puncture), 1 (two punctures) for p = 2, 3; so the flat Z6 flux menu is {0} / {0} / Z6, and for a subgroup Gamma it is Gamma itself  | {(2, 'closed'): 0, (2, 'one'): 0, (2, 'two'): 1, (3, 'closed'): 0, (3, 'one'): 0, (3, 'two'): 1}

---- tool_result log line 1242 (556 chars total, 3 kept lines) ----
FourDesignIsotropy.lean
kahler_schur.lean
ptkrein.lean

