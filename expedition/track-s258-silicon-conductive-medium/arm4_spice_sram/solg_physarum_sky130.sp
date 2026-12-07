* SkyWater-130 (130nm CMOS 1.8V Core) Bidirectional SOLG 3-SAT + Physarum Adaptive Conductance Netlist
* EXP-Q126 Arm 4 (Track S258 — Physical Silicon Beyond Von Neumann)
* Standalone SPICE3f5 / ngspice compatible transient netlist.
*
* Physical Technology Parameters (SkyWater SKY130 1.8V Nominal Core):
*   VDD       = 1.8 V, VCM = 0.9 V, T = 300.15 K (27 C)
*   L_min     = 0.15 um, W_n = 0.42 um, W_p = 0.84 um
*   Vth_n0    = +0.45 V, Vth_p0 = -0.45 V
*   KP_n      = 220 uA/V^2, KP_p = 110 uA/V^2 -> balanced beta = 616 uA/V^2, R_on ~ 1.20 kOhm
*   Parasitics: CGSO/CGDO = 240 pF/m, CGBO = 120 pF/m, C_node = 55 fF (wire + fanout)
*   Pelgrom Vth mismatch: Avt = 5.0 mV*um -> sigma_Vth = Avt / sqrt(W_n * L_min) ~ 19.9 mV (4.4% Vth0)
*   kT/C thermal noise RMS on 55 fF node at 300.15 K: sqrt(k_B * T / C_node) ~ 0.274 mV

.temp 27

.param vdd_val=1.8
.param vcm_val=0.9
.param l_min=0.15u
.param w_n=0.42u
.param w_p=0.84u
.param c_node=55f
.param c_xs=40f
.param c_xl=200f
.param i_ref=25u
.param beta_eff=616u
.param vth_nom=0.45
.param avt_pelgrom=5.0m
.param sigma_vth={avt_pelgrom/sqrt(0.42*0.15)}
.param kt_c_vrms=0.274m
.param gamma_mem=0.25
.param delta_mem=0.05
.param zeta_rig=0.10
.param g_xl_max=200.0

* ============================================================================
* SkyWater-130 Calibrated 1.8V Core MOSFET Models (Level-1 + Parasitic Caps)
* ============================================================================
.model sky130_nfet_01v8 nmos (
+ level=1
+ vto=0.45
+ kp=220u
+ lambda=0.08
+ gamma=0.45
+ phi=0.72
+ tox=4.1n
+ cgso=240p
+ cgdo=240p
+ cgbo=120p
+ cj=1.1m
+ cjsw=280p
+ rsh=6.0
+ )

.model sky130_pfet_01v8 pmos (
+ level=1
+ vto=-0.45
+ kp=110u
+ lambda=0.08
+ gamma=0.45
+ phi=0.72
+ tox=4.1n
+ cgso=240p
+ cgdo=240p
+ cgbo=120p
+ cj=1.2m
+ cjsw=300p
+ rsh=7.5
+ )

* ============================================================================
* Subcircuit 1: SOLG Variable Node with Parasitic C_node, Keeper & kT/C Noise
* ============================================================================
.subckt solg_var_node vnode vdd vcm vss dvth_n=0 dvth_p=0 cpar=55f vnoise_amp=0.274m
* Total fanout + routing parasitic capacitance to ground and Miller coupling to VDD
Cnode_gnd vnode vss {cpar*0.85}
Cnode_vdd vnode vdd {cpar*0.15}
* Weak CMOS keeper leakage path modeling off-state subthreshold impedance
Vmis_kn gn_k vss DC {dvth_n}
Vmis_kp gp_k vdd DC {dvth_p}
Mn_leak vnode gn_k vss vss sky130_nfet_01v8 w={w_n} l={l_min}
Mp_leak vnode gp_k vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
* Physical kT/C band-limited thermal noise perturbation resistor + weak AC dither
Rth_damp vnode vcm 250k
Inoise vnode vss SIN(0 {vnoise_amp/250k} 1.37G 0 0)
.ends solg_var_node

* ============================================================================
* Subcircuit 2: Physarum Adaptive-Conductance Short/Long Memory Feedback Loop
* ============================================================================
.subckt physarum_mem_loop c_err vxs vxl vdd vss dvth_m=0
* Integrating memory capacitors (short-term x_s in [0, VDD], long-term x_l in [0, VDD])
Cxs vxs vss {c_xs}
Cxl vxl vss {c_xl}
* Clamping MOSFET switches preventing rail overshoot beyond [0, VDD]
Mn_cl_s vxs vss vss vss sky130_nfet_01v8 w={w_n} l={l_min}
Mp_cl_s vxs vdd vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
Mn_cl_l vxl vss vss vss sky130_nfet_01v8 w={w_n} l={l_min}
Mp_cl_l vxl vdd vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
* Transconductance OTA currents modulated by clause dissatisfaction c_err
* dV_xs/dt = (I_xs / C_xs), proportional to (x_s + 1e-3)*(c_err - gamma_mem)
B_ota_xs vdd vxs I={max(0, 20.0 * (c_xs * vdd_val / 2.0n) * (v(vxs)/vdd_val + 1e-3) * (v(c_err) - gamma_mem - dvth_m/vdd_val)) * (1 - u(v(vxs) - vdd_val))}
B_ota_xs_dn vxs vss I={max(0, -20.0 * (c_xs * vdd_val / 2.0n) * (v(vxs)/vdd_val + 1e-3) * (v(c_err) - gamma_mem - dvth_m/vdd_val)) * u(v(vxs))}
* dV_xl/dt = (I_xl / C_xl), Physarum conductance reinforcement when clause unsatisfied
B_ota_xl vdd vxl I={max(0, (5.0 / g_xl_max) * (c_xl * vdd_val / 2.0n) * (v(c_err) - delta_mem - dvth_m/vdd_val)) * (1 - u(v(vxl) - vdd_val))}
B_ota_xl_dn vxl vss I={max(0, -(5.0 / g_xl_max) * (c_xl * vdd_val / 2.0n) * (v(c_err) - delta_mem - dvth_m/vdd_val)) * u(v(vxl))}
* Quiescent comparator/OTA bias current (shuts off cleanly when VDD < Vth)
B_qbias vdd vss I={2.0u * u(v(vdd) - vth_nom)}
.ends physarum_mem_loop

* ============================================================================
* Subcircuit 3: Bidirectional SkyWater-130 CMOS SOLG 3-SAT Clause Gate
* ============================================================================
.subckt solg_3sat_clause v1 v2 v3 vdd vcm vss q1=1 q2=1 q3=1 dvth1=0 dvth2=0 dvth3=0 dvthm=0
* Literal dissatisfaction voltages a_k = 1 - q_k * (2*V_k - VDD)/VDD in [0, 2]
Ba1 a1 vss V={1.0 - q1 * (2.0 * v(v1) - v(vdd)) / max(0.05, v(vdd))}
Ba2 a2 vss V={1.0 - q2 * (2.0 * v(v2) - v(vdd)) / max(0.05, v(vdd))}
Ba3 a3 vss V={1.0 - q3 * (2.0 * v(v3) - v(vdd)) / max(0.05, v(vdd))}

* Clause dissatisfaction C_m = 0.5 * min(a1, a2, a3)
Bcm c_err vss V={0.5 * min(v(a1), min(v(a2), v(a3)))}

* Physarum adaptive conductance feedback subcircuit
Xmem c_err vxs vxl vdd vss physarum_mem_loop dvth_m={dvthm}

* Normalized memory factors: xs in [0, 1], xl in [1, 1 + g_xl_max]
Bgc gc_node vss V={(1.0 + g_xl_max * v(vxl) / max(0.05, v(vdd))) * (v(vxs) / max(0.05, v(vdd)))}
Brc rc_node vss V={(1.0 + zeta_rig * (1.0 + g_xl_max * v(vxl) / max(0.05, v(vdd)))) * (1.0 - v(vxs) / max(0.05, v(vdd)))}

* Bidirectional drive commands u1, u2, u3 (gradient + rigidity on argmin literal)
Bu1 u1 vss V={v(gc_node) * 0.5 * q1 * min(v(a2), v(a3)) + u(min(v(a2), v(a3)) - v(a1)) * v(rc_node) * 0.5 * (q1 - (2.0 * v(v1) - v(vdd)) / max(0.05, v(vdd)))}
Bu2 u2 vss V={v(gc_node) * 0.5 * q2 * min(v(a1), v(a3)) + u(min(v(a1), v(a3)) - v(a2)) * v(rc_node) * 0.5 * (q2 - (2.0 * v(v2) - v(vdd)) / max(0.05, v(vdd)))}
Bu3 u3 vss V={v(gc_node) * 0.5 * q3 * min(v(a1), v(a2)) + u(min(v(a1), v(a2)) - v(a3)) * v(rc_node) * 0.5 * (q3 - (2.0 * v(v3) - v(vdd)) / max(0.05, v(vdd)))}

* Terminal 1 Complementary SkyWater-130 PMOS Pull-Up / NMOS Pull-Down Drivers
Bgp1 gp1_raw vss V={v(vdd) - u(v(u1)) * min(v(vdd), vth_nom + sqrt(2.0 * i_ref * max(0.0, v(u1)) / beta_eff))}
Bgn1 gn1_raw vss V={min(v(vdd), u(-v(u1)) * (vth_nom + sqrt(2.0 * i_ref * max(0.0, -v(u1)) / beta_eff)))}
Vmp1 gp1 gp1_raw DC {dvth1}
Vmn1 gn1 gn1_raw DC {-dvth1}
Mp1 v1 gp1 vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
Mn1 v1 gn1 vss vss sky130_nfet_01v8 w={w_n} l={l_min}

* Terminal 2 Complementary SkyWater-130 PMOS Pull-Up / NMOS Pull-Down Drivers
Bgp2 gp2_raw vss V={v(vdd) - u(v(u2)) * min(v(vdd), vth_nom + sqrt(2.0 * i_ref * max(0.0, v(u2)) / beta_eff))}
Bgn2 gn2_raw vss V={min(v(vdd), u(-v(u2)) * (vth_nom + sqrt(2.0 * i_ref * max(0.0, -v(u2)) / beta_eff)))}
Vmp2 gp2 gp2_raw DC {dvth2}
Vmn2 gn2 gn2_raw DC {-dvth2}
Mp2 v2 gp2 vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
Mn2 v2 gn2 vss vss sky130_nfet_01v8 w={w_n} l={l_min}

* Terminal 3 Complementary SkyWater-130 PMOS Pull-Up / NMOS Pull-Down Drivers
Bgp3 gp3_raw vss V={v(vdd) - u(v(u3)) * min(v(vdd), vth_nom + sqrt(2.0 * i_ref * max(0.0, v(u3)) / beta_eff))}
Bgn3 gn3_raw vss V={min(v(vdd), u(-v(u3)) * (vth_nom + sqrt(2.0 * i_ref * max(0.0, -v(u3)) / beta_eff)))}
Vmp3 gp3 gp3_raw DC {dvth3}
Vmn3 gn3 gn3_raw DC {-dvth3}
Mp3 v3 gp3 vdd vdd sky130_pfet_01v8 w={w_p} l={l_min}
Mn3 v3 gn3 vss vss sky130_nfet_01v8 w={w_n} l={l_min}
.ends solg_3sat_clause

* ============================================================================
* Top-Level Test Circuit: 3-Variable, 4-Clause Planted 3-SAT Instance
* Clauses (satisfied uniquely at x1=1, x2=1, x3=1 among non-zero cores):
*   C1: ( x1 v  x2 v  x3)
*   C2: (~x1 v  x2 v  x3)
*   C3: ( x1 v ~x2 v  x3)
*   C4: ( x1 v  x2 v ~x3)
*   C5: (~x1 v ~x2 v  x3)
*   C6: ( x1 v ~x2 v ~x3)
*   C7: (~x1 v  x2 v ~x3)  -> unique solution: x1=1, x2=1, x3=1!
* ============================================================================
VDD vdd 0 DC {vdd_val}
VCM vcm 0 DC {vcm_val}

Xvar1 v1 vdd vcm 0 solg_var_node dvth_n=0.012 dvth_p=-0.008 cpar={c_node} vnoise_amp={kt_c_vrms}
Xvar2 v2 vdd vcm 0 solg_var_node dvth_n=-0.015 dvth_p=0.010 cpar={c_node} vnoise_amp={kt_c_vrms}
Xvar3 v3 vdd vcm 0 solg_var_node dvth_n=0.009 dvth_p=-0.014 cpar={c_node} vnoise_amp={kt_c_vrms}

Xcl1 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=1  q2=1  q3=1  dvth1=0.010  dvth2=-0.012 dvth3=0.006  dvthm=0.005
Xcl2 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=-1 q2=1  q3=1  dvth1=-0.008 dvth2=0.014  dvth3=-0.009 dvthm=-0.004
Xcl3 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=1  q2=-1 q3=1  dvth1=0.011  dvth2=-0.007 dvth3=0.015  dvthm=0.006
Xcl4 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=1  q2=1  q3=-1 dvth1=-0.013 dvth2=0.005  dvth3=-0.011 dvthm=-0.007
Xcl5 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=-1 q2=-1 q3=1  dvth1=0.007  dvth2=0.016  dvth3=-0.005 dvthm=0.003
Xcl6 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=1  q2=-1 q3=-1 dvth1=-0.010 dvth2=-0.006 dvth3=0.012  dvthm=-0.005
Xcl7 v1 v2 v3 vdd vcm 0 solg_3sat_clause q1=-1 q2=1  q3=-1 dvth1=0.004  dvth2=-0.015 dvth3=0.008  dvthm=0.008

* Initial condition starting from UNSAT polarity (0.3 V < 0.9 V -> x1=0, x2=0, x3=0)
.ic v(v1)=0.30 v(v2)=0.35 v(v3)=0.25
.ic v(Xcl1.vxs)=0.9 v(Xcl2.vxs)=0.9 v(Xcl3.vxs)=0.9 v(Xcl4.vxs)=0.9
.ic v(Xcl5.vxs)=0.9 v(Xcl6.vxs)=0.9 v(Xcl7.vxs)=0.9

.tran 20p 120n uic

* Transient energy & settling measurements (for ngspice batch execution)
.meas tran t_v1_sat WHEN v(v1)=1.35 RISE=1
.meas tran t_v2_sat WHEN v(v2)=1.35 RISE=1
.meas tran t_v3_sat WHEN v(v3)=1.35 RISE=1
.meas tran q_dd_total INTEG -i(VDD) FROM=0n TO=120n
.meas tran e_solve_j PARAM='vdd_val * q_dd_total'
.meas tran e_solve_pj PARAM='1e12 * vdd_val * q_dd_total'

.end
