#!/usr/bin/env python3
"""LPI-322. Deterministic cost model, not device measurements. Run with
python3 -I -B physics_budget_and_crossover.py (also -I -O -B and -I -B -W error).
No I/O beyond stdout. Edit Case or use replace() below. Q = exact rational.
Times in ns, energy in pJ, rates in bits or MAC per ns, areas in um^2.
Only final display, roots, logs and iid occupancy illustrations use floats.

Evidence keys and primary links in BRAIN_DENSITY_PASSIVE_MCP_REPORT.md.
NIST k_B exact. SpiNNaker top-down 20 W, 1e15 contacts, 1 Hz, bottom-up
~10 fJ/transmission. 1-10 fJ and 1-2% active per bin are sensitivity inputs.
Antepara et al. SC25 Table 3 GH200 HBM / L1 datapaths 2.99 / 0.29 pJ/bit,
totals 11.68 / 1.45. H200 rated BW 4.8 TB/s. 5nm Keller et al. 95.6 TOPS/W
at 50% density is a different boundary from a dense FP8/INT4 MAC.
METI 000632 p.292: 3/5nm cells 0.0199/0.021 um^2. Treat 3-5nm as a design class,
never scale devices by node labels. IBM 64-core 2.48/9.76 TOPS/W includes
periphery. No claimed foundry data for passive cells, converters or costs.

Requested scenario envelopes (independent, not confidence intervals):
HBM3e path 5-10 and local SRAM 0.1-0.5 pJ/bit, low precision CMOS 0.05-0.2
pJ/MAC, embedded weight + local product 0.01-0.1 pJ/MAC. Other rates, areas,
prices, powers and timings below are explicit engineering hypotheses.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from math import ceil, log, log2, sqrt


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def show(value):
    return f"{float(value):.9g}"


def boundary(label, value):
    print(f"{label} = {value} (~{show(value)})")


KB = Q(1380649, 10**29)
TEMP = 300
VSPAN = Q(1, 5)  # V peak-to-peak, full-scale sine


def cmin(bits, volts=VSPAN):
    """Farads for sqrt(kT/C) <= one ideal quantizer's rms error."""
    return 12 * KB * TEMP * 4**bits / volts**2


def tax(bits, hbm, sram, mac):
    return hbm / sram, bits*hbm/mac, (mac + bits*hbm)/(mac + bits*sram)


def factors():
    print("1 | HBM/SRAM per bit, HBM/MAC, total HBM+MAC vs SRAM+MAC (one use)")
    for b in (2, 4, 8):
        for h, s, m in ((5, Q(1, 2), Q(1, 5)), (8, Q(1, 5), Q(1, 10)),
                        (10, Q(1, 10), Q(1, 20))):
            print(f"{b} bits (h,s,m)={h},{s},{m}", *(str(x) for x in tax(b, Q(h), s, m)))
    print("CMOS MAC/local event corners", Q(50, 10), "to", Q(200, 1))
    for hz in (1, 2):
        rate = 10**15 * hz
        print(hz, "Hz: attempted contacts/s", rate, "whole brain fJ/attempt",
              Q(20*10**15, rate), "local W at 1..10 fJ", hz, "..", 10*hz)
    print("2 | contacts/neuron", 10**15 // 10**11, "sample cortex contacts/mm^3 ~150e6")
    # Ideal bisection at fixed site pitch, no vias, shielding or power tracks.
    # T=k n^p. Chosen n=2^30 makes sqrt, cube root and p=0.6 powers integral.
    n, k, layers = 2**30, 8, 8
    demand = k*2**18
    planar, volume = layers*2**15, 2**20
    print("n", n, "Rent demand", demand, "planar", planar, "3D", volume,
          "3D/planar", Q(volume, planar), "overloads", Q(demand, planar), Q(demand, volume))
    print("1 mm cut, 8 usable layers, 40 nm effective pitch:", 10**6*layers//40, "tracks")
    # Illustrative effective switched line capacitance, not extracted RC.
    # One 0->1->0 excursion draws CV^2 from the supply, only half is stored.
    for length_um in (100, 1000):
        line_ff = Q(1,5)*length_um
        print(length_um, "um wire @0.2 fF/um, 0.7 V full cycle fJ", show(line_ff*Q(7,10)**2))
    # Ideal 1 uS cell driven at 0.1 V for 10 ns. Excludes wires and drivers.
    print("G V^2 t (fJ) per conducting device", show(Q(1,10**6)*Q(1,10)**2*10*10**6))
    print("3 | active, ideal dynamic gain, iid warp issue, lane utilization, 128-row tile issue")
    for q in (Q(1, 100), Q(1, 50), Q(1, 10), Q(1, 8)):
        busy = 1 - (1-q)**32
        print(q, 1/q, show(busy), show(q/busy), show(1-(1-float(q))**128))
    for q in (Q(1,100), Q(1,50)):
        # f = 90% of baseline dynamic work is perfectly gateable.
        print("90% gateable @", q, "gain", 1/(Q(1,10)+Q(9,10)*q))
    print("zero fraction for 50% idle warps", show(0.5**(1/32)))
    print("4 | kT/C thermal limit. C_min fF, stored fJ at full span")
    for b in (4, 6, 8, 10):
        print(b, show(cmin(b)*10**15), show(cmin(b)*VSPAN**2*10**15/2))
    for ff in (1, 10, 100, 1000):
        sigma = sqrt(KB*TEMP*10**15/ff)
        print(ff, "fF: rms mV", show(sigma*1000), "thermal bits",
              show(log2(float(VSPAN)/(sqrt(12)*sigma))))
    # Same resistor that settles the signal generates thermal noise.
    print("R=10k, C=100fF, tau ns", 10**4*100*10**9//10**15,
          "6-bit half-LSB settling ns", show(7*log(2)))


@dataclass(frozen=True)
class Case:
    # N serial d x d projections per token. s is the SKIPPED fraction.
    N: int = 32
    d: int = 4096
    r: int = 8
    b: int = 2
    tile: int = 128
    s: Q = Q(7, 8)
    fill: Q = Q(1)        # target useful fraction of energized slots
    switches: Q = Q(1, 64)  # full adapter replacements/token
    reuse: int = 1        # GPU tokens sharing each weight fetch
    hbm: Q = Q(8)
    sram: Q = Q(1, 5)
    mac: Q = Q(1, 10)
    bulk: Q = Q(1, 25)
    adc: Q = Q(8)         # pJ per output per phase, sensitivity 0..64
    dac: Q = Q(2)         # pJ per input per phase, sensitivity 0..16
    phases: int = 1       # repeat entire shot, keep digital endpoints local
    gpu_bw: int = 38400   # 4.8 TB/s
    gpu_rate: int = 250000  # assumed effective unpacked 250 TMAC/s
    ctx_bw: int = 32000   # 4 TB/s SRAM
    ctx_rate: int = 4000
    switch_bw: int = 2000  # 250 GB/s external adapter link
    parallel: int = 32    # shared tile ports
    shot: int = 10        # ns including conversion, local traffic and reduction
    route_ns: int = 10
    route_pj: int = 10000  # per layer control, mask generation and output merge
    cap: int = 4*2**20*8  # allocated SRAM bits
    cell: Q = Q(6, 1000)  # effective um^2/encoded bit, test .004..020
    ram_cell: Q = Q(33, 1000)
    peripheral: int = 128  # local switching and sense per physical tile
    port_area: int = 200   # per shared row DAC + column ADC pair
    logic: int = 12*10**6  # router, controller, link, digital compute, NoC
    budget: int = 32*10**6
    gpu_w: int = 70       # optional background only, W
    fabric_w: int = 10


@dataclass(frozen=True)
class Cost:
    pj: Q
    ns: Q

    def __add__(self, other):
        return Cost(self.pj + other.pj, self.ns + other.ns)

    def scaled(self, x):
        return Cost(self.pj*x, self.ns*x)

    def with_background(self, watts):
        return self.pj + 1000*watts*self.ns


def geometry(c):
    positive = (c.N, c.d, c.r, c.b, c.tile, c.parallel, c.phases, c.reuse,
                c.gpu_bw, c.gpu_rate, c.ctx_bw, c.ctx_rate, c.switch_bw, c.shot)
    require(all(type(x) is int and x > 0 for x in positive), "positive integer geometry")
    require(all(isinstance(x, (Q, int)) and x >= 0 for x in vars(c).values()), "units")
    require(c.d % c.tile == 0 and c.r <= c.d, "geometry")
    require(0 <= c.s < 1 and 1-c.s <= c.fill <= 1 and c.switches <= 1, "occupancy")
    tiles = (c.d//c.tile)**2
    useful = (1-c.s)*c.d**2
    require(Q(useful).denominator == 1, "fractional MAC")
    live = ceil(Q(useful, c.tile**2)/c.fill)
    # One binary mask bit per tile. U, V, precomputed C^-1 are 8-bit.
    params = 2*c.d*c.r + c.r**2
    state = c.N*(8*params + tiles) + 64*1024*8  # shared staging
    return tiles, int(useful), live, params, state


def gpu(c, routed=False):
    """Favorable GPU floor. Routed comparison grants free dispatch and residual."""
    _, useful, _, _, _ = geometry(c)
    m = c.N*(useful if routed else c.d**2)
    bits = Q(c.b*m, c.reuse)
    return Cost(bits*c.hbm + m*c.mac, max(bits/c.gpu_bw, Q(m, c.gpu_rate)))


def components(c):
    tiles, _, live, params, state = geometry(c)
    require(state <= c.cap, "SRAM overflow")
    t = c.tile
    # Local SRAM: each parameter once + one mask scan. 8b input and
    # 16b partial sum per tile edge use a separate local port network.
    read = 8*params + tiles
    ctx = Cost(c.route_pj + read*c.sram + params*c.mac,
               c.route_ns + max(Q(read, c.ctx_bw), Q(params, c.ctx_rate))).scaled(c.N)
    core = c.phases*(t*t*c.bulk + t*(c.adc+c.dac)) + 24*t*c.sram
    fabric = Cost(live*core, ceil(Q(live, c.parallel))*c.shot*c.phases).scaled(c.N)
    bits = 8*c.N*params
    switch = Cost(bits*(c.hbm+c.sram), Q(bits, min(c.switch_bw, c.ctx_bw)))
    return fabric, ctx, switch


def passive(c):
    fabric, ctx, switch = components(c)
    return fabric + ctx + switch.scaled(c.switches)


def areas(c):
    """Allocated die including unused ports/SRAM. Baseline stores just the base."""
    tiles = geometry(c)[0]
    bits = c.N*c.d**2*c.b
    fixed = (c.logic + c.cap*c.ram_cell + c.parallel*c.tile*c.port_area
             + c.N*tiles*c.peripheral)
    return fixed + bits*c.cell, bits*c.ram_cell, fixed


def bounds(c, g):
    """Strict upper bounds. A nonpositive ceiling rules out a strict win."""
    fabric, ctx, sw = components(c)
    p = passive(c)
    _, _, live, _, _ = geometry(c)
    edge = c.N*live*c.tile*c.phases
    conv = c.adc+c.dac + (g.pj-p.pj)/edge
    return (conv, (g.pj-ctx.pj-fabric.pj)/sw.pj, (g.ns-ctx.ns-fabric.ns)/sw.ns)


def live_limits(c, g):
    """Largest integer energized counts per projection for strict wins."""
    _, _, live, _, _ = geometry(c)
    fabric, ctx, sw = components(c)
    overhead = ctx + sw.scaled(c.switches)
    energy = ceil((g.pj-overhead.pj)*live/fabric.pj)-1
    waves = ceil((g.ns-overhead.ns)/(c.N*c.phases*c.shot))-1
    return energy, waves*c.parallel


def row(name, c):
    tiles, useful, live, _, state = geometry(c)
    p, g, h = passive(c), gpu(c), gpu(c, True)
    print(name, "live", f"{live}/{tiles}", "state B", state//8,
          "mm2", show(areas(c)[0]/10**6), "uJ", show(p.pj/10**6),
          "us", show(p.ns/1000), "pJ/useful base MAC", show(p.pj/(c.N*useful)),
          "dense E,t ratios", show(g.pj/p.pj), show(g.ns/p.ns),
          "routed E,t ratios", show(h.pj/p.pj), show(h.ns/p.ns))


def crossover(c):
    print("5 | conditional projection stack, dynamic costs. Ratios >1 favor fabric")
    row("nominal", c)
    p = passive(c)
    for name, item in zip(("array", "context", "one replacement", "combined"),
                          (*components(c), p)):
        print(name, "pJ", item.pj, "ns", item.ns)
    # Isolate the gain from routing after co-location. Give a dense frozen
    # operator free control and omit its residual, testing a harder baseline.
    ungated = components(replace(c, s=0, fill=1))[0]
    print("ungated frozen array pJ, ns", ungated.pj, ungated.ns)
    boundary("ungated/fabric dynamic ratio", ungated.pj/p.pj)
    boundary("ungated/fabric time ratio", ungated.ns/p.ns)
    print("max live tiles/layer vs ungated E,t", *live_limits(c, ungated))
    # In the symmetric signed input range [-127,127], all intermediate
    # integers are attainable for a sum of T signed unit-weight terms.
    print("lossless bits for T signed terms", (2*127*c.tile).bit_length())
    for name, g in (("dense", gpu(c)), ("routed", gpu(c, True))):
        print(name, "GPU pJ", g.pj, "ns", g.ns)
        boundary(name+" speed ratio", g.ns/p.ns)
        boundary(name+" dynamic ratio", g.pj/p.pj)
        boundary(name+" J/token avoided", (g.pj-p.pj)/10**12)
        boundary(name+" with assumed background ratio",
                 g.with_background(c.gpu_w)/p.with_background(c.fabric_w))
        for label, x in zip(("conv pJ/pair", "switches/token energy", "switches/token time"),
                            bounds(c, g)):
            boundary(name+" strict upper "+label, x)
        print(name, "max live tiles/layer E,t before physical cap", *live_limits(c, g))
    a, base, fixed = areas(c)
    print("mm2 die, base-only SRAM, fixed", *(show(x/10**6) for x in (a, base, fixed)))
    for label, limit in (("fit", c.budget), ("tie SRAM", base)):
        boundary(label+" max um2/bit", (limit-fixed)/(c.N*c.d**2*c.b))
    tiles, _, live, _, _ = geometry(c)
    delta = c.d**2*c.b*(c.ram_cell-c.cell) - tiles*c.peripheral
    nonrepeated = fixed-c.N*tiles*c.peripheral
    print("first N beating SRAM footprint", int(nonrepeated//delta)+1 if delta > 0 else "none")
    print("last N in die budget", (c.budget-nonrepeated)//(c.d**2*c.b*c.cell + tiles*c.peripheral))
    print("max resident r", max(r for r in range(1, c.d+1)
                                if geometry(replace(c, r=r))[4] <= c.cap))
    print("useful TMAC/s/mm2", show(Q(c.N*geometry(c)[1]*1000,1)/(p.ns*a)))
    print("resident weights/mm2", show(c.N*c.d**2*10**6/a))
    print("peak local TB/s", show(Q(c.parallel*c.tile*3, c.shot*1000)))
    boundary("converter = local core at T", (c.adc+c.dac)/c.bulk)
    boundary("converter = all non-converter tile energy at T",
             ((c.adc+c.dac)-24*c.sram/c.phases)/c.bulk)
    stress = replace(c,tile=16,phases=4,adc=64,dac=16)
    boundary("16x16 four-phase routed conv tie pJ", bounds(stress,gpu(stress,True))[0])
    boundary("routed tie at peak port shot ns",
             (gpu(c,True).ns-components(c)[1].ns-c.switches*components(c)[2].ns)
             /(c.N*ceil(Q(live,c.parallel))*c.phases))
    # Reuse only changes GPU weight traffic. Time is amortized per token.
    h = gpu(c, True)
    common = c.N*geometry(c)[1]*c.mac
    if p.pj > common:
        boundary("routed GPU reuse at dynamic tie", (h.pj-common)/(p.pj-common))
    if p.ns > Q(c.N*geometry(c)[1],c.gpu_rate):
        boundary("routed GPU reuse at time tie", Q(c.N*geometry(c)[1]*c.b,c.gpu_bw)/p.ns)
    for tag, change in (
        ("rank1", dict(r=1)), ("rank15", dict(r=15)), ("half N", dict(N=16)),
        ("half d", dict(d=2048)), ("quarter active", dict(s=Q(3, 4))),
        ("no skipping", dict(s=0)), ("dispersed", dict(fill=1-c.s)),
        ("refresh every token", dict(switches=1)), ("GPU reuse 64", dict(reuse=64)),
        ("small T", dict(tile=32)), ("large T", dict(tile=256)),
        ("4 phases", dict(phases=4)), ("digital proxy, same shot", dict(adc=0, dac=0)),
        ("corner A", dict(cell=Q(4,1000), bulk=Q(1,100), hbm=5, sram=Q(1,10), mac=Q(1,20))),
        ("corner B", dict(cell=Q(2,100), bulk=Q(1,10), hbm=10, sram=Q(1,2), mac=Q(1,5))),
        ("converter stress", dict(tile=16, phases=4, adc=64, dac=16))):
        row(tag, replace(c, **change))
    # Net contribution excluding fixed respin cost. Energy-only is a separate case.
    respin, margin, usd_kwh = 10**7, Q(1,10**6), Q(1,10)
    savings = (gpu(c).pj-p.pj)/10**12 * usd_kwh / 3600000
    print("strictly profitable tokens/version at $1/M", respin//margin+1,
          "energy alone vs dense", respin//savings+1 if savings > 0 else "never")


def mixed(f):
    return f(0, 0) + f(1, 1) - f(0, 1) - f(1, 0)


def hermitian(u, v):
    return u[0]*v[0]+u[1]*v[1], u[0]*v[1]-u[1]*v[0]


def rotate(u):
    return (3*u[0]-4*u[1])/Q(5), (4*u[0]+3*u[1])/Q(5)


def algebra():
    # Two series conductances 2 and 3. Eliminate the interior, then
    # ground the right port. Unit current gives R_eff, unit voltage gives G.
    g = 2-Q(2**2, 2+3)
    require(g == Q(6, 5) and 1/g == Q(1, 2)+Q(1, 3), "DtN")
    # A=diag(g,2), U=(1,2), V=(3,-1), C=4. Test both basis vectors.
    schur = 4 + 3/g - 1
    det = (g+Q(3, 4))*Q(3, 2) + Q(3, 8)
    require(det == 2*g*schur/4, "determinant lemma")
    for x, y in ((1, 0), (0, 1)):
        z = (3*x/g - y/Q(2))/schur
        a, b = x/g - z/g, y/Q(2) - z
        require((g*a+(3*a-b)/4, 2*b+(3*a-b)/2) == (x, y), "Woodbury solve")
    require(mixed(lambda i, j: 7*i-5*j+1) == 0, "additive score")
    require(mixed(lambda i, j: i+j-2*i*j) == mixed(lambda i, j: i ^ j) == -2,
            "bilinear XOR")
    u, v = (1, 2), (4, -3)
    require(hermitian(rotate(u), rotate(v)) == hermitian(u, v), "common phase")
    print("Exact algebra: DtN, determinant, Woodbury, XOR, paired rotation passed")


def verify():
    """Positive fixtures followed by deliberate input and output corruptions."""
    c = Case()
    g = gpu(c, True)
    p = passive(c)
    require(tax(4, Q(8), Q(1,5), Q(1,10)) == (40, 320, Q(107,3)), "tax")
    require(geometry(c) == (1024, 2097152, 128, 65600, 2168832*8), "geometry")
    require(g == Cost(Q(5402263552,5), Q(262144,75)), "GPU units")
    require(p == Cost(Q(412267264,25), Q(282128,125)), "fabric units")
    require(areas(c)[0] == Q("24563251.2"), "area")
    ungated = components(replace(c,s=0))[0]
    require(live_limits(c, ungated) == (949,896), "ungated bounds")
    for n in (896,897,949,950):
        candidate = passive(replace(c, s=1-Q(n,1024)))
        require((candidate.pj < ungated.pj) == (n <= 949), "ungated energy")
        require((candidate.ns < ungated.ns) == (n <= 896), "ungated time")
    require(cmin(8) == 16*cmin(6) and 81 < cmin(8)*10**15 < 82, "noise")
    require(areas(replace(c,N=17))[0] > areas(replace(c,N=17))[1] and
            areas(replace(c,N=18))[0] < areas(replace(c,N=18))[1], "area boundary")
    require(geometry(replace(c,r=15))[4] <= c.cap < geometry(replace(c,r=16))[4],
            "rank boundary")
    conv, _, freq = bounds(c, g)
    for delta in (-1, 0, 1):
        plus = passive(replace(c, switches=freq + Q(delta,10**6)))
        require((plus.ns-g.ns)*10**6 == delta*components(c)[2].ns, "time tie")
        plus = passive(replace(c, adc=conv-c.dac+delta))
        require(plus.pj-g.pj == delta*524288, "energy tie")
    _, limit = live_limits(c, g)
    require(limit == 224, "wave count")
    for n in (limit, limit+1):
        require((passive(replace(c, fill=Q(128,n))).ns < g.ns) == (n == limit), "wave tie")
    require(passive(replace(c,phases=4)).ns > g.ns, "phase stress")
    require(passive(replace(c,tile=16,phases=4,adc=64,dac=16)).pj > g.pj,
            "converter stress")
    require(gpu(replace(c,reuse=109), True).pj > p.pj >
            gpu(replace(c,reuse=110), True).pj, "GPU reuse tie")
    algebra()
    # Reuse calibration checks against mutations. Unrelated exceptions fail the run.
    rejected = []

    def reject(label, check, expected):
        try:
            check()
        except ValueError as exc:
            if str(exc) != expected:
                raise
            rejected.append(label)
        else:
            raise RuntimeError("missed planted fault: "+label)

    def fixture(x, golden):
        require(x == golden, "fixture")

    reject("ragged tile", lambda: passive(replace(c,tile=127)), "geometry")
    reject("adapter spill", lambda: passive(replace(c,r=16)), "SRAM overflow")
    reject("impossible fill", lambda: passive(replace(c,fill=Q(1,9))), "occupancy")
    reject("bytes as bits", lambda: fixture(gpu(replace(c,gpu_bw=4800), True),g), "fixture")
    reject("free conversion", lambda: fixture(passive(replace(c,adc=0,dac=0)),p), "fixture")
    reject("free reload", lambda: fixture(passive(replace(c,switches=0)),p), "fixture")
    reject("area scales with activity", lambda: fixture(areas(c)[0],
           areas(c)[2] + (1-c.s)*c.N*c.d**2*c.b*c.cell), "fixture")
    reject("linear C scaling", lambda: fixture(2*cmin(6),cmin(7)), "fixture")
    reject("additive XOR", lambda: fixture(mixed(lambda i,j: i+j),-2), "fixture")
    reject("unpaired RoPE", lambda: fixture(hermitian(rotate((1,2)),(4,-3)),
           hermitian((1,2),(4,-3))), "fixture")
    require(len(rejected) == 10, "mutation count")
    print("PASS: 10/10 planted faults caught:", ", ".join(rejected))


if __name__ == "__main__":
    verify()
    factors()
    crossover(Case())
