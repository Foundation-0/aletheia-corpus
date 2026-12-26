# Foundation · The search for a law of intelligence

**Can the same physics that organizes matter also explain how a system learns, remembers and changes its mind?**

Foundation is the mathematical backbone and open laboratory of [Coherence Lattice](https://coherence.greenloom.org/). We study networks of oscillators whose connections change as they interact. An experience can end, the oscillators can fall quiet, and the pattern of connections can still change how the network responds next time. We want to know when that trace becomes useful knowledge, when it disappears, and what it costs to keep.

The [Lean 4 library](generated/registry.yaml) contains **3,637 machine-checked proofs**. A result about a single connection can become a premise in a proof about a whole network. Lean checks each inference, so researchers working on memory, geometry or molecular structure can see exactly which assumptions they share and where their models diverge.

The [experimental record](experiments/README.md) shows what happened when we put those ideas to the test. We keep the questions, runnable models, comparisons, raw results, independent reviews and failed attempts together. You can follow an idea from its first equation to the experiment that made us reconsider it.

[Explore the experiments](#explore-the-experiments) · [Check a proof](#check-a-proof) · [Run a learning experiment](#teach-an-oscillator-network) · [Open problems](OPEN_PROBLEMS.md) · [Contribute](CONTRIBUTING.md)

## The conjecture

**HYPOTHESIS** · We call our proposed organizing principle **Coherence Ascent**. Picture clocks connected by adjustable links. The clocks pull on each other. Their relative timing strengthens or weakens the links, changing how strongly they pull next time. We call this feedback a **living lattice**. The physical model uses no neural networks. Holding the links fixed gives us a control for testing what their ability to change contributes.

Coordination has a price. A stronger link can help two clocks move together, but maintaining it costs more. We can [prove under specific conditions](#check-a-proof) that the network's weighted agreement minus that cost never decreases. A roomful of clocks can still agree on the wrong time. Whether a network learns anything useful requires a test with an answer independent of its own agreement.

Our [long-term aim](VISION.md) is a machine that learns throughout your life, runs on hardware you own and leaves you in control of what it remembers. The [Intelligence Conjecture](https://coherence.greenloom.org/INTELLIGENCE_CONJECTURE.md) sets out the larger scientific question.

## What a proof buys us

Imagine three clocks ticking together and a fourth nearly opposite them, connected to the group by one weak link. Can the group bring the outsider back into time before the link fades?

**PROVEN (Lean 4)** · In [a four-clock model](Foundation/Rung0_Substrate/FullPawCapture.lean#L875), the weak link tends to zero under the local learning rule for the specified starting conditions. Keeping the total strength fixed also fails on its own. Temporarily redistributing that same budget to protect connectivity buys enough time for the clocks to draw closer. Once the support is removed, the original local rule keeps the link alive and all four clocks synchronize.

The proof builds on [which link matters most](Foundation/Rung0_Substrate/PawFiedlerRedistribution.lean), [how to redistribute strength without creating it](Foundation/Rung0_Substrate/MetricPawAscent.lean), and [when a weak link starts growing](Foundation/Rung0_Substrate/PawConnectivityThreshold.lean). You can inspect the exact starting conditions and update rules. Whether this mechanism helps a larger system retain a rare experience remains open.

## Explore the experiments

Pick a question. The links lead to the study materials, including controls and counterexamples. Each result has its own scope and evidence level.

| Research question | Where to start |
| --- | --- |
| **Learning from reward** · Can a network discover the right action from a noisy cue and a reward alone? | [Run the example below](#teach-an-oscillator-network) · [Organism studies](experiments/lm_core/organism/studies/) · [Results and failures](experiments/lm_core/organism/RESULTS.md) |
| **Memory and replay** · Can we reproduce a saved organism's decisions before changing what it remembers? | [Replay protocol and code](experiments/lm_core/organism/studies/d1225_replay/replay.py) · [Follow-up report](experiments/lm_core/organism/studies/d1225_replay/followup_report.txt) |
| **Binding** · Can a network settle into a pattern that satisfies several relationships at once? | [Constraint experiment](experiments/ep_kuramoto/binding_by_relaxation.py) · [Comparison against a reservoir](experiments/ep_kuramoto/binding_reservoir_null_results.json) |
| **Learning across time** · Can noise help a later error tell us which earlier connection to change? | [Learning experiment](experiments/ep_vehicle/basin_credit_test.py) · [Recorded results](experiments/ep_vehicle/basin_credit_results_full.json) |
| **Persistent structure** · After an external drive stops, what traces remain in a lattice? | [Driven lattice experiments and fixed-link controls](experiments/lm_core/theory/driven_lattice/README.md) |
| **Waves and materials** · How do equations for wave motion translate into a structure we can fabricate? | [Acoustic lattice design and geometry checks](experiments/lattice_physics/exp_lp025_zero_kleinman_analog_gr_cad.py) · [Physics ledger](experiments/lattice_physics/README.md) |
| **Chemical bonding** · What changes when the bonds in a molecular model can adjust during a reaction? | [Formal model](Foundation/Rung2_Matter_3D/LivingCovalentBondingAndReactionPathwayGeometry.lean) · [Simulation](experiments/lattice_physics/exp_lp096_living_covalent_bonding_and_cgc.py) · [Results](experiments/lattice_physics/results/exp_lp096_results.json) |
| **Protein folding** · How well do simulated folds match measured structures when the model receives only the sequence? | [Peptide geometry](Foundation/Rung3_Biology/LivingPeptideCliffordRotorsAndKineticAnnealing.lean) · [Blind tests](experiments/lattice_physics/exp_lp099_living_pdb_protein_folding.py) · [Results including the failed G08 check](experiments/lattice_physics/results/exp_lp099_results.json#L101509) |

**Search the [experiment registry](experiments/README.md#search-the-registry)** by study identifier, filename or registered question. For example, run `python3 -I -S scripts/experiments.py --search d313` from the repository root to find a [claim withheld after a control failed](#read-the-research-record). The search uses Git and Python and runs no experiments.


## Geometry of Number · Riemann and Euler

**Can perfect agreement hide a difference?** Give each number a clock and represent multiplication by adding turns. When every hand points to midnight, every correct product fits. Every wrong answer fits too.

Riemann asks whether changing bonds can retain a trace after the hands return to the same position, and which nudge could reveal it. Euler asks which missing products would distinguish two possible inventories. Could a symbol that seems to be a basic ingredient be another symbol's square?

The [Platonic Manifolds project](https://github.com/project-89/platonic-manifolds) explores related geometry. Here you can inspect the [bond energy](Foundation/Rung0_Substrate/MotherPrimitive.lean), its [connection to phase models](Foundation/Rung0_Substrate/MotherSpine.lean) and the [living bond law](Foundation/Rung0_Substrate/Spine.lean). The [Foundation registry](generated/registry.yaml) identifies exactly which results are included in this checkout.

## Check a proof

**PROVEN (Lean 4)** · In [joint_coherence_ascent](Foundation/Rung0_Substrate/JointCoherenceAscent.lean#L222), the phases move while the bonds strengthen or weaken. The proof gives each kind of motion its own nonnegative contribution to the rate of change of free coherence capital.

The theorem concerns a finite graph of unit-amplitude oscillators with the same natural frequency, positive bonds and the specified deterministic phase and bond laws. It does not establish that a noisy machine learns, that a simulation with large time steps is stable, or that intelligence follows from increasing capital.

- **Read it** · Start with [the two primitives](Foundation/Rung0_Substrate/Primitives.lean), follow the [joint calculation](Foundation/Rung0_Substrate/JointCoherenceAscent.lean), then inspect [how the graph energy matches the underlying model](Foundation/Rung0_Substrate/SpineCoherenceAscent.lean).
- **Explore it** · The [interactive proof explorer](https://coherence.greenloom.org/lean/) offers another route through the mathematics. Its published snapshot may differ from your checkout.
- **Verify it** · Follow the [Lean build instructions](CONTRIBUTING.md#verify-the-mathematics). The [compiled registry](generated/registry.yaml) records each declaration, status and axiom basis. The [bridge audit](generated/BRIDGE_AUDIT.md) describes its relationship to the underlying laws.

The [registry](generated/registry.yaml) lists **3,638 entries**. Lean checked 3,637 proofs, and [one imported value](Foundation/Rung1_EM_2D/Critical.lean) is explicitly marked as assumed. The audit found no `sorry` placeholders and only the [standard allowlisted axioms](AXIOM_ALLOWLIST.txt). The larger conjecture remains open.

## Teach an oscillator network

Give the [Resonant Organism](experiments/lm_core/organism/README.md) a noisy cue, let it choose an action, then tell it only whether that action earned a reward. After training, switch learning off and ask again. Can the network answer on a new presentation of each cue?

Run this from the repository root with Python, NumPy and Numba. [Set up an environment](CONTRIBUTING.md#run-a-small-replication) if needed.

```sh
python3 - <<'PY'
import sys

sys.path[:0] = ["experiments", "experiments/lm_core/nursery_gate_v0"]
import numpy as np
from lm_core.organism import Organism
from world1 import make_bandit_world

world = make_bandit_world(241)
organism = Organism(world.action_codes, seed=241, selection="screen", beat=True)

rng = np.random.default_rng(7)
order = [c for c in world.cues("A") for _ in range(48)]
rng.shuffle(order)
for c in order:
    cue, mask = world.present(c, rng, 1)
    organism.learn_from_reward(cue[0], mask[0], lambda a: world.reward(c, a))

ev = np.random.default_rng(8)
for c in world.cues("A"):
    cue, mask = world.present(c, ev, 1)
    r = organism.respond(cue[0], mask[0], learn=False, rng=ev)
    print(f"cue {c}: answered {r.action}, correct {world.rule[c]}, home {r.register}")
PY
```

Compare `answered` with `correct`. With these seeds, the reference run matched all six cues. This demonstration uses a computed ranking to select a memory register. It tests familiar cues with new noise and one training seed. For a harder question, compare the [physical selection and key-writing controls](experiments/lm_core/organism/README.md#choices-you-can-make) using the same cues and tuning budget.

## Read the research record

A result that changes our minds is worth preserving. In [study d313](experiments/lm_core/organism/RESULTS.md#3-selected-preregistered--registered-failures-recorded-as-they-fell), the organism passed its task tests, but a shuffled control scored too well. The team withheld the claim. You can trace the decision through the [design log](experiments/lm_core/nursery_gate_v0/v15/DESIGN.md) and [chronological ledger](experiments/lm_core/organism/LEDGER.md).

| Question | Where to look |
| --- | --- |
| What follows from the equations? | [Lean library](Foundation.lean) · [Clifford formulation](Foundation/Rung0_Substrate/CliffordMotherPrimitive.lean) · [Architecture](docs/architecture/ARCHITECTURE.md) |
| What can an organism learn? | [Living Mind](docs/research/LIVING_MIND.md) · [Results and failures](experiments/lm_core/organism/RESULTS.md) · [Experiments](experiments/README.md) |
| How far do the models reach in physics? | [Lattice physics](experiments/lattice_physics/README.md) · [A geometry theorem](Foundation/Rung2_Matter_3D/LivingStiefelManifoldPeriodicTableAndCouplingAtlas.lean) · [Its separate simulation](experiments/lattice_physics/exp_lp095_periodic_table_stiefel_settling.py) · [Recorded output](experiments/lattice_physics/results/exp_lp095_results.json) |
| What changed, and why? | [Research decisions](program/events/) · [Work in progress](generated/program_status.md) · [Corrections](docs/ERRATA_2026-07-09.md) · [Documentation map](docs/README.md) |

**PROVEN (Lean 4)** and **ALGEBRAIC IDENTITY** describe mathematical evidence. **MEASURED (Audited)** and **PRELIMINARY / EXPLORATORY** distinguish kinds of experimental evidence. **HYPOTHESIS** marks a proposal. **FALSIFIED / RETIRED** keeps rejected ideas visible. Historical notes describe the state of knowledge when written. Check the linked evidence and later corrections before citing a claim.

## Find your way around

| If you want to… | Start here |
| --- | --- |
| Understand the research direction | [Vision](VISION.md) · [Roadmap](docs/roadmap/ROADMAP_BEGINNING_TO_MIND.md) · [Open problems](OPEN_PROBLEMS.md) |
| See what is established today | [Proof registry](generated/registry.yaml) · [Program status](generated/program_status.md) · [Living Mind status](generated/living_mind_status.md) |
| Find a study, control or failed run | [Search experiments](experiments/README.md#search-the-registry) · [Experiment registry](experiments/registry.json) · [Agent guide](AGENTS.md) |
| Reproduce or challenge a result | [Experiments](experiments/README.md) · [Numerical checks](certs/) · [Papers](papers/) · [Contributing](CONTRIBUTING.md) |
| Follow a review | [Research decisions](program/events/) · [Review collections](docs/reviews/) · [Wave 30 transcripts](reviews/) |

The [June scaffold ledger](docs/archive/SCAFFOLD_STATUS.md) and [July synthesis](docs/archive/STATE.md)
are historical snapshots from 2026. Older research records cite their original root paths.
For current counts, use the generated reports above, including when an older
guide quotes a different total.

## Take part

Bring a proof, a failed reproduction, a question or a clearer explanation. [Open an issue](https://github.com/project-89/Foundation/issues/new) or [submit a change](CONTRIBUTING.md). To find collaborators across projects, visit [Coherence Lattice](https://coherence.greenloom.org/contribute/).

[Mission](https://coherence.greenloom.org/mission/) · [Research methods](docs/METHODOLOGY.md) · [Stewardship](docs/governance/STEWARDSHIP.md) · [Agent guide](AGENTS.md) · [Licenses](LICENSE) · [Cite Foundation](CITATION.cff)
