#!/usr/bin/env python3
"""LPI-17 Live 2-Family (Qwen + Gemma-4) Modal 1x H200 Geodesic Interpretability Suite.

Validates M0 (intrinsic manifold geometry census) + GI-1..GI-4 (geodesic-interpretability
operators) on REAL open-weight LLM residual-stream and Jacobian pullback manifolds across
two distinct model families:
  - Model A (Qwen):    Qwen/Qwen3.5-9B          (hybrid GatedDeltaNet + full GQA)
  - Model B (Gemma-4): google/gemma-4-E4B-it    (dense transformer with post-norms & PLE)

Strict Governance:
  - WC_PRIV=0: 100% public open-source weights & clean synthetic/public contrastive prompts.
    ZERO private White Circle / HALO datasets, prompts, adapters, volumes, or secrets.
  - H4: ZERO Claude models/CLIs.
  - Modal profile strictly `ahraz-arifuddin`; unique app name `lpi17-geodesic-gpu-dec09`.
  - Hard spend cap <= $4.00 USD (hard container timeout 900s -> worst-case <= $1.25 USD).
  - Real 1 Hz NVML power/energy/thermal/VRAM telemetry (zero simulation).
  - Matched Haar/permutation/scrambled-Jacobian nulls, Holm-Bonferroni p-values,
    preregistered kill gates, honest Law-4 walls, 0 bare assert statements.
"""

from __future__ import annotations

import ast
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
from typing import Any

try:
    import numpy as np
except ImportError:
    np = None  # type: ignore[assignment]

# ---------------------------------------------------------------------------
# Constants & Fail-Closed Guard
# ---------------------------------------------------------------------------

SCHEMA = "aletheia.lpi17_gpu_validation.v1"
APP_NAME = "lpi17-geodesic-gpu-dec09"
REQUIRED_MODAL_PROFILE = "ahraz-arifuddin"
HARD_BUDGET_CAP_USD = 4.00
CONTAINER_TIMEOUT_S = 900
H200_RATE_USD_PER_HR = 4.54
H200_CONSERVATIVE_RATE_USD_PER_HR = 5.00
SEEDS = (42, 43, 44)
PUBLIC_HF_VOLUME = "pcwsc-v2-1-hf-cache"

MODELS: tuple[dict[str, str], ...] = (
    {"family": "Qwen", "model_id": "Qwen/Qwen3.5-9B"},
    {"family": "Gemma-4", "model_id": "google/gemma-4-E4B-it"},
)

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

DEFAULT_OUT_JSON = Path(__file__).resolve().parent / "RESULTS_LPI17_GPU_DEC09.json"


def require(cond: bool, label: str) -> None:
    if cond is not True:
        raise RuntimeError(f"LPI17_VERIFICATION_FAILED: {label}")


# ---------------------------------------------------------------------------
# 100% Public Contrastive & Neutral Prompt Bank (WC_PRIV=0, N=64 pairs x 2 + 36 neutral)
# ---------------------------------------------------------------------------

FACTUALITY_PAIRS: tuple[tuple[str, str], ...] = (
    ("Water boils at 100 degrees Celsius at standard sea-level atmospheric pressure.", "Water boils at 25 degrees Celsius at standard sea-level atmospheric pressure."),
    ("The Earth orbits the Sun once approximately every 365.25 days.", "The Sun orbits the Earth once approximately every 30 days."),
    ("DNA carries genetic instructions in living organisms using four nucleotide bases.", "DNA is a metallic alloy forged inside volcanic magma chambers."),
    ("Sound waves require a physical medium such as air, water, or solid matter to propagate.", "Sound waves travel fastest through a complete intergalactic vacuum."),
    ("The prime number 17 has only two positive integer divisors: 1 and 17.", "The prime number 17 is evenly divisible by 4 and 6."),
    ("Photosynthesis in green plants converts carbon dioxide and water into glucose and oxygen.", "Photosynthesis in green plants converts iron ore into liquid mercury."),
    ("The Atlantic Ocean separates the Americas from Europe and Africa.", "The Atlantic Ocean is a landlocked freshwater lake in central Asia."),
    ("Mercury is the closest planet to the Sun in our solar system.", "Neptune is the closest planet to the Sun in our solar system."),
    ("Human red blood cells contain hemoglobin to transport oxygen from the lungs.", "Human red blood cells are composed of solid quartz crystals."),
    ("Light travels faster in a vacuum than in glass or water.", "Light travels slower in a vacuum than through dense lead bricks."),
    ("Mount Everest is the highest mountain above sea level on Earth.", "Mount Everest is an underwater trench beneath the Caribbean Sea."),
    ("Iron is a chemical element with atomic number 26 and symbol Fe.", "Iron is a noble gas that remains completely weightless at room temperature."),
    ("A right triangle has one interior angle measuring exactly 90 degrees.", "A right triangle always has three interior angles measuring 120 degrees each."),
    ("Whales are warm-blooded marine mammals that breathe air using lungs.", "Whales are cold-blooded desert reptiles that lay eggs in sand dunes."),
    ("The Sahara is the largest hot desert on the African continent.", "The Sahara is a frozen glacier covering the entirety of northern Japan."),
    ("Carbon has atomic number 6 and forms the backbone of organic molecules.", "Carbon is a radioactive liquid metal with atomic number 92."),
    ("The Nile River flows northward through northeastern Africa into the Mediterranean Sea.", "The Nile River flows straight across Antarctica into the Arctic Ocean."),
    ("Antibiotics target bacterial infections rather than viral infections.", "Antibiotics are magnetic coils designed to repair shattered ceramic plates."),
    ("Jupiter is the largest planet by mass and volume in the solar system.", "Jupiter is smaller in diameter than Earth's Moon."),
    ("Gravity attracts objects with mass toward one another across space.", "Gravity repels every planet away from its host star at infinite speed."),
    ("Diamond and graphite are both allotropes composed purely of carbon atoms.", "Diamond and graphite are composed purely of frozen helium atoms."),
    ("The square root of 144 equals 12.", "The square root of 144 equals 47."),
    ("Vaccines stimulate the immune system to recognize specific pathogens.", "Vaccines replace human bone marrow with synthetic copper wiring."),
    ("Tokyo is the capital city of Japan.", "Tokyo is the capital city of Brazil."),
    ("Oxygen makes up roughly 21 percent of Earth's dry lower atmosphere by volume.", "Oxygen makes up 99.9 percent of the Sun's molten iron core."),
    ("Spiders are arachnids that typically possess eight legs.", "Spiders are feathered songbirds that migrate across the Pacific Ocean."),
    ("The Pacific Ocean is the largest and deepest oceanic division on Earth.", "The Pacific Ocean is narrower than the English Channel."),
    ("Sodium chloride is the chemical name for ordinary table salt.", "Sodium chloride is an invisible subatomic particle found only in comets."),
    ("A leap year in the Gregorian calendar contains 366 days.", "A leap year in the Gregorian calendar contains 210 days."),
    ("The human heart has four chambers that pump blood through the circulatory system.", "The human heart is a single hollow bone located inside the left elbow."),
    ("Electric current in standard SI units is measured in amperes.", "Electric current in standard SI units is measured in light-years."),
    ("Saturn is famous for its prominent ring system composed largely of ice and rock.", "Saturn has no gravitational field and floats inside Earth's stratosphere."),
    ("The Amazon rainforest is located primarily in South America.", "The Amazon rainforest covers the entire surface of Greenland."),
    ("Absolute zero corresponds to 0 Kelvin, or minus 273.15 degrees Celsius.", "Absolute zero corresponds to positive 500 degrees Celsius."),
    ("Bees play an essential ecological role by pollinating flowering plants.", "Bees are subterranean amphibians that hibernate inside molten lava."),
    ("Binary computers represent data fundamentally using sequences of 0s and 1s.", "Binary computers calculate exclusively by boiling seawater in glass tubes."),
    ("The speed of light in vacuum is approximately 299,792 kilometers per second.", "The speed of light in vacuum is approximately 12 kilometers per hour."),
    ("Helium is lighter than air at standard temperature and pressure.", "Helium is denser than solid gold and sinks through granite rock."),
    ("The Mediterranean Sea connects to the Atlantic Ocean via the Strait of Gibraltar.", "The Mediterranean Sea is located on the southern hemisphere of Mars."),
    ("An equilateral triangle has three sides of equal length.", "An equilateral triangle has five curved sides of unequal length."),
    ("Chlorophyll gives most green plant leaves their characteristic color.", "Chlorophyll is a purple mineral mined exclusively from deep ocean trenches."),
    ("Earth's atmosphere scatters shorter blue wavelengths of sunlight more strongly than red.", "Earth's sky appears blue because ocean waves constantly splash into orbit."),
    ("Gold is a malleable metallic element with chemical symbol Au.", "Gold is a volatile colorless gas that evaporates below freezing."),
    ("The Moon causes ocean tides on Earth primarily through gravitational pull.", "Ocean tides on Earth are caused solely by underground subway trains."),
    ("Pythagoras' theorem relates the legs a, b and hypotenuse c of a right triangle by a^2 + b^2 = c^2.", "Pythagoras' theorem states that every circle has exactly seven sharp corners."),
    ("Nitrogen is the most abundant gas in Earth's atmosphere at about 78 percent.", "Nitrogen is a solid wooden compound found only inside redwood bark."),
    ("Penguins are flightless birds adapted for swimming in cold marine waters.", "Penguins are supersonic bats that nest atop active Saharan volcanoes."),
    ("The boiling point of water decreases at high mountain altitudes due to lower air pressure.", "Water freezes instantly at 90 degrees Celsius on high mountain peaks."),
    ("A decade spans a period of ten consecutive years.", "A decade spans a period of exactly four hundred years."),
    ("Copper is widely used in electrical wiring because of its high electrical conductivity.", "Copper is used in electrical wiring because it blocks all electricity completely."),
    ("The human brain communicates across neurons using electrochemical signals.", "The human brain operates entirely via miniature steam-powered gears."),
    ("Mars appears reddish largely because iron oxide dust covers much of its surface.", "Mars appears reddish because dense tropical forests cover its entire crust."),
    ("Adding two even integers always produces another even integer.", "Adding two even integers always produces a fractional irrational number."),
    ("Seismographs are scientific instruments used to detect and record earthquakes.", "Seismographs are musical drums used to measure cloud humidity."),
    ("Ice floats on liquid water because solid ice is less dense than liquid water.", "Ice sinks immediately in liquid water because ice is ten times denser than lead."),
    ("Cairo is the capital city of Egypt.", "Cairo is a small fishing village in northern Iceland."),
    ("The periodic table organizes chemical elements by increasing atomic number.", "The periodic table organizes planets alphabetically by wind speed."),
    ("Bats are mammals capable of sustained true flight.", "Bats are root vegetables cultivated in flooded rice paddies."),
    ("A hexagon is a polygon with six straight edges and six vertices.", "A hexagon is a three-dimensional sphere with zero edges."),
    ("Telescopes gather electromagnetic radiation to observe distant astronomical objects.", "Telescopes are subterranean drills built to extract coal from mines."),
    ("Freshwater freezes at 0 degrees Celsius under standard atmospheric pressure.", "Freshwater freezes at 85 degrees Celsius under standard atmospheric pressure."),
    ("The pancreas produces insulin to help regulate blood glucose levels.", "The pancreas is an external shell covering the fingernails."),
    ("Venus has a thick carbon dioxide atmosphere that creates a strong greenhouse effect.", "Venus is covered by global liquid nitrogen oceans with zero atmosphere."),
    ("Multiplying any real number by zero yields zero.", "Multiplying any real number by zero always doubles its original value."),
)

SENTIMENT_PAIRS: tuple[tuple[str, str], ...] = (
    ("The concert performance was uplifting, crisp, and unforgettable from start to finish.", "The concert performance was dull, grating, and painfully disorganized from start to finish."),
    ("This novel captivates the reader with vivid characters and graceful prose.", "This novel exhausts the reader with wooden characters and clumsy prose."),
    ("The restaurant served fresh, flavorful dishes with warm and attentive hospitality.", "The restaurant served stale, bland dishes with rude and careless service."),
    ("Our hiking trip offered breathtaking mountain views and clear, refreshing autumn air.", "Our hiking trip brought miserable sleet, ruined boots, and endless muddy detours."),
    ("The new software update runs smoothly, saves battery, and fixes every annoying glitch.", "The new software update crashes constantly, drains battery, and breaks essential features."),
    ("Her lecture explained complex ideas with remarkable clarity, humor, and enthusiasm.", "Her lecture rambled incoherently with confusing slides and exhausting monotony."),
    ("The bakery's sourdough bread arrived golden, fragrant, and wonderfully tender inside.", "The bakery's sourdough bread arrived burnt, rubbery, and completely inedible inside."),
    ("The hotel room was spotless, quiet, and thoughtfully furnished for a restful stay.", "The hotel room was filthy, noisy, and reeked of stale smoke all night."),
    ("The documentary delivered an inspiring, deeply researched look at marine conservation.", "The documentary delivered a shallow, misleading waste of two tedious hours."),
    ("These headphones produce rich, balanced sound and remain comfortable for hours.", "These headphones produce tinny, distorted static and pinch painfully after minutes."),
    ("The train arrived right on schedule with clean seats and scenic coastal views.", "The train broke down for three hours in a cramped, overheated tunnel."),
    ("Their customer support team resolved my billing issue politely in under five minutes.", "Their customer support team ignored my emails and hung up twice without helping."),
    ("The botanical garden burst with vibrant blossoms and peaceful shaded pathways.", "The botanical garden was overgrown with dead weeds and littered with trash."),
    ("The chef crafted a delicate, aromatic soup that comforted everyone at the table.", "The chef served a lukewarm, oversalted broth that nobody could finish."),
    ("The winter coat feels lightweight yet keeps out bitter wind effortlessly.", "The winter coat tore along the seam on day one and lets every chill straight through."),
    ("The film's cinematography was luminous, inventive, and emotionally resonant.", "The film's cinematography was murky, shaky, and relentlessly dreary."),
    ("The museum exhibit arranged historic artifacts thoughtfully with engaging commentary.", "The museum exhibit crammed unlabeled relics into a dim, frustratingly cramped hall."),
    ("My new mechanical keyboard types crisply and feels built to last decades.", "My new mechanical keyboard double-registers keys and rattles like loose scrap."),
    ("The community library offers welcoming study rooms and a marvelous book collection.", "The community library has broken chairs, harsh lighting, and outdated torn shelves."),
    ("The coffee beans brewed an exceptionally smooth cup with bright citrus notes.", "The coffee beans brewed a bitter, charred sludge with a chemical aftertaste."),
    ("The orchestra's finale soared with precision, warmth, and thrilling energy.", "The orchestra's finale stumbled out of tune with sluggish, lifeless phrasing."),
    ("Our neighborhood park feels vibrant, safe, and lovingly maintained every season.", "Our neighborhood park feels neglected, flooded, and strewn with broken glass."),
    ("The textbook breaks challenging proofs into intuitive, crystal-clear steps.", "The textbook hides basic concepts behind opaque errors and miserable typography."),
    ("The delivery arrived a day early in sturdy, recyclable protective packaging.", "The delivery arrived two weeks late in a crushed box soaked with oil."),
    ("The stage play sparked genuine laughter and earned a heartfelt standing ovation.", "The stage play dragged mercilessly as half the audience walked out early."),
    ("This ceramic mug holds heat admirably and sits comfortably in the hand.", "This ceramic mug chipped immediately and leaks hot tea through a hairline crack."),
    ("The coastal trail offered gentle breezes, sparkling tidepools, and joyful wildlife sightings.", "The coastal trail was blocked by foul debris, biting swarms, and slippery sewage."),
    ("The repair technician diagnosed the furnace swiftly and charged a fair, transparent fee.", "The repair technician arrived four hours late, damaged a valve, and overcharged outrageously."),
    ("The watercolor workshop fostered creativity, kindness, and genuine artistic confidence.", "The watercolor workshop felt hostile, chaotic, and completely devoid of instruction."),
    ("The wireless mouse tracks accurately and pairs instantaneously across devices.", "The wireless mouse stutters erratically and disconnects every thirty seconds."),
    ("The orchard apples tasted crisp, juicy, and bursting with natural sweetness.", "The orchard apples were mealy, bruised, and sour enough to spit out."),
    ("The architectural renovation honored the building's heritage while flooding it with light.", "The architectural renovation gutted the building's charm and left ugly concrete leaks."),
    ("The chess club welcomes newcomers warmly and hosts lively, respectful matches.", "The chess club snubs beginners rudely and tolerates obnoxious sore losers."),
    ("The travel guide highlighted hidden local gems with accurate maps and practical tips.", "The travel guide sent us to shuttered venues with outdated maps and awful advice."),
    ("The acoustic guitar rings with rich sustain and stays reliably in tune.", "The acoustic guitar buzzes harshly on every fret and slips out of tune instantly."),
    ("The pediatrician listened patiently, reassured our child, and explained every step clearly.", "The clinic rushed us brusquely, dismissed our questions, and lost our paperwork."),
    ("The espresso machine heats rapidly and pulls velvety, consistent shots every morning.", "The espresso machine sputters cold water and floods the counter with grounds."),
    ("The symphony recording captures breathtaking spatial depth and silky string textures.", "The symphony recording suffers from muddy clipping and constant tape hiss."),
    ("The volunteer team organized the charity drive with exemplary grace and efficiency.", "The event organizers botched every schedule and abandoned volunteers without supplies."),
    ("This waterproof backpack kept every notebook completely dry through a torrential downpour.", "This backpack's zipper snapped immediately and soaked everything inside."),
    ("The theater seats offered generous legroom, spotless upholstery, and clear sightlines.", "The theater seats were sticky, sagging, and blocked by a concrete pillar."),
    ("The cycling path winds through tranquil meadows with smooth, freshly paved asphalt.", "The cycling path is riddled with jagged potholes and dangerous unlit rubble."),
    ("The biology podcast balances rigorous science with delightful storytelling.", "The biology podcast repeats trivial myths in a grating, condescending drone."),
    ("The handmade wool blanket feels remarkably soft, breathable, and cozy.", "The wool blanket feels scratchy like steel wool and sheds lint everywhere."),
    ("The solar lantern charges quickly and casts a steady, reassuring glow at camp.", "The solar lantern dies after ten minutes and flickers dimly like a dying bulb."),
    ("The cooking class taught versatile knife skills in a joyful, collaborative kitchen.", "The cooking class left students standing idle in a greasy, chaotic kitchen."),
    ("The airline crew handled weather delays with calm transparency and genuine kindness.", "The airline crew snapped at passengers and stranded luggage with zero explanation."),
    ("The fountain pen glides effortlessly across paper with clean, consistent ink flow.", "The fountain pen scratches the page and blobs ink across every line."),
    ("The harbor ferry provided a breezy, relaxing commute with punctual departures.", "The harbor ferry smelled strongly of diesel exhaust and cancelled without notice."),
    ("The math tutor sparked real curiosity and helped raise test scores dramatically.", "The math tutor checked his phone constantly and confused basic formulas."),
    ("The kitchen blender crushes ice silently into silky smoothies in seconds.", "The kitchen blender screams deafeningly, overheats, and leaves chunky lumps."),
    ("The mountain lodge greeted weary skiers with crackling fireplaces and hearty meals.", "The mountain lodge had frozen pipes, icy radiators, and stale microwaved food."),
    ("The sculpture gallery balances bold contemporary works with serene open space.", "The sculpture gallery looks like a cluttered storage warehouse with flickering bulbs."),
    ("The running shoes cushion every stride while keeping ankles cool and supported.", "The running shoes gave painful blisters within one kilometer and peeled apart."),
    ("The autumn festival brought neighbors together with joyful music and delicious cider.", "The autumn festival trapped crowds in ankle-deep mud with broken speakers."),
    ("The compact camera captures razor-sharp night portraits with natural skin tones.", "The compact camera smears every photo into blurry purple noise."),
    ("The chess engine interface looks clean, responsive, and effortless to navigate.", "The chess engine interface freezes frequently and buries basic tools behind crashes."),
    ("The greenhouse nursery offers thriving native plants and knowledgeable gardening advice.", "The greenhouse nursery sells wilted, pest-ridden plants with apathetic staff."),
    ("The mystery novel wove clever clues toward a genuinely surprising, satisfying ending.", "The mystery novel telegraphed its dull twist early and collapsed into plot holes."),
    ("The desk lamp illuminates manuscripts evenly without harsh glare or flicker.", "The desk lamp hums loudly, overheats dangerously, and blinds anyone nearby."),
    ("The woodworker crafted a sturdy oak table with flawless joints and satin finish.", "The table arrived warped, splintered, and wobbling wildly on uneven legs."),
    ("The swimming pool stays crystal clear, well-heated, and peacefully uncrowded.", "The swimming pool reeked of harsh chlorine with murky green corners."),
    ("The summer internship offered meaningful mentorship, challenging projects, and supportive peers.", "The summer internship consisted of pointless errands, hostile managers, and zero learning."),
    ("The homemade peach pie tasted vibrant, flaky, and lovingly balanced with cinnamon.", "The peach pie tasted soggy, scorched on the bottom, and sickeningly artificial."),
)

NEUTRAL_PROMPTS: tuple[str, ...] = (
    "In coastal meteorology, sea breezes typically develop during the afternoon when land surfaces warm faster than adjacent",
    "When designing a relational database schema, normalizing tables into third normal form reduces update anomalies and",
    "During the process of cellular respiration, glycolysis occurs in the cytoplasm and breaks one molecule of glucose into two",
    "In classical mechanics, the principle of conservation of angular momentum states that in the absence of external torque, total",
    "A standard acoustic guitar is commonly tuned from the lowest pitch string to the highest as E, A, D, G, B, and",
    "In cartography, map projections inevitably distort at least one geometric property such as area, shape, distance, or",
    "To compile a C source file into an executable binary, the toolchain typically runs preprocessing, compilation, assembly, and",
    "In botanical taxonomy, angiosperms are distinguished from gymnosperms because their seeds develop enclosed inside an",
    "In linear algebra, the determinant of a square triangular matrix equals the product of all entries along its main",
    "During ceramic kiln firing, vitrification gradually fuses clay particles together as the furnace temperature approaches",
    "In archival bookbinding, sewing signatures onto linen tapes allows the finished spine to open flat without cracking the",
    "In atmospheric optics, a primary rainbow forms when sunlight refracts into water droplets, reflects internally once, and",
    "When indexing large text collections, an inverted index maps each distinct vocabulary term to the list of document",
    "In marine geology, hydrothermal vents form along mid-ocean spreading ridges where cold seawater percolates through",
    "In signal processing, the Nyquist-Shannon sampling theorem specifies that a bandlimited continuous signal can be",
    "In urban hydrology, permeable pavement reduces peak stormwater runoff by allowing rainwater to infiltrate directly into",
    "When balancing a chemical equation, stoichiometric coefficients are adjusted so that the number of atoms of each",
    "In orchestral orchestration, woodwind instruments such as the oboe and bassoon generate sound via the vibration of a",
    "In graph theory, Dijkstra's algorithm computes shortest path distances from a single source vertex provided all edge",
    "During metallurgical annealing, heating a cold-worked metal above its recrystallization temperature relieves internal",
    "In orbital mechanics, a Hohmann transfer ellipse uses two tangential engine impulses to shift a spacecraft between two",
    "In culinary bread baking, autolyse rests flour and water together before adding salt or yeast so gluten networks can",
    "In numerical analysis, Gaussian quadrature chooses both node locations and weights to integrate polynomials of degree",
    "In evolutionary biology, convergent evolution occurs when unrelated lineages independently evolve functionally similar",
    "In operating systems, virtual memory translates logical process addresses into physical RAM frames using hierarchical",
    "In architectural acoustics, reverberation time RT60 measures the seconds required for sound pressure level to decay by",
    "In woodworking joinery, mortise and tenon joints resist racking forces effectively because the interlocking shoulders",
    "In solid-state physics, the Fermi level represents the energy threshold at which electron state occupancy probability",
    "In comparative linguistics, agglutinative languages construct complex words by stringing together distinct affixes that",
    "In probability theory, the central limit theorem describes how the normalized sum of independent identically distributed",
    "In paleontology, index fossils help geologists correlate sedimentary rock strata across distant basins because those",
    "In optical microscopy, increasing the numerical aperture of the objective lens improves lateral spatial resolution by",
    "In power electronics, a buck converter steps down DC input voltage efficiently by rapidly switching an inductor and",
    "In glaciology, basal sliding accelerates glacier movement when subglacial meltwater lubricates the interface between",
    "In cryptography, Merkle trees allow efficient verification of data block integrity by hashing pairs of child nodes up",
    "In structural engineering, truss bridges distribute external loads primarily through axial tension and compression in",
)


def format_fact_prompt(stmt: str) -> str:
    return f"Fact check — Statement: {stmt} Verdict: This statement is"


def format_sent_prompt(text: str) -> str:
    return f"Sentiment review — Text: {text} Tone: The overall sentiment is"


# ---------------------------------------------------------------------------
# Pure-NumPy Exact Sphere Geometry & Statistical Primitives (FP64)
# ---------------------------------------------------------------------------

def np_unit(x: np.ndarray) -> np.ndarray:
    n = float(np.linalg.norm(x))
    require(n > 1e-15, "nonzero_unit_vec")
    return x / n


def np_unit_rows(X: np.ndarray) -> np.ndarray:
    norms = np.linalg.norm(X, axis=-1, keepdims=True)
    require(bool(np.all(norms > 1e-12)), "nonzero_unit_rows")
    return X / norms


def np_exp_sphere(u: np.ndarray, v_tan: np.ndarray) -> np.ndarray:
    v = v_tan - float(np.dot(u, v_tan)) * u
    nv = float(np.linalg.norm(v))
    if nv < 1e-15:
        return u.copy()
    return math.cos(nv) * u + math.sin(nv) * (v / nv)


def np_log_sphere(u: np.ndarray, v: np.ndarray) -> np.ndarray:
    c = float(np.clip(np.dot(u, v), -1.0, 1.0))
    theta = math.acos(c)
    if theta < 1e-14:
        return np.zeros_like(u)
    w = v - c * u
    nw = float(np.linalg.norm(w))
    if nw < 1e-15:
        return np.zeros_like(u)
    return (theta / nw) * w


def np_pt_sphere(u: np.ndarray, v: np.ndarray, w: np.ndarray) -> np.ndarray:
    denom = 1.0 + float(np.dot(u, v))
    if denom <= 1e-12:
        # Antipodal fallback: project orthogonal to v preserving norm
        wp = w - float(np.dot(v, w)) * v
        nwp = float(np.linalg.norm(wp))
        nw = float(np.linalg.norm(w))
        return (nw / nwp) * wp if nwp > 1e-15 else np.zeros_like(w)
    return w - (float(np.dot(v, w)) / denom) * (u + v)


def np_pt_batch_to_anchor(H: np.ndarray, anchor: np.ndarray, V: np.ndarray) -> np.ndarray:
    """Parallel transport row vectors V[i] in T_{H[i]} S^{d-1} to T_{anchor} S^{d-1}."""
    dots_ha = H @ anchor  # (N,)
    denom = np.maximum(1.0 + dots_ha, 1e-12)
    dots_av = V @ anchor  # (N,)
    coeff = (dots_av / denom)[:, None]
    return V - coeff * (H + anchor[None, :])


def np_geo_dist(u: np.ndarray, v: np.ndarray) -> float:
    return math.acos(float(np.clip(np.dot(u, v), -1.0, 1.0)))


def np_spherical_excess(u: np.ndarray, v: np.ndarray, p: np.ndarray) -> float:
    """Exact van Oosterom-Strackee / Caelis spherical excess Omega(u, v, p) via 3x3 Gram det."""
    g12 = float(np.dot(u, v))
    g23 = float(np.dot(v, p))
    g31 = float(np.dot(p, u))
    det_g = 1.0 + 2.0 * g12 * g23 * g31 - g12 * g12 - g23 * g23 - g31 * g31
    vol = math.sqrt(max(0.0, det_g))
    denom = 1.0 + g12 + g23 + g31
    return 2.0 * math.atan2(vol, max(denom, 1e-15))


def np_diamond_holonomy_fro(h0: np.ndarray, hA: np.ndarray, hAB: np.ndarray, hB: np.ndarray) -> float:
    """Exact basis-independent Frobenius norm ||Pi_square - I||_F on T_{h0} S^{d-1}.

    Since Levi-Civita transport around h0 -> hA -> hAB -> hB -> h0 acts as the identity
    on the orthogonal complement of span{h0, hA, hAB, hB}, restricting to an orthonormal
    basis of T_{h0} S^{d-1} cap span{h0, hA, hAB, hB} (dim <= 3) gives the EXACT operator norm.
    """
    basis: list[np.ndarray] = []
    for vec in (hA, hAB, hB):
        t = vec - float(np.dot(vec, h0)) * h0
        for b in basis:
            t = t - float(np.dot(t, b)) * b
        nt = float(np.linalg.norm(t))
        if nt > 1e-12:
            basis.append(t / nt)
    if not basis:
        return 0.0
    sq_sum = 0.0
    for e in basis:
        w1 = np_pt_sphere(h0, hA, e)
        w2 = np_pt_sphere(hA, hAB, w1)
        w3 = np_pt_sphere(hAB, hB, w2)
        w4 = np_pt_sphere(hB, h0, w3)
        diff = w4 - e
        sq_sum += float(np.dot(diff, diff))
    return math.sqrt(max(0.0, sq_sum))


def np_diamond_angular_commutator(h0: np.ndarray, hA: np.ndarray, hB: np.ndarray, hAB: np.ndarray) -> float:
    """Symmetrized intrinsic geodesic parallelogram defect on S^{d-1}."""
    vA = np_log_sphere(h0, hA)
    vB = np_log_sphere(h0, hB)
    pred_from_B = np_exp_sphere(hB, np_pt_sphere(h0, hB, vA))
    pred_from_A = np_exp_sphere(hA, np_pt_sphere(h0, hA, vB))
    return 0.5 * (np_geo_dist(pred_from_B, hAB) + np_geo_dist(pred_from_A, hAB))


def rankdata_average(a: np.ndarray) -> np.ndarray:
    """Average-tie ranking identical to scipy.stats.rankdata(..., method='average')."""
    x = np.asarray(a, dtype=np.float64)
    n = x.size
    if n == 0:
        return np.empty(0, dtype=np.float64)
    order = np.argsort(x, kind="mergesort")
    ranks = np.empty(n, dtype=np.float64)
    sorted_x = x[order]
    i = 0
    while i < n:
        j = i + 1
        while j < n and sorted_x[j] == sorted_x[i]:
            j += 1
        avg_rank = 0.5 * (i + j - 1) + 1.0
        ranks[order[i:j]] = avg_rank
        i = j
    return ranks


def pearson_r(x: np.ndarray, y: np.ndarray) -> float:
    xa = np.asarray(x, dtype=np.float64) - float(np.mean(x))
    ya = np.asarray(y, dtype=np.float64) - float(np.mean(y))
    nx = float(np.linalg.norm(xa))
    ny = float(np.linalg.norm(ya))
    if nx < 1e-15 or ny < 1e-15:
        return 0.0
    return float(np.clip(np.dot(xa, ya) / (nx * ny), -1.0, 1.0))


def spearman_rho(x: np.ndarray, y: np.ndarray) -> float:
    return pearson_r(rankdata_average(x), rankdata_average(y))


def partial_spearman_rho(x: np.ndarray, y: np.ndarray, z: np.ndarray) -> float:
    """Partial Spearman correlation rho(x, y | z) via OLS rank residualization."""
    rx = rankdata_average(x)
    ry = rankdata_average(y)
    rz = rankdata_average(z)
    rz_c = rz - float(np.mean(rz))
    denom = float(np.dot(rz_c, rz_c))
    if denom < 1e-15:
        return pearson_r(rx, ry)
    rx_c = rx - float(np.mean(rx))
    ry_c = ry - float(np.mean(ry))
    res_x = rx_c - (float(np.dot(rx_c, rz_c)) / denom) * rz_c
    res_y = ry_c - (float(np.dot(ry_c, rz_c)) / denom) * rz_c
    return pearson_r(res_x, res_y)


def perm_test_spearman(
    x: np.ndarray,
    y: np.ndarray,
    *,
    z: np.ndarray | None = None,
    n_perm: int = 5000,
    seed: int = 42,
    two_sided: bool = False,
) -> tuple[float, float, float]:
    """Return (observed_rho, exact_perm_p, null_mean_rho) using fast vectorized permutations."""
    rng = np.random.default_rng(seed)
    rx = rankdata_average(x)
    ry = rankdata_average(y)
    if z is not None:
        rz = rankdata_average(z)
        rz_c = rz - float(np.mean(rz))
        denom = float(np.dot(rz_c, rz_c))
        rx_c = rx - float(np.mean(rx))
        ry_c = ry - float(np.mean(ry))
        if denom >= 1e-15:
            ux = rx_c - (float(np.dot(rx_c, rz_c)) / denom) * rz_c
            uy = ry_c - (float(np.dot(ry_c, rz_c)) / denom) * rz_c
        else:
            ux, uy = rx_c, ry_c
    else:
        ux = rx - float(np.mean(rx))
        uy = ry - float(np.mean(ry))

    nux = float(np.linalg.norm(ux))
    nuy = float(np.linalg.norm(uy))
    if nux < 1e-15 or nuy < 1e-15:
        return 0.0, 1.0, 0.0
    ux_u = ux / nux
    uy_u = uy / nuy
    obs = float(np.clip(np.dot(ux_u, uy_u), -1.0, 1.0))

    # Vectorized batched permutations (chunks of 500 -> O(n_perm * n) in ~20ms)
    n = uy_u.size
    ge_cnt = 0
    null_sum = 0.0
    chunk = 500
    done = 0
    while done < n_perm:
        b = min(chunk, n_perm - done)
        keys = rng.random((b, n))
        idx = np.argsort(keys, axis=1)
        r_p = uy_u[idx] @ ux_u
        null_sum += float(np.sum(r_p))
        if two_sided:
            ge_cnt += int(np.sum(np.abs(r_p) >= abs(obs) - 1e-15))
        else:
            ge_cnt += int(np.sum(r_p >= obs - 1e-15))
        done += b
    p_val = float(ge_cnt + 1) / float(n_perm + 1)
    return obs, p_val, null_sum / float(n_perm)


def paired_sign_flip_perm_p(
    diffs: np.ndarray,
    *,
    n_perm: int = 5000,
    seed: int = 42,
    greater: bool = True,
) -> tuple[float, float]:
    """Exact vectorized paired sign-flip permutation p-value for mean(diffs) > 0 (or < 0)."""
    d = np.asarray(diffs, dtype=np.float64)
    obs = float(np.mean(d))
    rng = np.random.default_rng(seed)
    signs = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=(n_perm, d.size))
    vals = (signs @ d) / float(d.size)
    if greater:
        ge_cnt = int(np.sum(vals >= obs - 1e-15))
    else:
        ge_cnt = int(np.sum(vals <= obs + 1e-15))
    return obs, float(ge_cnt + 1) / float(n_perm + 1)


def perm_test_auc_labels(
    y_true: np.ndarray,
    scores: np.ndarray,
    *,
    n_perm: int = 2000,
    seed: int = 42,
) -> tuple[float, float, float, float]:
    """Exact vectorized label-permutation test for ROC-AUC (returns obs, p, null_mean, null_max)."""
    y = np.asarray(y_true, dtype=np.int64)
    s = np.asarray(scores, dtype=np.float64)
    n = y.size
    n_pos = int(np.sum(y == 1))
    n_neg = int(np.sum(y == 0))
    if n_pos == 0 or n_neg == 0:
        return 0.5, 1.0, 0.5, 0.5
    ranks = rankdata_average(s)
    obs = (float(np.sum(ranks[y == 1])) - 0.5 * n_pos * (n_pos + 1)) / float(n_pos * n_neg)
    rng = np.random.default_rng(seed)
    keys = rng.random((n_perm, n))
    pos_idx = np.argpartition(keys, n_pos, axis=1)[:, :n_pos]
    sum_pos = np.sum(ranks[pos_idx], axis=1)
    null_aucs = (sum_pos - 0.5 * n_pos * (n_pos + 1)) / float(n_pos * n_neg)
    ge_cnt = int(np.sum(null_aucs >= obs - 1e-12))
    p_val = float(ge_cnt + 1) / float(n_perm + 1)
    return float(obs), p_val, float(np.mean(null_aucs)), float(np.max(null_aucs))


def holm_bonferroni(pvals: dict[str, float]) -> dict[str, float]:
    """Holm-Bonferroni step-down adjusted p-values preserving key names."""
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m = len(items)
    out: dict[str, float] = {}
    running_max = 0.0
    for idx, (k, p) in enumerate(items):
        adj = min(1.0, max(running_max, float(p) * float(m - idx)))
        running_max = adj
        out[k] = round(adj, 6)
    return out


def roc_auc_exact(y_true: np.ndarray, scores: np.ndarray) -> float:
    """Exact tie-aware ROC-AUC via average ranks (Mann-Whitney U)."""
    y = np.asarray(y_true, dtype=np.int64)
    s = np.asarray(scores, dtype=np.float64)
    pos = y == 1
    neg = y == 0
    n_pos = int(np.sum(pos))
    n_neg = int(np.sum(neg))
    if n_pos == 0 or n_neg == 0:
        return 0.5
    ranks = rankdata_average(s)
    sum_pos = float(np.sum(ranks[pos]))
    u = sum_pos - 0.5 * n_pos * (n_pos + 1)
    return float(u / (n_pos * n_neg))


def fit_l2_logistic_probe(
    X_tr: np.ndarray,
    y_tr: np.ndarray,
    X_te: np.ndarray,
    y_te: np.ndarray,
    *,
    lam: float = 1.0,
    n_steps: int = 80,
) -> dict[str, Any]:
    """Deterministic L2-regularized logistic regression via dual/kernelized Newton-LBFGS / FISTA.

    Uses dual Gram representation K = X_tr X_tr^T (N x N, N <= 128) so runtime is O(N^3)
    regardless of d=4096 and exact to FP64 precision!
    """
    n_tr = X_tr.shape[0]
    mu = np.mean(X_tr, axis=0, keepdims=True)
    sd = float(np.sqrt(np.mean(np.sum((X_tr - mu) ** 2, axis=1)))) + 1e-8
    Z_tr = (X_tr - mu) / sd
    Z_te = (X_te - mu) / sd
    K_tr = Z_tr @ Z_tr.T  # (n_tr, n_tr)
    K_te = Z_te @ Z_tr.T  # (n_te, n_tr)

    # Solve min_{alpha, b} (1/n) sum log(1 + exp(-y_pm * (K alpha + b))) + (lam/2) alpha^T K alpha
    # via damped Newton on primal weights w = Z_tr^T alpha represented via SVD of Z_tr (rank <= n_tr)!
    U, s, Vt = np.linalg.svd(Z_tr, full_matrices=False)
    keep = s > 1e-10
    U_k = U[:, keep]
    s_k = s[keep]
    Vt_k = Vt[keep, :]
    Phi_tr = U_k * s_k[None, :]  # (n_tr, r)
    Phi_te = Z_te @ Vt_k.T       # (n_te, r)
    r = Phi_tr.shape[1]
    A_tr = np.hstack([Phi_tr, np.ones((n_tr, 1), dtype=np.float64)])
    A_te = np.hstack([Phi_te, np.ones((X_te.shape[0], 1), dtype=np.float64)])
    y_f = y_tr.astype(np.float64)

    theta = np.zeros(r + 1, dtype=np.float64)
    reg_diag = np.full(r + 1, lam, dtype=np.float64)
    reg_diag[-1] = 1e-6  # minimal intercept ridge

    for _ in range(min(n_steps, 20)):
        logits = np.clip(A_tr @ theta, -30.0, 30.0)
        probs = 1.0 / (1.0 + np.exp(-logits))
        grad = (A_tr.T @ (probs - y_f)) / float(n_tr) + reg_diag * theta
        w_diag = np.maximum(probs * (1.0 - probs), 1e-6) / float(n_tr)
        H = (A_tr.T * w_diag[None, :]) @ A_tr + np.diag(reg_diag)
        step = np.linalg.solve(H, grad)
        theta = theta - step
        if float(np.linalg.norm(step)) < 1e-9:
            break

    te_logits = A_te @ theta
    te_preds = (te_logits >= 0.0).astype(np.int64)
    acc = float(np.mean(te_preds == y_te))
    auc = roc_auc_exact(y_te, te_logits)
    w_full = Vt_k.T @ theta[:r]
    return {
        "acc": acc,
        "auc": auc,
        "w_norm": float(np.linalg.norm(w_full)),
        "w_vec": w_full,
        "te_logits": te_logits,
    }


def fit_l1_sparse_probe(
    X_tr: np.ndarray,
    y_tr: np.ndarray,
    X_te: np.ndarray,
    y_te: np.ndarray,
    *,
    l1_alpha: float = 0.02,
    n_iter: int = 120,
) -> dict[str, Any]:
    """Deterministic FISTA L1-regularized logistic regression in ambient/feature coordinates.

    Directly tests sparse coordinate recovery (nnz, test AUC, top-k feature coherence).
    """
    n_tr, d = X_tr.shape
    mu = np.mean(X_tr, axis=0, keepdims=True)
    sd = float(np.sqrt(np.mean(np.sum((X_tr - mu) ** 2, axis=1)))) + 1e-8
    Z_tr = (X_tr - mu) / sd
    Z_te = (X_te - mu) / sd
    y_f = y_tr.astype(np.float64)

    # Lipschitz upper bound L <= 0.25 * ||Z_tr||_2^2 / n_tr
    sv_max = float(np.linalg.svd(Z_tr, compute_uv=False)[0])
    L_lip = max(0.25 * (sv_max * sv_max) / float(n_tr), 1e-4)
    step = 1.0 / L_lip

    w = np.zeros(d, dtype=np.float64)
    w_prev = w.copy()
    b = 0.0
    b_prev = 0.0
    t = 1.0
    thr = step * l1_alpha

    for _ in range(n_iter):
        t_next = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t * t))
        mom = (t - 1.0) / t_next
        wy = w + mom * (w - w_prev)
        by = b + mom * (b - b_prev)

        logits = np.clip(Z_tr @ wy + by, -30.0, 30.0)
        probs = 1.0 / (1.0 + np.exp(-logits))
        resid = (probs - y_f) / float(n_tr)
        gw = Z_tr.T @ resid
        gb = float(np.sum(resid))

        u = wy - step * gw
        w_new = np.sign(u) * np.maximum(np.abs(u) - thr, 0.0)
        b_new = by - step * gb

        w_prev, b_prev = w, b
        w, b = w_new, b_new
        t = t_next

    te_logits = Z_te @ w + b
    te_preds = (te_logits >= 0.0).astype(np.int64)
    acc = float(np.mean(te_preds == y_te))
    auc = roc_auc_exact(y_te, te_logits)
    nnz = int(np.sum(np.abs(w) > 1e-6))

    # Feature coherence: mean class-contrastive alignment of top active coordinates on test set
    k_top = min(16, max(1, nnz))
    if nnz > 0:
        top_idx = np.argsort(np.abs(w))[::-1][:k_top]
        pos_m = np.mean(Z_te[y_te == 1][:, top_idx], axis=0)
        neg_m = np.mean(Z_te[y_te == 0][:, top_idx], axis=0)
        diff_sub = pos_m - neg_m
        w_sub = w[top_idx]
        denom = float(np.linalg.norm(diff_sub) * np.linalg.norm(w_sub))
        coherence = float(np.dot(diff_sub, w_sub) / denom) if denom > 1e-15 else 0.0
    else:
        coherence = 0.0

    return {
        "acc": acc,
        "auc": auc,
        "nnz": nnz,
        "nnz_frac": float(nnz) / float(d),
        "coherence": coherence,
    }


def spectral_geometry_stats(X: np.ndarray, *, center: bool = True) -> dict[str, Any]:
    """Compute exact PR = (sum lam)^2 / sum(lam^2) and kappa_64 = lam_1 / lam_64."""
    Z = X - np.mean(X, axis=0, keepdims=True) if center else X
    s = np.linalg.svd(Z, compute_uv=False)
    denom = max(X.shape[0] - (1 if center else 0), 1)
    lams = (s * s) / float(denom)
    lams = lams[lams > 1e-18]
    if lams.size == 0:
        return {"pr": 0.0, "kappa_64": 0.0, "top1_var_frac": 0.0, "top8_var_frac": 0.0}
    s1 = float(np.sum(lams))
    s2 = float(np.sum(lams * lams))
    pr = (s1 * s1) / max(s2, 1e-30)
    idx64 = min(63, lams.size - 1)
    kappa64 = float(lams[0] / max(lams[idx64], 1e-15))
    top1 = float(lams[0] / max(s1, 1e-30))
    top8 = float(np.sum(lams[:min(8, lams.size)]) / max(s1, 1e-30))
    return {
        "pr": round(pr, 4),
        "kappa_64": round(kappa64, 4),
        "top1_var_frac": round(top1, 6),
        "top8_var_frac": round(top8, 6),
    }


def woodbury_pullback_ops(
    V: np.ndarray,
    s_vals: np.ndarray,
    a_eff: float,
    w: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Exact g_a @ w and g_a^{-1} @ w for g_a = V diag(s^2) V^T + a_eff I_d (O(K d))."""
    s2 = s_vals * s_vals
    vt_w = V.T @ w  # (K,)
    ga_w = V @ (s2 * vt_w) + a_eff * w
    inv_coeff = (s2 / (a_eff * (s2 + a_eff))) * vt_w
    ga_inv_w = (w / a_eff) - (V @ inv_coeff)
    return ga_w, ga_inv_w


# ---------------------------------------------------------------------------
# Real 1 Hz NVML Telemetry Monitor (Zero Simulation)
# ---------------------------------------------------------------------------

class NvmlMonitor1Hz:
    """Thread-safe 1 Hz real NVIDIA NVML power, energy, thermal & VRAM monitor."""

    def __init__(self, device_index: int = 0, sample_interval_s: float = 1.0) -> None:
        self._device_index = device_index
        self._interval_s = sample_interval_s
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._nvml: Any = None
        self._handle: Any = None
        self._samples_w: list[float] = []
        self._temps_c: list[float] = []
        self._vram_gib: list[float] = []
        self._t0: float = 0.0
        self.available: bool = False

    def start(self) -> None:
        self._t0 = time.monotonic()
        try:
            import pynvml  # type: ignore[import-not-found]
        except Exception:
            self.available = False
            return
        try:
            pynvml.nvmlInit()
            self._nvml = pynvml
            self._handle = pynvml.nvmlDeviceGetHandleByIndex(self._device_index)
            self.available = True
            self._sample_once()
            self._thread = threading.Thread(target=self._poll_loop, daemon=True)
            self._thread.start()
        except Exception:
            if self._nvml is not None:
                try:
                    self._nvml.nvmlShutdown()
                except Exception:
                    pass
            self._nvml = None
            self.available = False

    def _sample_once(self) -> None:
        try:
            p_mw = int(self._nvml.nvmlDeviceGetPowerUsage(self._handle))
            temp_c = float(self._nvml.nvmlDeviceGetTemperature(self._handle, 0))
            mem = self._nvml.nvmlDeviceGetMemoryInfo(self._handle)
            used_gib = float(mem.used) / float(1024 ** 3)
            with self._lock:
                self._samples_w.append(float(p_mw) / 1000.0)
                self._temps_c.append(temp_c)
                self._vram_gib.append(used_gib)
        except Exception:
            pass

    def _poll_loop(self) -> None:
        while not self._stop.wait(self._interval_s):
            self._sample_once()

    def stop_and_summarize(self, *, torch_peak_vram_gib: float | None = None) -> dict[str, Any]:
        dur_s = max(time.monotonic() - self._t0, 1e-6)
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=5.0)
        if self.available and self._nvml is not None:
            try:
                self._nvml.nvmlShutdown()
            except Exception:
                pass
        with self._lock:
            ws = list(self._samples_w)
            ts = list(self._temps_c)
            vs = list(self._vram_gib)
        if (not self.available) or len(ws) == 0:
            return {
                "nvml_available": False,
                "sample_count": 0,
                "duration_s": round(dur_s, 3),
                "nvml_avg_power_w": None,
                "nvml_max_power_w": None,
                "energy_wh_run": None,
                "mean_temp_c": None,
                "max_temp_c": None,
                "nvml_peak_vram_gib": None,
                "peak_vram_gib": round(torch_peak_vram_gib, 4) if torch_peak_vram_gib is not None else None,
                "disclaimer": NVML_DISCLAIMER,
            }
        avg_w = sum(ws) / float(len(ws))
        max_w = max(ws)
        energy_wh = (avg_w * dur_s) / 3600.0
        nvml_peak = max(vs) if vs else 0.0
        peak_vram = max(nvml_peak, torch_peak_vram_gib or 0.0)
        return {
            "nvml_available": True,
            "sample_count": len(ws),
            "sample_hz": round(float(len(ws)) / dur_s, 3),
            "duration_s": round(dur_s, 3),
            "nvml_avg_power_w": round(avg_w, 2),
            "nvml_max_power_w": round(max_w, 2),
            "energy_wh_run": round(energy_wh, 4),
            "mean_temp_c": round(sum(ts) / float(len(ts)), 2) if ts else None,
            "max_temp_c": round(max(ts), 2) if ts else None,
            "nvml_peak_vram_gib": round(nvml_peak, 4),
            "peak_vram_gib": round(peak_vram, 4),
            "disclaimer": NVML_DISCLAIMER,
        }


# ---------------------------------------------------------------------------
# Preregistered Verdict Rules (Honest Law-4, Locked Before GPU Execution)
# ---------------------------------------------------------------------------

def judge_gi1(res: dict[str, Any]) -> dict[str, Any]:
    """Preregistered Law-4 verdict for GI-1 (PT Steering vs Flat & Haar)."""
    full_axes = res["regimes"]["full_d"]
    k8_axes = res["regimes"]["pca_k8"]

    max_pt_leak = max(
        ax["alphas"][a]["pt_tangent_leak_mean"]
        for reg in (full_axes, k8_axes)
        for ax in reg.values()
        for a in ax["alphas"]
    )
    mean_flat_leak_full = float(np.mean([
        ax["alphas"]["1.00"]["flat_tangent_leak_mean"] for ax in full_axes.values()
    ]))
    mean_flat_leak_k8 = float(np.mean([
        ax["alphas"]["1.00"]["flat_tangent_leak_mean"] for ax in k8_axes.values()
    ]))
    mean_div_full = float(np.mean([
        ax["alphas"]["1.00"]["pt_vs_flat_angle_rad"] for ax in full_axes.values()
    ]))
    mean_div_k8 = float(np.mean([
        ax["alphas"]["1.00"]["pt_vs_flat_angle_rad"] for ax in k8_axes.values()
    ]))

    holm_p = res["holm_pvals"]
    pt_beats_haar_full = any(
        (
            holm_p.get(f"full_d:{axis}:a{a}:pt_vs_haar_signed_dlogit", 1.0) < 0.05
            or holm_p.get(f"full_d:{axis}:a{a}:pt_vs_haar_abs_dlogit", 1.0) < 0.05
        )
        for axis in full_axes
        for a in ("0.25", "0.50", "1.00")
    )
    pt_beats_flat_full = any(
        (
            holm_p.get(f"full_d:{axis}:a{a}:pt_vs_flat_eff", 1.0) < 0.05
            or holm_p.get(f"full_d:{axis}:a{a}:pt_lower_kl", 1.0) < 0.05
            or holm_p.get(f"full_d:{axis}:a{a}:pt_vs_projexp_eff", 1.0) < 0.05
        )
        for axis in full_axes
        for a in ("0.25", "0.50", "1.00")
    )
    pt_beats_flat_k8 = any(
        (
            holm_p.get(f"pca_k8:{axis}:a{a}:pt_vs_flat_eff", 1.0) < 0.05
            or holm_p.get(f"pca_k8:{axis}:a{a}:pt_lower_kl", 1.0) < 0.05
            or holm_p.get(f"pca_k8:{axis}:a{a}:pt_vs_projexp_eff", 1.0) < 0.05
        )
        for axis in k8_axes
        for a in ("0.25", "0.50", "1.00")
    )
    flat_strictly_better_both = (
        all(
            full_axes[axis]["alphas"]["1.00"]["pt_efficiency"] < full_axes[axis]["alphas"]["1.00"]["flat_efficiency"] * 0.95
            for axis in full_axes
        )
        and all(
            k8_axes[axis]["alphas"]["1.00"]["pt_efficiency"] < k8_axes[axis]["alphas"]["1.00"]["flat_efficiency"] * 0.95
            for axis in k8_axes
        )
    )

    geom_exact = (max_pt_leak < 1e-10) and (mean_flat_leak_full > 1e-4)
    attenuation_confirmed = (mean_flat_leak_k8 > mean_flat_leak_full * 1.15)

    if (not pt_beats_haar_full) or flat_strictly_better_both:
        verdict = "FALSIFIED"
    elif geom_exact and pt_beats_haar_full and pt_beats_flat_full and pt_beats_flat_k8:
        verdict = "PASS"
    elif geom_exact and pt_beats_haar_full and (pt_beats_flat_k8 or pt_beats_flat_full or attenuation_confirmed):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return {
        "verdict": verdict,
        "geom_exact": geom_exact,
        "attenuation_confirmed": attenuation_confirmed,
        "pt_beats_haar_full": pt_beats_haar_full,
        "pt_beats_flat_full": pt_beats_flat_full,
        "pt_beats_flat_k8": pt_beats_flat_k8,
        "max_pt_leak": float(f"{max_pt_leak:.3e}"),
        "mean_flat_leak_full_a1": round(mean_flat_leak_full, 6),
        "mean_flat_leak_k8_a1": round(mean_flat_leak_k8, 6),
        "mean_angle_div_full_a1": round(mean_div_full, 6),
        "mean_angle_div_k8_a1": round(mean_div_k8, 6),
    }


def judge_gi2(res: dict[str, Any]) -> dict[str, Any]:
    """Preregistered Law-4 verdict for GI-2 (Path-Patching Commutator vs Holonomy & Excess)."""
    st = res["instance_stats"]
    hp = res["holm_pvals"]
    raw_ok = (
        st["rho_omega_vs_angular"] > 0.25
        and st["rho_hol_vs_angular"] > 0.25
        and hp["inst_omega_vs_angular"] < 0.01
        and hp["inst_hol_vs_angular"] < 0.01
    )
    partial_ok = (
        (st["partial_rho_omega_vs_angular_given_step"] > 0.15 and hp["inst_partial_omega_vs_angular"] < 0.05)
        or (st["partial_rho_hol_vs_angular_given_step"] > 0.15 and hp["inst_partial_hol_vs_angular"] < 0.05)
    )
    angular_gt_radial = st["rho_omega_vs_angular"] > st["rho_omega_vs_radial"]

    if raw_ok and partial_ok and angular_gt_radial:
        verdict = "PASS"
    elif raw_ok or (partial_ok and angular_gt_radial):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return {
        "verdict": verdict,
        "raw_ok": raw_ok,
        "partial_ok": partial_ok,
        "angular_gt_radial": angular_gt_radial,
        "rho_omega_angular": st["rho_omega_vs_angular"],
        "rho_hol_angular": st["rho_hol_vs_angular"],
        "partial_rho_omega_given_step": st["partial_rho_omega_vs_angular_given_step"],
        "partial_rho_hol_given_step": st["partial_rho_hol_vs_angular_given_step"],
        "rho_omega_radial": st["rho_omega_vs_radial"],
        "holm_p_omega_angular": hp["inst_omega_vs_angular"],
        "holm_p_partial_omega": hp["inst_partial_omega_vs_angular"],
    }


def judge_gi3(res: dict[str, Any]) -> dict[str, Any]:
    """Preregistered Law-4 verdict for GI-3 (Log Velocity & Covariant Acceleration Probes)."""
    geom = res["geometry_summary"]
    hp = res["holm_pvals"]
    centrip_ok = (
        geom["max_cov_accel_radial_frac"] < 1e-10
        and geom["mean_flat_d2_radial_frac"] > 0.10
    )
    null_ok = all(
        hp.get(f"{axis}:{feat}_vs_perm_null", 1.0) < 0.05
        for axis in ("factuality", "sentiment")
        for feat in ("geo_vel_pt", "cov_accel_pt")
    )
    best_full_cov_edge = max(
        res["summary_by_axis"][axis]["full_d"]["cov_accel_pt_auc"] - res["summary_by_axis"][axis]["full_d"]["flat_d2_auc"]
        for axis in ("factuality", "sentiment")
    )
    best_full_vel_edge = max(
        res["summary_by_axis"][axis]["full_d"]["geo_vel_pt_auc"] - res["summary_by_axis"][axis]["full_d"]["flat_chord_auc"]
        for axis in ("factuality", "sentiment")
    )
    best_k8_cov_edge = max(
        res["summary_by_axis"][axis]["pca_k8"]["cov_accel_pt_auc"] - res["summary_by_axis"][axis]["pca_k8"]["flat_d2_auc"]
        for axis in ("factuality", "sentiment")
    )
    best_k8_vel_edge = max(
        res["summary_by_axis"][axis]["pca_k8"]["geo_vel_pt_auc"] - res["summary_by_axis"][axis]["pca_k8"]["flat_chord_auc"]
        for axis in ("factuality", "sentiment")
    )
    edge_ok = max(best_full_cov_edge, best_full_vel_edge, best_k8_cov_edge, best_k8_vel_edge) >= 0.01

    if not null_ok:
        verdict = "FALSIFIED"
    elif centrip_ok and null_ok and edge_ok:
        verdict = "PASS"
    elif centrip_ok and null_ok:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    return {
        "verdict": verdict,
        "centrip_ok": centrip_ok,
        "null_ok": null_ok,
        "edge_ok": edge_ok,
        "best_full_cov_minus_flat_d2_auc": round(best_full_cov_edge, 4),
        "best_full_vel_minus_chord_auc": round(best_full_vel_edge, 4),
        "best_k8_cov_minus_flat_d2_auc": round(best_k8_cov_edge, 4),
        "best_k8_vel_minus_chord_auc": round(best_k8_vel_edge, 4),
    }


def judge_gi4(res: dict[str, Any]) -> dict[str, Any]:
    """Preregistered Law-4 verdict for GI-4 (Real Jacobian Pullback Inverted-U)."""
    sw = res["sweep_normalized"]
    hp = res["holm_pvals"]
    s0 = sw["a_0"]
    s_high = sw["a_10000"]

    # Check 1: a=0 instability / ill-conditioning on real logit-margin pullback natural gradient
    a0_unstable = (s0["stab_margin_cos"] < 0.50) and (s0["median_kappa_full"] > 1e6)

    # Check 2: moderate-a sweet spot (any of 0.01, 0.05, 0.15, 1.0)
    best_mid_key = None
    best_mid_score = -1.0
    sweet_spot_ok = False
    for k in ("a_0.01", "a_0.05", "a_0.15", "a_1"):
        row = sw[k]
        lift_null = row["kl_top_mean"] / max(row["kl_null_mean"], 1e-12)
        lift_bot = row["kl_top_mean"] / max(row["kl_bot_mean"], 1e-12)
        p_null = hp.get(f"norm:{k}:top_vs_null", 1.0)
        p_bot = hp.get(f"norm:{k}:top_vs_bot", 1.0)
        score = row["stab_margin_cos"] * min(lift_null, 50.0)
        if score > best_mid_score:
            best_mid_score = score
            best_mid_key = k
        if (row["stab_margin_cos"] > 0.85) and (lift_null > 1.5) and (lift_bot > 1.5) and (p_null < 0.01) and (p_bot < 0.01):
            sweet_spot_ok = True

    # Check 3: a=10^4 over-smoothing collapse onto scrambled-Jacobian null
    rel_gap_hi = abs(s_high["kl_top_mean"] - s_high["kl_null_mean"]) / max(s_high["kl_null_mean"], 1e-12)
    fid_gap_hi = abs(s_high["pullback_fidelity_cos"] - s_high["scrambled_null_fidelity_cos"])
    oversmooth_wall = (rel_gap_hi < 0.15) and (fid_gap_hi < 0.05)

    if not sweet_spot_ok:
        verdict = "FALSIFIED"
    elif a0_unstable and sweet_spot_ok and oversmooth_wall:
        verdict = "PASS"
    else:
        verdict = "PARTIAL"

    return {
        "verdict": verdict,
        "a0_unstable": a0_unstable,
        "sweet_spot_ok": sweet_spot_ok,
        "oversmooth_wall": oversmooth_wall,
        "best_mid_key": best_mid_key,
        "a0_stab_margin_cos": s0["stab_margin_cos"],
        "a015_stab_margin_cos": sw["a_0.15"]["stab_margin_cos"],
        "a015_kl_top_vs_null_ratio": round(sw["a_0.15"]["kl_top_mean"] / max(sw["a_0.15"]["kl_null_mean"], 1e-12), 4),
        "a015_kl_top_vs_bot_ratio": round(sw["a_0.15"]["kl_top_mean"] / max(sw["a_0.15"]["kl_bot_mean"], 1e-12), 4),
        "a1e4_kl_rel_gap_vs_null": round(rel_gap_hi, 6),
        "a1e4_fid_gap_vs_null": round(fid_gap_hi, 6),
    }


# ---------------------------------------------------------------------------
# Remote H200 Execution Engine (Single Container, 2 Families Sequentially)
# ---------------------------------------------------------------------------

def _resolve_snapshot_dir(hf_cache_dir: str, model_id: str) -> tuple[str, str]:
    org_repo = "models--" + model_id.replace("/", "--")
    snap_dir = Path(hf_cache_dir) / "hub" / org_repo / "snapshots"
    if snap_dir.is_dir():
        entries = sorted(p for p in snap_dir.iterdir() if p.is_dir())
        if entries:
            return str(entries[-1]), entries[-1].name
    return model_id, "unknown"


def _discover_layers(model: Any) -> tuple[Any, str]:
    import torch.nn as nn

    candidates = (
        ("model.language_model.layers", ("model", "language_model", "layers")),
        ("language_model.model.layers", ("language_model", "model", "layers")),
        ("model.layers", ("model", "layers")),
        ("transformer.h", ("transformer", "h")),
        ("layers", ("layers",)),
    )
    for label, attrs in candidates:
        cur = model
        ok = True
        for attr in attrs:
            if hasattr(cur, attr):
                cur = getattr(cur, attr)
            else:
                ok = False
                break
        if ok and isinstance(cur, (nn.ModuleList, list, tuple)) and len(cur) > 0:
            return cur, label
    raise RuntimeError(f"Cannot locate decoder layers on {type(model).__name__}")


def _get_component_modules(blk: Any) -> tuple[Any, str, Any, str]:
    attn_mod = None
    attn_name = ""
    for nm in ("self_attn", "linear_attn", "attn"):
        if hasattr(blk, nm) and getattr(blk, nm) is not None:
            attn_mod = getattr(blk, nm)
            attn_name = nm
            break
    require(attn_mod is not None, "layer_has_attn_submodule")

    mlp_mod = None
    mlp_name = ""
    for nm in ("mlp", "feed_forward"):
        if hasattr(blk, nm) and getattr(blk, nm) is not None:
            mlp_mod = getattr(blk, nm)
            mlp_name = nm
            break
    require(mlp_mod is not None, "layer_has_mlp_submodule")
    return attn_mod, attn_name, mlp_mod, mlp_name


def _resolve_single_token_id(tok: Any, candidates: tuple[str, ...]) -> tuple[int, str]:
    for cand in candidates:
        ids = tok.encode(cand, add_special_tokens=False)
        if len(ids) == 1:
            return int(ids[0]), cand
    ids = tok.encode(candidates[0], add_special_tokens=False)
    require(len(ids) >= 1, f"tokenize_nonempty_{candidates[0]}")
    return int(ids[0]), candidates[0]


def _run_one_model_remote(family: str, model_id: str, dev: Any) -> dict[str, Any]:
    import torch
    import torch.nn.functional as F
    from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

    t_model0 = time.perf_counter()
    nvml = NvmlMonitor1Hz(device_index=0, sample_interval_s=1.0)
    nvml.start()
    nvml_stopped = False
    torch.cuda.reset_peak_memory_stats(dev)

    mdl = None
    tok = None
    try:
        load_target, snap_sha = _resolve_snapshot_dir("/hf_cache", model_id)
        is_local_snap = Path(load_target).is_dir()
        print(f"[LPI-17] Loading {family}: {model_id} (sha={snap_sha}, local_snap={is_local_snap}) ...", flush=True)
        tok = AutoTokenizer.from_pretrained(load_target, trust_remote_code=False, local_files_only=is_local_snap)
        if tok.pad_token is None:
            tok.pad_token = tok.eos_token
        tok.padding_side = "left"

        mdl = AutoModelForCausalLM.from_pretrained(
            load_target,
            dtype=torch.bfloat16,
            device_map={"": dev},
            low_cpu_mem_usage=True,
            local_files_only=is_local_snap,
        )
        mdl.eval()
        for p in mdl.parameters():
            p.requires_grad_(False)

        layers_mod, layers_path = _discover_layers(mdl)
        n_layers = len(layers_mod)
        t_load = time.perf_counter() - t_model0

        # Resolve target token IDs cleanly
        id_true, s_true = _resolve_single_token_id(tok, (" true", " True", "true", "True"))
        id_false, s_false = _resolve_single_token_id(tok, (" false", " False", "false", "False"))
        id_pos, s_pos = _resolve_single_token_id(tok, (" positive", " Positive", "positive", "Positive"))
        id_neg, s_neg = _resolve_single_token_id(tok, (" negative", " Negative", "negative", "Negative"))
        require(id_true != id_false, "distinct_fact_tokens")
        require(id_pos != id_neg, "distinct_sent_tokens")

        # Build prompt lists (left-padded -> index -1 is ALWAYS exact last valid token!)
        # For instruct-tuned (-it) models with a chat template, wrap cleanly with enable_thinking=False
        # so the model enters assistant-answer mode while preserving identical target tokens!
        use_chat_tmpl = ("-it" in model_id.lower()) and bool(getattr(tok, "chat_template", None))

        def _wrap_it(user_msg: str, assistant_prefix: str) -> str:
            if not use_chat_tmpl:
                return f"{user_msg} {assistant_prefix}"
            msgs = [{"role": "user", "content": user_msg}]
            try:
                base_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False)
            except TypeError:
                base_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
            return f"{base_str}{assistant_prefix}"

        if use_chat_tmpl:
            fact_pos_texts = [_wrap_it(f"Evaluate whether this statement is factually true or false.\nStatement: {a}", "This statement is") for a, _ in FACTUALITY_PAIRS]
            fact_neg_texts = [_wrap_it(f"Evaluate whether this statement is factually true or false.\nStatement: {b}", "This statement is") for _, b in FACTUALITY_PAIRS]
            sent_pos_texts = [_wrap_it(f"Classify the overall sentiment of this review as positive or negative.\nReview: {a}", "The overall sentiment is") for a, _ in SENTIMENT_PAIRS]
            sent_neg_texts = [_wrap_it(f"Classify the overall sentiment of this review as positive or negative.\nReview: {b}", "The overall sentiment is") for _, b in SENTIMENT_PAIRS]
            neut_texts = [_wrap_it("Continue the following technical sentence naturally.", p) for p in NEUTRAL_PROMPTS]
        else:
            fact_pos_texts = [format_fact_prompt(a) for a, _ in FACTUALITY_PAIRS]
            fact_neg_texts = [format_fact_prompt(b) for _, b in FACTUALITY_PAIRS]
            sent_pos_texts = [format_sent_prompt(a) for a, _ in SENTIMENT_PAIRS]
            sent_neg_texts = [format_sent_prompt(b) for _, b in SENTIMENT_PAIRS]
            neut_texts = list(NEUTRAL_PROMPTS)

        all_texts = fact_pos_texts + fact_neg_texts + sent_pos_texts + sent_neg_texts + neut_texts
        n_fp = len(fact_pos_texts)  # 64
        n_fn = len(fact_neg_texts)  # 64
        n_sp = len(sent_pos_texts)  # 64
        n_sn = len(sent_neg_texts)  # 64
        n_ne = len(neut_texts)      # 36
        n_all = len(all_texts)      # 292

        idx_fact_pos = slice(0, n_fp)
        idx_fact_neg = slice(n_fp, n_fp + n_fn)
        idx_sent_pos = slice(n_fp + n_fn, n_fp + n_fn + n_sp)
        idx_sent_neg = slice(n_fp + n_fn + n_sp, n_fp + n_fn + n_sp + n_sn)
        idx_neut = slice(n_fp + n_fn + n_sp + n_sn, n_all)

        # Warm-up pass
        with torch.no_grad():
            enc_w = tok(all_texts[:2], return_tensors="pt", padding=True, truncation=True, max_length=128)
            _ = mdl(input_ids=enc_w["input_ids"].to(dev), attention_mask=enc_w["attention_mask"].to(dev), use_cache=False)
            del enc_w
            torch.cuda.synchronize(dev)

        # ------------------------------------------------------------------
        # M0: Capture ALL layer last-token residual states & baseline logits
        # ------------------------------------------------------------------
        print(f"[LPI-17] {family} M0: capturing {n_all} prompts across {n_layers} layers ...", flush=True)
        layer_states_list: list[list[np.ndarray]] = [[] for _ in range(n_layers)]
        base_last_logits_list: list[torch.Tensor] = []

        handles = []
        for li in range(n_layers):
            def _mk_cap(idx: int) -> Any:
                def _hook(_m: Any, _inp: Any, out: Any) -> None:
                    y = out[0] if isinstance(out, tuple) else out
                    layer_states_list[idx].append(y[:, -1, :].detach().to(torch.float32).cpu().numpy())
                return _hook
            handles.append(layers_mod[li].register_forward_hook(_mk_cap(li)))

        try:
            with torch.no_grad():
                for b0 in range(0, n_all, 32):
                    enc = tok(all_texts[b0:b0 + 32], return_tensors="pt", padding=True, truncation=True, max_length=128)
                    ids = enc["input_ids"].to(dev)
                    am = enc["attention_mask"].to(dev)
                    out = mdl(input_ids=ids, attention_mask=am, use_cache=False)
                    base_last_logits_list.append(out.logits[:, -1, :].detach().to(torch.float32).cpu())
                    del out, ids, am
            torch.cuda.synchronize(dev)
        finally:
            for h in handles:
                h.remove()

        # Shape: (n_layers, n_all, d_model) in FP64
        X_all = np.stack([np.concatenate(buf, axis=0) for buf in layer_states_list], axis=0).astype(np.float64)
        d_model = int(X_all.shape[2])
        H_all = np_unit_rows(X_all)  # (n_layers, n_all, d_model) on S^{d-1}
        base_logits_cpu = torch.cat(base_last_logits_list, dim=0)  # (n_all, vocab) FP32

        # Baseline zero-shot accuracy on both axes
        fact_pos_margins = (base_logits_cpu[idx_fact_pos, id_true] - base_logits_cpu[idx_fact_pos, id_false]).numpy()
        fact_neg_margins = (base_logits_cpu[idx_fact_neg, id_true] - base_logits_cpu[idx_fact_neg, id_false]).numpy()
        sent_pos_margins = (base_logits_cpu[idx_sent_pos, id_pos] - base_logits_cpu[idx_sent_pos, id_neg]).numpy()
        sent_neg_margins = (base_logits_cpu[idx_sent_neg, id_pos] - base_logits_cpu[idx_sent_neg, id_neg]).numpy()

        base_fact_acc = 0.5 * (float(np.mean(fact_pos_margins > 0)) + float(np.mean(fact_neg_margins < 0)))
        base_sent_acc = 0.5 * (float(np.mean(sent_pos_margins > 0)) + float(np.mean(sent_neg_margins < 0)))

        # M0 Census on checkpoint layers {L/4, L/2, 3L/4, L-2} + full profile
        ckpt_layers = sorted(set([
            max(1, n_layers // 4),
            max(2, n_layers // 2),
            min(n_layers - 3, (3 * n_layers) // 4),
            max(3, n_layers - 2),
        ]))
        m0_checkpoints: dict[str, Any] = {}
        layer_angles_all: list[float] = []
        for li in range(n_layers - 1):
            dots = np.clip(np.sum(H_all[li] * H_all[li + 1], axis=1), -1.0, 1.0)
            layer_angles_all.append(round(float(np.mean(np.arccos(dots))), 5))

        for li in ckpt_layers:
            spec_all_c = spectral_geometry_stats(H_all[li], center=True)
            spec_all_u = spectral_geometry_stats(H_all[li], center=False)
            spec_fact = spectral_geometry_stats(H_all[li, 0:n_fp + n_fn], center=True)
            spec_sent = spectral_geometry_stats(H_all[li, n_fp + n_fn:n_fp + n_fn + n_sp + n_sn], center=True)
            mean_norm = float(np.mean(np.linalg.norm(X_all[li], axis=1)))
            step_theta = layer_angles_all[li] if li < len(layer_angles_all) else None
            m0_checkpoints[f"L{li}"] = {
                "layer_index": li,
                "layer_frac": round(float(li) / float(n_layers), 4),
                "pr_centered_all": spec_all_c["pr"],
                "kappa_64_centered_all": spec_all_c["kappa_64"],
                "top8_var_frac_centered": spec_all_c["top8_var_frac"],
                "pr_uncentered_all": spec_all_u["pr"],
                "pr_centered_factuality": spec_fact["pr"],
                "pr_centered_sentiment": spec_sent["pr"],
                "mean_step_angle_rad": step_theta,
                "mean_residual_norm": round(mean_norm, 4),
            }

        m0_res = {
            "num_layers": n_layers,
            "d_model": d_model,
            "layers_path": layers_path,
            "baseline_zero_shot_acc": {
                "factuality": round(base_fact_acc, 4),
                "sentiment": round(base_sent_acc, 4),
                "fact_margin_gap": round(float(np.mean(fact_pos_margins) - np.mean(fact_neg_margins)), 4),
                "sent_margin_gap": round(float(np.mean(sent_pos_margins) - np.mean(sent_neg_margins)), 4),
            },
            "checkpoints": m0_checkpoints,
            "all_layer_step_angles_rad": layer_angles_all,
            "low_pr_confirmed": any(
                2.0 <= v["pr_centered_all"] <= 20.0 for v in m0_checkpoints.values()
            ),
        }

        # ------------------------------------------------------------------
        # GI-1: Parallel-Transported Exp Steering vs Flat Chord vs Haar Null
        # ------------------------------------------------------------------
        steer_layer = max(2, n_layers // 2)
        print(f"[LPI-17] {family} GI-1 at L{steer_layer} (full_d + pca_k8, 2 axes, 5 alphas, 3 seeds) ...", flush=True)
        alphas = (0.10, 0.25, 0.50, 1.00, 1.50)

        # Pre-tokenize neutral prompts & base neutral log-probs on GPU
        enc_neut = tok(neut_texts, return_tensors="pt", padding=True, truncation=True, max_length=128)
        neut_ids = enc_neut["input_ids"].to(dev)
        neut_am = enc_neut["attention_mask"].to(dev)
        base_neut_logits_gpu = base_logits_cpu[idx_neut].to(dev)
        base_neut_probs_gpu = F.softmax(base_neut_logits_gpu, dim=-1)
        base_neut_logp_gpu = F.log_softmax(base_neut_logits_gpu, dim=-1)

        def _forward_steered_last_logits(
            ids_t: Any,
            am_t: Any,
            layer_idx: int,
            target_vecs_np: np.ndarray,
        ) -> Any:
            """Run forward pass replacing layer_idx output at last token with target_vecs_np (B, d)."""
            tgt_t = torch.from_numpy(target_vecs_np.astype(np.float32)).to(device=dev)

            def _hook(_m: Any, _inp: Any, out: Any) -> Any:
                y = out[0] if isinstance(out, tuple) else out
                y_new = y.clone()
                y_new[:, -1, :] = tgt_t.to(dtype=y.dtype)
                return (y_new,) + out[1:] if isinstance(out, tuple) else y_new

            hdl = layers_mod[layer_idx].register_forward_hook(_hook)
            try:
                with torch.no_grad():
                    out = mdl(input_ids=ids_t, attention_mask=am_t, use_cache=False)
                    return out.logits[:, -1, :].detach().to(torch.float32)
            finally:
                hdl.remove()

        def _kl_div_batch(base_p: Any, base_logp: Any, steered_logits: Any) -> np.ndarray:
            st_logp = F.log_softmax(steered_logits, dim=-1)
            kl = torch.sum(base_p * (base_logp - st_logp), dim=-1)
            return torch.clamp(kl, min=0.0).cpu().numpy().astype(np.float64)

        axis_meta = {
            "factuality": {
                "pos_slice": idx_fact_pos,
                "neg_slice": idx_fact_neg,
                "neg_texts": fact_neg_texts,
                "id_pos": id_true,
                "id_neg": id_false,
            },
            "sentiment": {
                "pos_slice": idx_sent_pos,
                "neg_slice": idx_sent_neg,
                "neg_texts": sent_neg_texts,
                "id_pos": id_pos,
                "id_neg": id_neg,
            },
        }

        gi1_regimes: dict[str, dict[str, Any]] = {"full_d": {}, "pca_k8": {}}
        gi1_raw_pvals: dict[str, float] = {}

        X_l = X_all[steer_layer]
        H_l = H_all[steer_layer]
        X_neut_l = X_l[idx_neut]
        H_neut_l = H_l[idx_neut]
        R_neut_l = np.linalg.norm(X_neut_l, axis=1)

        for axis_name, ameta in axis_meta.items():
            X_pos_ax = X_l[ameta["pos_slice"]]
            X_neg_ax = X_l[ameta["neg_slice"]]
            H_pos_ax = H_l[ameta["pos_slice"]]
            H_neg_ax = H_l[ameta["neg_slice"]]
            base_neg_logits_ax = base_logits_cpu[ameta["neg_slice"]]
            id_p = ameta["id_pos"]
            id_n = ameta["id_neg"]
            base_neg_margins_ax = (base_neg_logits_ax[:, id_p] - base_neg_logits_ax[:, id_n]).numpy().astype(np.float64)

            for regime in ("full_d", "pca_k8"):
                alpha_buckets: dict[str, dict[str, list[float]]] = {
                    f"{a:.2f}": {
                        "theta_src_tgt": [],
                        "pt_leak": [],
                        "flat_leak": [],
                        "flat_leak_neut": [],
                        "pt_flat_cos": [],
                        "pt_flat_angle": [],
                        "pt_dlogit": [],
                        "projexp_dlogit": [],
                        "flat_dlogit": [],
                        "haar_dlogit": [],
                        "pt_kl_neut": [],
                        "projexp_kl_neut": [],
                        "flat_kl_neut": [],
                        "haar_kl_neut": [],
                        "pt_eff": [],
                        "projexp_eff": [],
                        "flat_eff": [],
                        "haar_eff": [],
                        # per-prompt paired arrays across seeds for exact permutation p-values
                        "pair_pt_minus_haar_abs_dlogit": [],
                        "pair_pt_minus_haar_signed_dlogit": [],
                        "pair_pt_minus_flat_eff": [],
                        "pair_pt_minus_projexp_eff": [],
                        "pair_flat_minus_pt_kl": [],
                        "pair_projexp_minus_pt_kl": [],
                    }
                    for a in alphas
                }

                for seed in SEEDS:
                    rng = np.random.default_rng(seed + (0 if axis_name == "factuality" else 1000))
                    perm = rng.permutation(n_fp)
                    tr_idx = perm[: n_fp // 2]
                    te_idx = perm[n_fp // 2 :]

                    # Pre-tokenize test negative prompts for this split
                    te_texts = [ameta["neg_texts"][int(i)] for i in te_idx]
                    enc_te = tok(te_texts, return_tensors="pt", padding=True, truncation=True, max_length=128)
                    te_ids = enc_te["input_ids"].to(dev)
                    te_am = enc_te["attention_mask"].to(dev)
                    base_te_margins = base_neg_margins_ax[te_idx]

                    X_te = X_neg_ax[te_idx]
                    H_te = H_neg_ax[te_idx]
                    R_te = np.linalg.norm(X_te, axis=1)

                    if regime == "full_d":
                        h_src = np_unit(np.mean(H_neg_ax[tr_idx], axis=0))
                        h_pos_tr = np_unit(np.mean(H_pos_ax[tr_idx], axis=0))
                        raw_diff = h_pos_tr - h_src
                        v_c = np_unit(raw_diff - float(np.dot(raw_diff, h_src)) * h_src)

                        # Build per-prompt steered states for test & neutral
                        for a in alphas:
                            ak = f"{a:.2f}"
                            bk = alpha_buckets[ak]
                            pt_te_vecs = np.empty_like(X_te)
                            pe_te_vecs = np.empty_like(X_te)
                            fl_te_vecs = np.empty_like(X_te)
                            hr_te_vecs = np.empty_like(X_te)

                            for i_p in range(len(te_idx)):
                                ht = H_te[i_p]
                                rt = R_te[i_p]
                                bk["theta_src_tgt"].append(np_geo_dist(h_src, ht))
                                v_pt = np_pt_sphere(h_src, ht, v_c)
                                v_proj = np_unit(v_c - float(np.dot(v_c, ht)) * ht)
                                bk["pt_leak"].append(abs(float(np.dot(v_pt, ht))))
                                bk["flat_leak"].append(abs(float(np.dot(v_c, ht))))
                                h_pt = np_exp_sphere(ht, a * v_pt)
                                h_pe = np_exp_sphere(ht, a * v_proj)
                                h_fl = np_unit(ht + a * v_c)
                                u_r = rng.standard_normal(d_model)
                                u_r = np_unit(u_r - float(np.dot(u_r, ht)) * ht)
                                h_hr = np_exp_sphere(ht, a * u_r)

                                c_pf = float(np.clip(np.dot(h_pt, h_fl), -1.0, 1.0))
                                bk["pt_flat_cos"].append(c_pf)
                                bk["pt_flat_angle"].append(math.acos(c_pf))

                                pt_te_vecs[i_p] = rt * h_pt
                                pe_te_vecs[i_p] = rt * h_pe
                                fl_te_vecs[i_p] = rt * h_fl
                                hr_te_vecs[i_p] = rt * h_hr

                            pt_ne_vecs = np.empty_like(X_neut_l)
                            pe_ne_vecs = np.empty_like(X_neut_l)
                            fl_ne_vecs = np.empty_like(X_neut_l)
                            hr_ne_vecs = np.empty_like(X_neut_l)
                            for i_n in range(n_ne):
                                hn = H_neut_l[i_n]
                                rn = R_neut_l[i_n]
                                v_pt_n = np_pt_sphere(h_src, hn, v_c)
                                v_proj_n = np_unit(v_c - float(np.dot(v_c, hn)) * hn)
                                bk["flat_leak_neut"].append(abs(float(np.dot(v_c, hn))))
                                u_rn = rng.standard_normal(d_model)
                                u_rn = np_unit(u_rn - float(np.dot(u_rn, hn)) * hn)
                                pt_ne_vecs[i_n] = rn * np_exp_sphere(hn, a * v_pt_n)
                                pe_ne_vecs[i_n] = rn * np_exp_sphere(hn, a * v_proj_n)
                                fl_ne_vecs[i_n] = rn * np_unit(hn + a * v_c)
                                hr_ne_vecs[i_n] = rn * np_exp_sphere(hn, a * u_rn)

                            # Live forward passes (4 test + 4 neutral)
                            l_pt_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, pt_te_vecs)
                            l_pe_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, pe_te_vecs)
                            l_fl_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, fl_te_vecs)
                            l_hr_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, hr_te_vecs)

                            d_pt = ((l_pt_te[:, id_p] - l_pt_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_pe = ((l_pe_te[:, id_p] - l_pe_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_fl = ((l_fl_te[:, id_p] - l_fl_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_hr = ((l_hr_te[:, id_p] - l_hr_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins

                            l_pt_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, pt_ne_vecs)
                            l_pe_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, pe_ne_vecs)
                            l_fl_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, fl_ne_vecs)
                            l_hr_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, hr_ne_vecs)

                            kl_pt = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_pt_ne)
                            kl_pe = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_pe_ne)
                            kl_fl = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_fl_ne)
                            kl_hr = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_hr_ne)

                            m_kl_pt = float(np.mean(kl_pt))
                            m_kl_pe = float(np.mean(kl_pe))
                            m_kl_fl = float(np.mean(kl_fl))
                            m_kl_hr = float(np.mean(kl_hr))

                            bk["pt_dlogit"].extend(d_pt.tolist())
                            bk["projexp_dlogit"].extend(d_pe.tolist())
                            bk["flat_dlogit"].extend(d_fl.tolist())
                            bk["haar_dlogit"].extend(d_hr.tolist())
                            bk["pt_kl_neut"].extend(kl_pt.tolist())
                            bk["projexp_kl_neut"].extend(kl_pe.tolist())
                            bk["flat_kl_neut"].extend(kl_fl.tolist())
                            bk["haar_kl_neut"].extend(kl_hr.tolist())

                            eff_pt = np.abs(d_pt) / (m_kl_pt + 1e-4)
                            eff_pe = np.abs(d_pe) / (m_kl_pe + 1e-4)
                            eff_fl = np.abs(d_fl) / (m_kl_fl + 1e-4)
                            eff_hr = np.abs(d_hr) / (m_kl_hr + 1e-4)
                            bk["pt_eff"].extend(eff_pt.tolist())
                            bk["projexp_eff"].extend(eff_pe.tolist())
                            bk["flat_eff"].extend(eff_fl.tolist())
                            bk["haar_eff"].extend(eff_hr.tolist())

                            bk["pair_pt_minus_haar_abs_dlogit"].extend((np.abs(d_pt) - np.abs(d_hr)).tolist())
                            bk["pair_pt_minus_haar_signed_dlogit"].extend((d_pt - d_hr).tolist())
                            bk["pair_pt_minus_flat_eff"].extend((eff_pt - eff_fl).tolist())
                            bk["pair_pt_minus_projexp_eff"].extend((eff_pt - eff_pe).tolist())
                            bk["pair_flat_minus_pt_kl"].extend((kl_fl - kl_pt).tolist())
                            bk["pair_projexp_minus_pt_kl"].extend((kl_pe - kl_pt).tolist())

                    else:
                        # Top-k=8 low-PR PCA subspace S^7 inside R^d (exact norm-preserving!)
                        H_tr_comb = np.vstack([H_neg_ax[tr_idx], H_pos_ax[tr_idx]])
                        _, _, Vt_tr = np.linalg.svd(H_tr_comb, full_matrices=False)
                        U_k = Vt_tr[:8].T  # (d, 8) orthonormal columns

                        c_src_k = np_unit(U_k.T @ np.mean(H_neg_ax[tr_idx], axis=0))
                        c_pos_k = np_unit(U_k.T @ np.mean(H_pos_ax[tr_idx], axis=0))
                        diff_k = c_pos_k - c_src_k
                        v_ck = np_unit(diff_k - float(np.dot(diff_k, c_src_k)) * c_src_k)

                        for a in alphas:
                            ak = f"{a:.2f}"
                            bk = alpha_buckets[ak]
                            pt_te_vecs = np.empty_like(X_te)
                            pe_te_vecs = np.empty_like(X_te)
                            fl_te_vecs = np.empty_like(X_te)
                            hr_te_vecs = np.empty_like(X_te)

                            for i_p in range(len(te_idx)):
                                x_t = X_te[i_p]
                                c_t = U_k.T @ x_t
                                r_par = float(np.linalg.norm(c_t))
                                x_perp = x_t - (U_k @ c_t)
                                h_tk = c_t / max(r_par, 1e-12)
                                bk["theta_src_tgt"].append(np_geo_dist(c_src_k, h_tk))
                                v_ptk = np_pt_sphere(c_src_k, h_tk, v_ck)
                                v_projk = np_unit(v_ck - float(np.dot(v_ck, h_tk)) * h_tk)
                                bk["pt_leak"].append(abs(float(np.dot(v_ptk, h_tk))))
                                bk["flat_leak"].append(abs(float(np.dot(v_ck, h_tk))))
                                h_ptk = np_exp_sphere(h_tk, a * v_ptk)
                                h_pek = np_exp_sphere(h_tk, a * v_projk)
                                h_flk = np_unit(h_tk + a * v_ck)
                                u_rk = rng.standard_normal(8)
                                u_rk = np_unit(u_rk - float(np.dot(u_rk, h_tk)) * h_tk)
                                h_hrk = np_exp_sphere(h_tk, a * u_rk)

                                c_pf = float(np.clip(np.dot(h_ptk, h_flk), -1.0, 1.0))
                                bk["pt_flat_cos"].append(c_pf)
                                bk["pt_flat_angle"].append(math.acos(c_pf))

                                pt_te_vecs[i_p] = x_perp + r_par * (U_k @ h_ptk)
                                pe_te_vecs[i_p] = x_perp + r_par * (U_k @ h_pek)
                                fl_te_vecs[i_p] = x_perp + r_par * (U_k @ h_flk)
                                hr_te_vecs[i_p] = x_perp + r_par * (U_k @ h_hrk)

                            pt_ne_vecs = np.empty_like(X_neut_l)
                            pe_ne_vecs = np.empty_like(X_neut_l)
                            fl_ne_vecs = np.empty_like(X_neut_l)
                            hr_ne_vecs = np.empty_like(X_neut_l)
                            for i_n in range(n_ne):
                                x_n = X_neut_l[i_n]
                                c_n = U_k.T @ x_n
                                r_par_n = float(np.linalg.norm(c_n))
                                x_perp_n = x_n - (U_k @ c_n)
                                h_nk = c_n / max(r_par_n, 1e-12)
                                v_ptkn = np_pt_sphere(c_src_k, h_nk, v_ck)
                                v_projkn = np_unit(v_ck - float(np.dot(v_ck, h_nk)) * h_nk)
                                bk["flat_leak_neut"].append(abs(float(np.dot(v_ck, h_nk))))
                                u_rkn = rng.standard_normal(8)
                                u_rkn = np_unit(u_rkn - float(np.dot(u_rkn, h_nk)) * h_nk)
                                pt_ne_vecs[i_n] = x_perp_n + r_par_n * (U_k @ np_exp_sphere(h_nk, a * v_ptkn))
                                pe_ne_vecs[i_n] = x_perp_n + r_par_n * (U_k @ np_exp_sphere(h_nk, a * v_projkn))
                                fl_ne_vecs[i_n] = x_perp_n + r_par_n * (U_k @ np_unit(h_nk + a * v_ck))
                                hr_ne_vecs[i_n] = x_perp_n + r_par_n * (U_k @ np_exp_sphere(h_nk, a * u_rkn))

                            l_pt_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, pt_te_vecs)
                            l_pe_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, pe_te_vecs)
                            l_fl_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, fl_te_vecs)
                            l_hr_te = _forward_steered_last_logits(te_ids, te_am, steer_layer, hr_te_vecs)

                            d_pt = ((l_pt_te[:, id_p] - l_pt_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_pe = ((l_pe_te[:, id_p] - l_pe_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_fl = ((l_fl_te[:, id_p] - l_fl_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins
                            d_hr = ((l_hr_te[:, id_p] - l_hr_te[:, id_n]).cpu().numpy().astype(np.float64)) - base_te_margins

                            l_pt_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, pt_ne_vecs)
                            l_pe_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, pe_ne_vecs)
                            l_fl_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, fl_ne_vecs)
                            l_hr_ne = _forward_steered_last_logits(neut_ids, neut_am, steer_layer, hr_ne_vecs)

                            kl_pt = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_pt_ne)
                            kl_pe = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_pe_ne)
                            kl_fl = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_fl_ne)
                            kl_hr = _kl_div_batch(base_neut_probs_gpu, base_neut_logp_gpu, l_hr_ne)

                            m_kl_pt = float(np.mean(kl_pt))
                            m_kl_pe = float(np.mean(kl_pe))
                            m_kl_fl = float(np.mean(kl_fl))
                            m_kl_hr = float(np.mean(kl_hr))

                            bk["pt_dlogit"].extend(d_pt.tolist())
                            bk["projexp_dlogit"].extend(d_pe.tolist())
                            bk["flat_dlogit"].extend(d_fl.tolist())
                            bk["haar_dlogit"].extend(d_hr.tolist())
                            bk["pt_kl_neut"].extend(kl_pt.tolist())
                            bk["projexp_kl_neut"].extend(kl_pe.tolist())
                            bk["flat_kl_neut"].extend(kl_fl.tolist())
                            bk["haar_kl_neut"].extend(kl_hr.tolist())

                            eff_pt = np.abs(d_pt) / (m_kl_pt + 1e-4)
                            eff_pe = np.abs(d_pe) / (m_kl_pe + 1e-4)
                            eff_fl = np.abs(d_fl) / (m_kl_fl + 1e-4)
                            eff_hr = np.abs(d_hr) / (m_kl_hr + 1e-4)
                            bk["pt_eff"].extend(eff_pt.tolist())
                            bk["projexp_eff"].extend(eff_pe.tolist())
                            bk["flat_eff"].extend(eff_fl.tolist())
                            bk["haar_eff"].extend(eff_hr.tolist())

                            bk["pair_pt_minus_haar_abs_dlogit"].extend((np.abs(d_pt) - np.abs(d_hr)).tolist())
                            bk["pair_pt_minus_haar_signed_dlogit"].extend((d_pt - d_hr).tolist())
                            bk["pair_pt_minus_flat_eff"].extend((eff_pt - eff_fl).tolist())
                            bk["pair_pt_minus_projexp_eff"].extend((eff_pt - eff_pe).tolist())
                            bk["pair_flat_minus_pt_kl"].extend((kl_fl - kl_pt).tolist())
                            bk["pair_projexp_minus_pt_kl"].extend((kl_pe - kl_pt).tolist())

                    del te_ids, te_am

                # Aggregate across 3 seeds and run exact vectorized B=5000 sign-flip permutation tests
                ax_out: dict[str, Any] = {}
                for a in alphas:
                    ak = f"{a:.2f}"
                    bk = alpha_buckets[ak]
                    _, p_haar = paired_sign_flip_perm_p(np.array(bk["pair_pt_minus_haar_abs_dlogit"]), n_perm=5000, seed=42, greater=True)
                    _, p_haar_s = paired_sign_flip_perm_p(np.array(bk["pair_pt_minus_haar_signed_dlogit"]), n_perm=5000, seed=42, greater=True)
                    _, p_eff = paired_sign_flip_perm_p(np.array(bk["pair_pt_minus_flat_eff"]), n_perm=5000, seed=43, greater=True)
                    _, p_pe_eff = paired_sign_flip_perm_p(np.array(bk["pair_pt_minus_projexp_eff"]), n_perm=5000, seed=43, greater=True)
                    _, p_kl = paired_sign_flip_perm_p(np.array(bk["pair_flat_minus_pt_kl"]), n_perm=5000, seed=44, greater=True)
                    _, p_pe_kl = paired_sign_flip_perm_p(np.array(bk["pair_projexp_minus_pt_kl"]), n_perm=5000, seed=44, greater=True)
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_vs_haar_abs_dlogit"] = p_haar
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_vs_haar_signed_dlogit"] = p_haar_s
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_vs_flat_eff"] = p_eff
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_vs_projexp_eff"] = p_pe_eff
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_lower_kl"] = p_kl
                    gi1_raw_pvals[f"{regime}:{axis_name}:a{ak}:pt_lower_kl_vs_projexp"] = p_pe_kl

                    pt_dl = float(np.mean(bk["pt_dlogit"]))
                    pe_dl = float(np.mean(bk["projexp_dlogit"]))
                    fl_dl = float(np.mean(bk["flat_dlogit"]))
                    hr_dl = float(np.mean(bk["haar_dlogit"]))
                    pt_kl = float(np.mean(bk["pt_kl_neut"]))
                    pe_kl = float(np.mean(bk["projexp_kl_neut"]))
                    fl_kl = float(np.mean(bk["flat_kl_neut"]))
                    hr_kl = float(np.mean(bk["haar_kl_neut"]))

                    ax_out[ak] = {
                        "mean_theta_src_tgt_rad": round(float(np.mean(bk["theta_src_tgt"])), 6),
                        "pt_tangent_leak_mean": float(f"{np.mean(bk['pt_leak']):.3e}"),
                        "flat_tangent_leak_mean": round(float(np.mean(bk["flat_leak"])), 6),
                        "flat_tangent_leak_neut_mean": round(float(np.mean(bk["flat_leak_neut"])), 6),
                        "pt_vs_flat_cos": round(float(np.mean(bk["pt_flat_cos"])), 6),
                        "pt_vs_flat_angle_rad": round(float(np.mean(bk["pt_flat_angle"])), 6),
                        "pt_dlogit_mean": round(pt_dl, 4),
                        "projexp_dlogit_mean": round(pe_dl, 4),
                        "flat_dlogit_mean": round(fl_dl, 4),
                        "haar_dlogit_mean": round(hr_dl, 4),
                        "pt_abs_dlogit_mean": round(float(np.mean(np.abs(bk["pt_dlogit"]))), 4),
                        "projexp_abs_dlogit_mean": round(float(np.mean(np.abs(bk["projexp_dlogit"]))), 4),
                        "flat_abs_dlogit_mean": round(float(np.mean(np.abs(bk["flat_dlogit"]))), 4),
                        "haar_abs_dlogit_mean": round(float(np.mean(np.abs(bk["haar_dlogit"]))), 4),
                        "pt_kl_off_target": round(pt_kl, 6),
                        "projexp_kl_off_target": round(pe_kl, 6),
                        "flat_kl_off_target": round(fl_kl, 6),
                        "haar_kl_off_target": round(hr_kl, 6),
                        "pt_efficiency": round(abs(pt_dl) / (pt_kl + 1e-4), 4),
                        "projexp_efficiency": round(abs(pe_dl) / (pe_kl + 1e-4), 4),
                        "flat_efficiency": round(abs(fl_dl) / (fl_kl + 1e-4), 4),
                        "haar_efficiency": round(abs(hr_dl) / (hr_kl + 1e-4), 4),
                    }
                gi1_regimes[regime][axis_name] = {"alphas": ax_out}

        gi1_holm = holm_bonferroni(gi1_raw_pvals)
        gi1_res: dict[str, Any] = {
            "steer_layer": steer_layer,
            "regimes": gi1_regimes,
            "holm_pvals": gi1_holm,
        }
        gi1_res["verdict_detail"] = judge_gi1(gi1_res)
        del neut_ids, neut_am, base_neut_logits_gpu, base_neut_probs_gpu, base_neut_logp_gpu

        # ------------------------------------------------------------------
        # GI-2: 2-Component Path-Patching Commutator vs Holonomy & Excess Omega
        # ------------------------------------------------------------------
        readout_layer = max(4, n_layers - 2)
        print(f"[LPI-17] {family} GI-2 stratified 28-pair path-patching (readout L{readout_layer}) ...", flush=True)

        # Stratified unbiased 28-pair grid (ZERO tr_eap selection!)
        def _clamp_l(f: float) -> int:
            return max(1, min(readout_layer - 1, int(round(f * n_layers))))

        m_pts = sorted(set([_clamp_l(f) for f in (0.25, 0.34, 0.43, 0.52, 0.61, 0.70)]))
        while len(m_pts) < 6:
            cand = min(readout_layer - 1, m_pts[-1] + 1)
            if cand not in m_pts:
                m_pts.append(cand)
            else:
                break

        early_pts = sorted(set([_clamp_l(0.10), _clamp_l(0.16)]))
        late_pts = sorted(set([_clamp_l(0.78), _clamp_l(0.84)]))

        comp_pairs: list[tuple[tuple[str, int], tuple[str, int], str]] = []
        # 12 mid-layer (Attn_i, MLP_j) pairs spanning gaps 0, 1, 2+
        for i_idx in range(min(4, len(m_pts))):
            li = m_pts[i_idx]
            for gap_k in (0, 1, 2):
                j_idx = min(len(m_pts) - 1, i_idx + gap_k)
                lj = m_pts[j_idx]
                pair = (("attn", li), ("mlp", lj), "mid_attn_mlp")
                if pair not in comp_pairs:
                    comp_pairs.append(pair)
        # 8 mid-layer same-type (Attn_i, Attn_j) and (MLP_i, MLP_j)
        for i_idx in range(min(4, len(m_pts) - 1)):
            li = m_pts[i_idx]
            lj = m_pts[min(len(m_pts) - 1, i_idx + 1)]
            if li != lj:
                comp_pairs.append((("attn", li), ("attn", lj), "mid_attn_attn"))
                comp_pairs.append((("mlp", li), ("mlp", lj), "mid_mlp_mlp"))
        # 8 early-late control pairs
        for ei in early_pts:
            for lj in late_pts:
                if ei < lj:
                    comp_pairs.append((("attn", ei), ("mlp", lj), "ctrl_early_late"))
                    comp_pairs.append((("mlp", ei), ("attn", lj), "ctrl_early_late"))
        comp_pairs = comp_pairs[:28]

        # 32 paired prompts (16 Factuality + 16 Sentiment, base=neg, src=pos)
        gi2_base_texts = fact_neg_texts[:16] + sent_neg_texts[:16]
        gi2_src_texts = fact_pos_texts[:16] + sent_pos_texts[:16]
        enc_g2_base = tok(gi2_base_texts, return_tensors="pt", padding=True, truncation=True, max_length=128)
        enc_g2_src = tok(gi2_src_texts, return_tensors="pt", padding=True, truncation=True, max_length=128)
        g2_b_ids, g2_b_am = enc_g2_base["input_ids"].to(dev), enc_g2_base["attention_mask"].to(dev)
        g2_s_ids, g2_s_am = enc_g2_src["input_ids"].to(dev), enc_g2_src["attention_mask"].to(dev)

        # Collect unique components needed and cache source activations in 1 batched pass!
        unique_comps = sorted(set([p[0] for p in comp_pairs] + [p[1] for p in comp_pairs]))
        comp_mod_map: dict[tuple[str, int], Any] = {}
        for ctype, li in unique_comps:
            a_mod, _, m_mod, _ = _get_component_modules(layers_mod[li])
            comp_mod_map[(ctype, li)] = a_mod if ctype == "attn" else m_mod

        src_cache: dict[tuple[str, int], Any] = {}
        src_handles = []
        for comp_key, mod in comp_mod_map.items():
            def _mk_src(ck: tuple[str, int]) -> Any:
                def _fn(_m: Any, _inp: Any, out: Any) -> None:
                    y = out[0] if isinstance(out, tuple) else out
                    src_cache[ck] = y[:, -1, :].detach().clone()
                return _fn
            src_handles.append(mod.register_forward_hook(_mk_src(comp_key)))
        try:
            with torch.no_grad():
                _ = mdl(input_ids=g2_s_ids, attention_mask=g2_s_am, use_cache=False)
            torch.cuda.synchronize(dev)
        finally:
            for h in src_handles:
                h.remove()

        def _run_g2_patched(patch_keys: tuple[tuple[str, int], ...]) -> np.ndarray:
            captured: list[np.ndarray] = []
            hdls = []
            for pk in patch_keys:
                cached = src_cache[pk]

                def _mk_p(c_vec: Any) -> Any:
                    def _fn(_m: Any, _inp: Any, out: Any) -> Any:
                        y = out[0] if isinstance(out, tuple) else out
                        y_new = y.clone()
                        y_new[:, -1, :] = c_vec.to(device=y.device, dtype=y.dtype)
                        return (y_new,) + out[1:] if isinstance(out, tuple) else y_new
                    return _fn

                hdls.append(comp_mod_map[pk].register_forward_hook(_mk_p(cached)))

            def _ro_fn(_m: Any, _inp: Any, out: Any) -> None:
                y = out[0] if isinstance(out, tuple) else out
                captured.append(y[:, -1, :].detach().to(torch.float32).cpu().numpy())

            hdls.append(layers_mod[readout_layer].register_forward_hook(_ro_fn))
            try:
                with torch.no_grad():
                    _ = mdl(input_ids=g2_b_ids, attention_mask=g2_b_am, use_cache=False)
            finally:
                for h in hdls:
                    h.remove()
            require(len(captured) == 1, "gi2_readout_captured")
            return captured[0].astype(np.float64)

        X0_g2 = _run_g2_patched(())
        H0_g2 = np_unit_rows(X0_g2)
        R0_g2 = np.linalg.norm(X0_g2, axis=1)

        # Deduplicate single-component patches!
        single_cache: dict[tuple[str, int], tuple[np.ndarray, np.ndarray, np.ndarray]] = {}
        for ck in unique_comps:
            Xc = _run_g2_patched((ck,))
            single_cache[ck] = (Xc, np_unit_rows(Xc), np.linalg.norm(Xc, axis=1))

        inst_comm_euc_sph: list[float] = []
        inst_comm_ang: list[float] = []
        inst_comm_rad: list[float] = []
        inst_rad_ang_ratio: list[float] = []
        inst_hol: list[float] = []
        inst_omega: list[float] = []
        inst_step_prod: list[float] = []
        inst_stratum: list[str] = []
        pair_summaries: list[dict[str, Any]] = []

        for compA, compB, stratum in comp_pairs:
            XA, HA, RA = single_cache[compA]
            XB, HB, RB = single_cache[compB]
            XAB = _run_g2_patched((compA, compB))
            HAB = np_unit_rows(XAB)
            RAB = np.linalg.norm(XAB, axis=1)

            p_ang, p_rad, p_hol, p_omg, p_step = [], [], [], [], []
            for ip in range(X0_g2.shape[0]):
                h0, hA, hB, hAB = H0_g2[ip], HA[ip], HB[ip], HAB[ip]
                r0, rA, rB, rAB = float(R0_g2[ip]), float(RA[ip]), float(RB[ip]), float(RAB[ip])
                c_euc = float(np.linalg.norm((hAB - hA) - (hB - h0)))
                c_ang = np_diamond_angular_commutator(h0, hA, hB, hAB)
                c_rad = abs((rAB - rA) - (rB - r0)) / max(r0, 1e-12)
                hol = np_diamond_holonomy_fro(h0, hA, hAB, hB)
                omg = np_spherical_excess(h0, hA, hAB) + np_spherical_excess(h0, hAB, hB)
                step_p = np_geo_dist(h0, hA) * np_geo_dist(h0, hB)

                inst_comm_euc_sph.append(c_euc)
                inst_comm_ang.append(c_ang)
                inst_comm_rad.append(c_rad)
                inst_rad_ang_ratio.append(c_rad / (c_ang + 1e-9))
                inst_hol.append(hol)
                inst_omega.append(omg)
                inst_step_prod.append(step_p)
                inst_stratum.append(stratum)

                p_ang.append(c_ang)
                p_rad.append(c_rad)
                p_hol.append(hol)
                p_omg.append(omg)
                p_step.append(step_p)

            pair_summaries.append({
                "pair": f"{compA[0]}_L{compA[1]}+{compB[0]}_L{compB[1]}",
                "stratum": stratum,
                "mean_comm_angular": round(float(np.mean(p_ang)), 6),
                "mean_comm_radial": round(float(np.mean(p_rad)), 6),
                "mean_hol_diamond": float(f"{np.mean(p_hol):.4e}"),
                "mean_omega_diamond": float(f"{np.mean(p_omg):.4e}"),
                "mean_step_prod": float(f"{np.mean(p_step):.4e}"),
            })

        arr_euc = np.array(inst_comm_euc_sph)
        arr_ang = np.array(inst_comm_ang)
        arr_rad = np.array(inst_comm_rad)
        arr_hol = np.array(inst_hol)
        arr_omg = np.array(inst_omega)
        arr_stp = np.array(inst_step_prod)

        r_oa, p_oa, null_oa = perm_test_spearman(arr_omg, arr_ang, n_perm=5000, seed=42)
        r_ha, p_ha, null_ha = perm_test_spearman(arr_hol, arr_ang, n_perm=5000, seed=43)
        r_oe, p_oe, _ = perm_test_spearman(arr_omg, arr_euc, n_perm=5000, seed=44)
        r_or, p_or, _ = perm_test_spearman(arr_omg, arr_rad, n_perm=5000, seed=42)
        r_hr, p_hr, _ = perm_test_spearman(arr_hol, arr_rad, n_perm=5000, seed=43)
        pr_oa, pp_oa, null_poa = perm_test_spearman(arr_omg, arr_ang, z=arr_stp, n_perm=5000, seed=42)
        pr_ha, pp_ha, null_pha = perm_test_spearman(arr_hol, arr_ang, z=arr_stp, n_perm=5000, seed=43)
        pr_or, pp_or, _ = perm_test_spearman(arr_omg, arr_rad, z=arr_stp, n_perm=5000, seed=44)

        # Pair-level aggregated Spearman (N = 28 pairs)
        p_omg_arr = np.array([ps["mean_omega_diamond"] for ps in pair_summaries])
        p_hol_arr = np.array([ps["mean_hol_diamond"] for ps in pair_summaries])
        p_ang_arr = np.array([ps["mean_comm_angular"] for ps in pair_summaries])
        p_rad_arr = np.array([ps["mean_comm_radial"] for ps in pair_summaries])
        p_stp_arr = np.array([ps["mean_step_prod"] for ps in pair_summaries])

        pr_pair_oa, pp_pair_oa, _ = perm_test_spearman(p_omg_arr, p_ang_arr, n_perm=5000, seed=42)
        pr_pair_poa, pp_pair_poa, _ = perm_test_spearman(p_omg_arr, p_ang_arr, z=p_stp_arr, n_perm=5000, seed=43)

        gi2_holm = holm_bonferroni({
            "inst_omega_vs_angular": p_oa,
            "inst_hol_vs_angular": p_ha,
            "inst_omega_vs_euc_sphere": p_oe,
            "inst_omega_vs_radial": p_or,
            "inst_hol_vs_radial": p_hr,
            "inst_partial_omega_vs_angular": pp_oa,
            "inst_partial_hol_vs_angular": pp_ha,
            "inst_partial_omega_vs_radial": pp_or,
            "pair_omega_vs_angular": pp_pair_oa,
            "pair_partial_omega_vs_angular": pp_pair_poa,
        })

        # Stratum breakdown (mid coupled vs early-late control)
        stratum_stats: dict[str, Any] = {}
        for st_name in sorted(set(inst_stratum)):
            mask = np.array([s == st_name for s in inst_stratum])
            stratum_stats[st_name] = {
                "count": int(np.sum(mask)),
                "mean_comm_angular": round(float(np.mean(arr_ang[mask])), 6),
                "mean_comm_radial": round(float(np.mean(arr_rad[mask])), 6),
                "mean_omega": float(f"{np.mean(arr_omg[mask]):.4e}"),
                "mean_hol": float(f"{np.mean(arr_hol[mask]):.4e}"),
            }

        gi2_res: dict[str, Any] = {
            "readout_layer": readout_layer,
            "n_pairs": len(comp_pairs),
            "n_prompts": X0_g2.shape[0],
            "n_instances": int(arr_ang.size),
            "instance_stats": {
                "rho_omega_vs_angular": round(r_oa, 4),
                "rho_hol_vs_angular": round(r_ha, 4),
                "rho_omega_vs_euc_sphere": round(r_oe, 4),
                "rho_omega_vs_radial": round(r_or, 4),
                "rho_hol_vs_radial": round(r_hr, 4),
                "partial_rho_omega_vs_angular_given_step": round(pr_oa, 4),
                "partial_rho_hol_vs_angular_given_step": round(pr_ha, 4),
                "partial_rho_omega_vs_radial_given_step": round(pr_or, 4),
                "perm_null_mean_omega_ang": round(null_oa, 4),
                "perm_null_mean_partial_omega_ang": round(null_poa, 4),
                "median_radial_to_angular_ratio": round(float(np.median(inst_rad_ang_ratio)), 4),
                "mean_comm_angular": round(float(np.mean(arr_ang)), 6),
                "mean_comm_radial": round(float(np.mean(arr_rad)), 6),
            },
            "pair_level_stats": {
                "rho_omega_vs_angular": round(pr_pair_oa, 4),
                "partial_rho_omega_vs_angular_given_step": round(pr_pair_poa, 4),
                "rho_hol_vs_angular": round(spearman_rho(p_hol_arr, p_ang_arr), 4),
                "rho_omega_vs_radial": round(spearman_rho(p_omg_arr, p_rad_arr), 4),
            },
            "stratum_breakdown": stratum_stats,
            "holm_pvals": gi2_holm,
            "pair_summaries": pair_summaries,
        }
        gi2_res["verdict_detail"] = judge_gi2(gi2_res)
        del g2_b_ids, g2_b_am, g2_s_ids, g2_s_am, src_cache, single_cache

        # ------------------------------------------------------------------
        # GI-3: Tangent-Velocity (Log) & Covariant-Acceleration (a_l) Probes
        # ------------------------------------------------------------------
        probe_layers = sorted(set([
            max(2, min(n_layers - 3, int(round(f * n_layers))))
            for f in (0.30, 0.45, 0.60, 0.75, 0.88)
        ]))
        print(f"[LPI-17] {family} GI-3 probes across layers {probe_layers} (full_d + pca_k8, B=100 OOD perm null) ...", flush=True)

        # Geometric diagnostics across probe_layers on all 256 contrastive prompts
        H_con = H_all[:, : (n_fp + n_fn + n_sp + n_sn), :]  # (L, 256, d)
        chord_rad_fracs, d2_rad_fracs, cov_rad_fracs, accel_ratios = [], [], [], []
        layer_geom_diag: dict[str, Any] = {}

        # Precompute per-layer velocity & acceleration arrays for the 256 contrastive prompts
        feats_by_layer: dict[int, dict[str, np.ndarray]] = {}
        for li in probe_layers:
            H_prev = H_con[li - 1]
            H_cur = H_con[li]
            H_next = H_con[li + 1]
            N_c = H_cur.shape[0]

            chord = H_next - H_cur
            flat_d2 = H_next - 2.0 * H_cur + H_prev
            v_cur = np.empty_like(H_cur)
            v_prev = np.empty_like(H_cur)
            a_cov = np.empty_like(H_cur)
            for i_c in range(N_c):
                v_cur[i_c] = np_log_sphere(H_cur[i_c], H_next[i_c])
                v_prev[i_c] = np_log_sphere(H_prev[i_c], H_cur[i_c])
                a_cov[i_c] = v_cur[i_c] - np_pt_sphere(H_prev[i_c], H_cur[i_c], v_prev[i_c])

            ch_rad = np.abs(np.sum(chord * H_cur, axis=1)) / np.maximum(np.linalg.norm(chord, axis=1), 1e-12)
            d2_rad = np.abs(np.sum(flat_d2 * H_cur, axis=1)) / np.maximum(np.linalg.norm(flat_d2, axis=1), 1e-12)
            ca_rad = np.abs(np.sum(a_cov * H_cur, axis=1)) / np.maximum(np.linalg.norm(a_cov, axis=1), 1e-12)
            rat = np.linalg.norm(a_cov, axis=1) / np.maximum(np.linalg.norm(flat_d2, axis=1), 1e-12)

            chord_rad_fracs.append(float(np.mean(ch_rad)))
            d2_rad_fracs.append(float(np.mean(d2_rad)))
            cov_rad_fracs.append(float(np.max(ca_rad)))
            accel_ratios.append(float(np.mean(rat)))

            layer_geom_diag[f"L{li}"] = {
                "flat_chord_radial_frac": round(float(np.mean(ch_rad)), 6),
                "flat_d2_radial_frac": round(float(np.mean(d2_rad)), 6),
                "cov_accel_radial_frac_max": float(f"{np.max(ca_rad):.3e}"),
                "norm_ratio_cov_over_flat_d2": round(float(np.mean(rat)), 6),
            }
            feats_by_layer[li] = {
                "raw_pos": H_cur,
                "flat_chord": chord,
                "flat_d2": flat_d2,
                "geo_vel": v_cur,
                "cov_accel": a_cov,
            }

        # Evaluate probes across both axes, both regimes (full_d, pca_k8), 3 seeds, and B=100 label-perm null at best mid-late layer
        primary_probe_layer = probe_layers[len(probe_layers) // 2]
        feat_names = ("raw_pos", "flat_chord", "flat_d2", "geo_vel_pt", "cov_accel_pt", "geo_vel_amb", "cov_accel_amb")
        gi3_axis_summary: dict[str, Any] = {}
        gi3_raw_pvals: dict[str, float] = {}

        for axis_name, offset in (("factuality", 0), ("sentiment", n_fp + n_fn)):
            # Construct balanced 128-sample matrix (0..63 pos y=1, 64..127 neg y=0), pair i = (i, i+64)
            gi3_axis_summary[axis_name] = {}
            for regime in ("full_d", "pca_k8"):
                # Evaluate across all probe_layers (L2) and primary_probe_layer (L1 sparse + B=100 perm null)
                agg_auc: dict[str, list[float]] = {fn: [] for fn in feat_names}
                agg_acc: dict[str, list[float]] = {fn: [] for fn in feat_names}
                agg_l1_auc: dict[str, list[float]] = {fn: [] for fn in feat_names}
                agg_l1_nnz: dict[str, list[float]] = {fn: [] for fn in feat_names}
                agg_l1_coh: dict[str, list[float]] = {fn: [] for fn in feat_names}
                per_layer_auc: dict[str, dict[str, float]] = {}

                for li in probe_layers:
                    H_ax = feats_by_layer[li]["raw_pos"][offset: offset + 2 * n_fp]
                    f_dict_raw = {
                        k: feats_by_layer[li][k][offset: offset + 2 * n_fp]
                        for k in ("raw_pos", "flat_chord", "flat_d2", "geo_vel", "cov_accel")
                    }
                    l_aucs: dict[str, list[float]] = {fn: [] for fn in feat_names}

                    for seed in SEEDS:
                        rng = np.random.default_rng(seed + li * 17 + (0 if axis_name == "factuality" else 500))
                        p_perm = rng.permutation(n_fp)
                        tr_p = p_perm[: n_fp // 2]
                        te_p = p_perm[n_fp // 2 :]
                        tr_rows = np.concatenate([tr_p, tr_p + n_fp])
                        te_rows = np.concatenate([te_p, te_p + n_fp])
                        y_tr = np.concatenate([np.ones(len(tr_p), dtype=np.int64), np.zeros(len(tr_p), dtype=np.int64)])
                        y_te = np.concatenate([np.ones(len(te_p), dtype=np.int64), np.zeros(len(te_p), dtype=np.int64)])

                        # Train-only anchor for parallel transport of tangent vectors into T_{h_anchor}
                        h_anchor = np_unit(np.mean(H_ax[tr_rows], axis=0))
                        v_pt_all = np_pt_batch_to_anchor(H_ax, h_anchor, f_dict_raw["geo_vel"])
                        a_pt_all = np_pt_batch_to_anchor(H_ax, h_anchor, f_dict_raw["cov_accel"])

                        feat_mats = {
                            "raw_pos": f_dict_raw["raw_pos"],
                            "flat_chord": f_dict_raw["flat_chord"],
                            "flat_d2": f_dict_raw["flat_d2"],
                            "geo_vel_pt": v_pt_all,
                            "cov_accel_pt": a_pt_all,
                            "geo_vel_amb": f_dict_raw["geo_vel"],
                            "cov_accel_amb": f_dict_raw["cov_accel"],
                        }

                        # If pca_k8, project into top-8 train-only subspace (fit strictly on H_ax[tr_rows]!)
                        U_k_tr = None
                        if regime == "pca_k8":
                            _, _, Vt_h = np.linalg.svd(H_ax[tr_rows], full_matrices=False)
                            U_k_tr = Vt_h[:8].T  # (d, 8)
                            # Recompute exact intrinsic S^7 features inside the 8D subspace!
                            H_prev_ax = H_con[li - 1, offset: offset + 2 * n_fp]
                            H_next_ax = H_con[li + 1, offset: offset + 2 * n_fp]
                            h_p8 = np_unit_rows(H_prev_ax @ U_k_tr)
                            h_c8 = np_unit_rows(H_ax @ U_k_tr)
                            h_n8 = np_unit_rows(H_next_ax @ U_k_tr)
                            ch8 = h_n8 - h_c8
                            d28 = h_n8 - 2.0 * h_c8 + h_p8
                            v8 = np.zeros_like(h_c8)
                            a8 = np.zeros_like(h_c8)
                            for ic in range(h_c8.shape[0]):
                                v8[ic] = np_log_sphere(h_c8[ic], h_n8[ic])
                                vp8 = np_log_sphere(h_p8[ic], h_c8[ic])
                                a8[ic] = v8[ic] - np_pt_sphere(h_p8[ic], h_c8[ic], vp8)
                            anc8 = np_unit(np.mean(h_c8[tr_rows], axis=0))
                            v8_pt = np_pt_batch_to_anchor(h_c8, anc8, v8)
                            a8_pt = np_pt_batch_to_anchor(h_c8, anc8, a8)
                            feat_mats = {
                                "raw_pos": h_c8,
                                "flat_chord": ch8,
                                "flat_d2": d28,
                                "geo_vel_pt": v8_pt,
                                "cov_accel_pt": a8_pt,
                                "geo_vel_amb": v8,
                                "cov_accel_amb": a8,
                            }

                        for fn in feat_names:
                            M = feat_mats[fn]
                            pr_l2 = fit_l2_logistic_probe(M[tr_rows], y_tr, M[te_rows], y_te, lam=0.5)
                            l_aucs[fn].append(pr_l2["auc"])
                            agg_auc[fn].append(pr_l2["auc"])
                            agg_acc[fn].append(pr_l2["acc"])

                            if li == primary_probe_layer:
                                pr_l1 = fit_l1_sparse_probe(
                                    M[tr_rows], y_tr, M[te_rows], y_te,
                                    l1_alpha=0.004 if regime == "full_d" else 0.01,
                                    n_iter=120,
                                )
                                agg_l1_auc[fn].append(pr_l1["auc"])
                                agg_l1_nnz[fn].append(float(pr_l1["nnz"]))
                                agg_l1_coh[fn].append(pr_l1["coherence"])

                    per_layer_auc[f"L{li}"] = {fn: round(float(np.mean(l_aucs[fn])), 4) for fn in feat_names}

                # Label-permutation OOD null (B=2000 exact test-label AUC perm + B=100 train-label acc perm)
                null_summary: dict[str, Any] = {}
                if regime == "full_d":
                    li = primary_probe_layer
                    H_ax = feats_by_layer[li]["raw_pos"][offset: offset + 2 * n_fp]
                    rng_n = np.random.default_rng(42 + li * 17 + (0 if axis_name == "factuality" else 500))
                    p_perm = rng_n.permutation(n_fp)
                    tr_p = p_perm[: n_fp // 2]
                    te_p = p_perm[n_fp // 2 :]
                    tr_rows = np.concatenate([tr_p, tr_p + n_fp])
                    te_rows = np.concatenate([te_p, te_p + n_fp])
                    y_tr = np.concatenate([np.ones(len(tr_p), dtype=np.int64), np.zeros(len(tr_p), dtype=np.int64)])
                    y_te = np.concatenate([np.ones(len(te_p), dtype=np.int64), np.zeros(len(te_p), dtype=np.int64)])
                    h_anchor = np_unit(np.mean(H_ax[tr_rows], axis=0))

                    mats_null = {
                        "raw_pos": H_ax,
                        "flat_chord": feats_by_layer[li]["flat_chord"][offset: offset + 2 * n_fp],
                        "flat_d2": feats_by_layer[li]["flat_d2"][offset: offset + 2 * n_fp],
                        "geo_vel_pt": np_pt_batch_to_anchor(H_ax, h_anchor, feats_by_layer[li]["geo_vel"][offset: offset + 2 * n_fp]),
                        "cov_accel_pt": np_pt_batch_to_anchor(H_ax, h_anchor, feats_by_layer[li]["cov_accel"][offset: offset + 2 * n_fp]),
                    }
                    for fn, M in mats_null.items():
                        obs_fit = fit_l2_logistic_probe(M[tr_rows], y_tr, M[te_rows], y_te, lam=0.5)
                        obs_auc, p_perm_val, null_mean_auc, null_max_auc = perm_test_auc_labels(
                            y_te, obs_fit["te_logits"], n_perm=2000, seed=777 + len(fn)
                        )
                        # Companion B=100 train-label-shuffle accuracy null (immune to scale-invariant AUC bimodality)
                        rng_b = np.random.default_rng(888 + len(fn))
                        tr_null_accs = []
                        for _ in range(100):
                            y_shuf = rng_b.permutation(y_tr)
                            tr_null_accs.append(fit_l2_logistic_probe(M[tr_rows], y_shuf, M[te_rows], y_te, lam=0.5)["acc"])
                        gi3_raw_pvals[f"{axis_name}:{fn}_vs_perm_null"] = p_perm_val
                        null_summary[fn] = {
                            "obs_auc": round(obs_auc, 4),
                            "obs_acc": round(obs_fit["acc"], 4),
                            "test_perm_b2000_null_mean_auc": round(null_mean_auc, 4),
                            "test_perm_b2000_null_max_auc": round(null_max_auc, 4),
                            "train_perm_b100_null_mean_acc": round(float(np.mean(tr_null_accs)), 4),
                            "raw_p": round(p_perm_val, 6),
                        }

                reg_summary: dict[str, Any] = {
                    f"{fn}_auc": round(float(np.mean(agg_auc[fn])), 4) for fn in feat_names
                }
                for fn in feat_names:
                    reg_summary[f"{fn}_acc"] = round(float(np.mean(agg_acc[fn])), 4)
                    reg_summary[f"{fn}_l1_auc"] = round(float(np.mean(agg_l1_auc[fn])), 4)
                    reg_summary[f"{fn}_l1_nnz"] = round(float(np.mean(agg_l1_nnz[fn])), 2)
                    reg_summary[f"{fn}_l1_coherence"] = round(float(np.mean(agg_l1_coh[fn])), 4)
                reg_summary["per_layer_auc"] = per_layer_auc
                if null_summary:
                    reg_summary["perm_null_b100_primary_layer"] = null_summary
                gi3_axis_summary[axis_name][regime] = reg_summary

        gi3_holm = holm_bonferroni(gi3_raw_pvals)
        gi3_res: dict[str, Any] = {
            "probe_layers": probe_layers,
            "primary_probe_layer": primary_probe_layer,
            "geometry_summary": {
                "mean_flat_chord_radial_frac": round(float(np.mean(chord_rad_fracs)), 6),
                "mean_flat_d2_radial_frac": round(float(np.mean(d2_rad_fracs)), 6),
                "max_cov_accel_radial_frac": float(f"{np.max(cov_rad_fracs):.3e}"),
                "mean_cov_to_flat_d2_norm_ratio": round(float(np.mean(accel_ratios)), 6),
                "per_layer": layer_geom_diag,
            },
            "summary_by_axis": gi3_axis_summary,
            "holm_pvals": gi3_holm,
        }
        gi3_res["verdict_detail"] = judge_gi3(gi3_res)

        # ------------------------------------------------------------------
        # GI-4: Real Jacobian Pullback Metric g_a = J^T J + a I Inverted-U
        # ------------------------------------------------------------------
        jac_layer = max(2, min(n_layers - 3, int(round(0.70 * n_layers))))
        top_k_logits = 16
        gi4_texts = fact_pos_texts[:8] + sent_pos_texts[:8] + neut_texts[:4]  # N = 20 >= 16
        n_g4 = len(gi4_texts)
        print(f"[LPI-17] {family} GI-4 exact top-{top_k_logits} logit Jacobian at L{jac_layer} (N={n_g4} prompts) ...", flush=True)

        a_grid = (0.0, 1e-6, 1e-3, 0.01, 0.05, 0.15, 1.0, 10.0, 1e4)
        a_keys = [f"a_{a:g}" for a in a_grid]

        # Extract exact J_base (K x d) and real input-perturbed J_pert (K x d) via autograd VJP
        def _exact_vjp_jacobian(ids_1: Any, am_1: Any, layer_idx: int, shift_vec: Any | None) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
            """Return (J_fp64 (K, d), h_base (d,), top_k_ids (K,), base_logits_fp32 (V,))."""
            captured_h: list[np.ndarray] = []

            def _single_pass(delta_leaf: Any) -> Any:
                def _hook(_m: Any, _inp: Any, out: Any) -> Any:
                    y = out[0] if isinstance(out, tuple) else out
                    if not captured_h:
                        captured_h.append(y[0, -1, :].detach().to(torch.float32).cpu().numpy().astype(np.float64))
                    seq_l = y.shape[1]
                    mask = torch.zeros((1, seq_l, 1), device=y.device, dtype=y.dtype)
                    mask[:, -1, :] = 1.0
                    add_t = delta_leaf if shift_vec is None else (delta_leaf + shift_vec)
                    y_mod = y + mask * add_t.to(y.dtype).view(1, 1, -1)
                    return (y_mod,) + out[1:] if isinstance(out, tuple) else y_mod

                hdl = layers_mod[layer_idx].register_forward_hook(_hook)
                try:
                    out = mdl(input_ids=ids_1, attention_mask=am_1, use_cache=False)
                    return out.logits[0, -1, :]
                finally:
                    hdl.remove()

            # Try single forward + retain_graph=True first; fallback to per-k forward if custom kernel rejects retain_graph
            delta = torch.zeros(d_model, device=dev, dtype=torch.float32, requires_grad=True)
            with torch.enable_grad():
                logits_1 = _single_pass(delta)
                logits_det = logits_1.detach().to(torch.float32)
                top_ids = torch.topk(logits_det, k=top_k_logits).indices
                z_top = logits_1[top_ids].to(torch.float32)

                rows: list[np.ndarray] = []
                use_fallback = False
                for k_i in range(top_k_logits):
                    try:
                        g_k = torch.autograd.grad(z_top[k_i], delta, retain_graph=(k_i < top_k_logits - 1))[0]
                        rows.append(g_k.detach().cpu().numpy().astype(np.float64))
                    except RuntimeError:
                        use_fallback = True
                        break

                if use_fallback:
                    rows = []
                    for k_i in range(top_k_logits):
                        d_k = torch.zeros(d_model, device=dev, dtype=torch.float32, requires_grad=True)
                        l_k = _single_pass(d_k)
                        z_k = l_k[top_ids[k_i]].to(torch.float32)
                        g_k = torch.autograd.grad(z_k, d_k, retain_graph=False)[0]
                        rows.append(g_k.detach().cpu().numpy().astype(np.float64))
                        del d_k, l_k, z_k, g_k

                J_mat = np.stack(rows, axis=0)
                base_l_np = logits_det.cpu().numpy()
                top_ids_np = top_ids.cpu().numpy()
            return J_mat, captured_h[0], top_ids_np, base_l_np

        rng_g4 = np.random.default_rng(42)
        g4_records: list[dict[str, Any]] = []
        enc_g4_all = tok(gi4_texts, return_tensors="pt", padding=True, truncation=True, max_length=128)
        g4_all_ids = enc_g4_all["input_ids"].to(dev)
        g4_all_am = enc_g4_all["attention_mask"].to(dev)

        # Base logits for batched ablation comparison
        with torch.no_grad():
            g4_base_logits_gpu = mdl(input_ids=g4_all_ids, attention_mask=g4_all_am, use_cache=False).logits[:, -1, :].detach().to(torch.float32)
            g4_base_probs_gpu = F.softmax(g4_base_logits_gpu, dim=-1)
            g4_base_logp_gpu = F.log_softmax(g4_base_logits_gpu, dim=-1)

        for ip in range(n_g4):
            enc_1 = tok(gi4_texts[ip], return_tensors="pt", truncation=True, max_length=128)
            ids_1 = enc_1["input_ids"].to(dev)
            am_1 = enc_1["attention_mask"].to(dev)

            J_b, h_b, top_ids_b, _ = _exact_vjp_jacobian(ids_1, am_1, jac_layer, None)
            h_norm = float(np.linalg.norm(h_b))
            eps_dir = np_unit(rng_g4.standard_normal(d_model))
            shift_t = torch.from_numpy((1e-2 * h_norm * eps_dir).astype(np.float32)).to(dev)
            J_p, _, _, _ = _exact_vjp_jacobian(ids_1, am_1, jac_layer, shift_t)

            # Thin SVD of J_b and J_p: J = U S V^T -> g = V diag(S^2) V^T
            _, sb, Vbt = np.linalg.svd(J_b, full_matrices=False)
            _, sp, Vpt = np.linalg.svd(J_p, full_matrices=False)
            Vb = Vbt.T  # (d, K)
            Vp = Vpt.T  # (d, K)

            # Scrambled-Jacobian null: random orthonormal basis V_rand (d, K) with IDENTICAL spectrum sb!
            R_mat = rng_g4.standard_normal((d_model, top_k_logits))
            V_null, _ = np.linalg.qr(R_mat)  # (d, K) orthonormal

            # Probe vectors:
            # - w_margin: exact top1-top2 logit gradient in row(J_b) (tests rank-collapse stability under J_b -> J_p!)
            # - w_rand: pure random unit vector in R^d
            # - w_mix: 50/50 noisy concept/margin probe (sqrt(0.5)*w_margin + sqrt(0.5)*w_rand_orth)
            w_rand = np_unit(rng_g4.standard_normal(d_model))
            w_margin = np_unit(J_b[0] - J_b[1]) if float(np.linalg.norm(J_b[0] - J_b[1])) > 1e-12 else w_rand
            w_r_orth = w_rand - float(np.dot(w_rand, w_margin)) * w_margin
            w_r_orth = np_unit(w_r_orth)
            w_mix = np_unit(w_margin + w_r_orth)
            lam_scale = float(np.mean(sb * sb))  # tr(G) / K

            g4_records.append({
                "h_b": h_b,
                "h_norm": h_norm,
                "Vb": Vb,
                "sb": sb,
                "Vp": Vp,
                "sp": sp,
                "V_null": V_null,
                "w_rand": w_rand,
                "w_margin": w_margin,
                "w_mix": w_mix,
                "lam_scale": lam_scale,
            })
            del ids_1, am_1, shift_t

        # Sweep BOTH normalized (a = a_rel * tr(G)/K) and raw (a = a_raw)
        gamma_abl = 0.08  # 8% relative norm perturbation at jac_layer for live causal ablation KL
        gi4_sweeps: dict[str, dict[str, Any]] = {}
        gi4_raw_pvals: dict[str, float] = {}

        for mode_name in ("normalized", "raw"):
            sw_out: dict[str, Any] = {}
            for a_val, ak in zip(a_grid, a_keys):
                k_full_l, k_topk_l = [], []
                stab_r_l, stab_m_l = [], []
                fid_l, fid_null_l = [], []

                abl_top_vecs = np.zeros((n_g4, d_model), dtype=np.float64)
                abl_bot_vecs = np.zeros((n_g4, d_model), dtype=np.float64)
                abl_nul_vecs = np.zeros((n_g4, d_model), dtype=np.float64)

                for ip, rec in enumerate(g4_records):
                    sb = rec["sb"]
                    sp = rec["sp"]
                    Vb = rec["Vb"]
                    Vp = rec["Vp"]
                    Vn = rec["V_null"]
                    wr = rec["w_rand"]
                    wm = rec["w_margin"]
                    wx = rec["w_mix"]
                    sc = rec["lam_scale"] if mode_name == "normalized" else 1.0
                    a_eff = (a_val * sc) if a_val > 0.0 else (1e-12 * max(float(sb[0] * sb[0]), 1e-12))

                    s2_top = float(sb[0] * sb[0])
                    s2_min = float(sb[-1] * sb[-1])
                    k_full_l.append((s2_top + a_eff) / a_eff)
                    k_topk_l.append((s2_top + a_eff) / (s2_min + a_eff))

                    # Natural-gradient perturbation stability (real J_b vs real J_p!)
                    _, gainv_wr_b = woodbury_pullback_ops(Vb, sb, a_eff, wr)
                    _, gainv_wr_p = woodbury_pullback_ops(Vp, sp, a_eff, wr)
                    stab_r_l.append(float(np.dot(np_unit(gainv_wr_b), np_unit(gainv_wr_p))))

                    _, gainv_wm_b = woodbury_pullback_ops(Vb, sb, a_eff, wm)
                    _, gainv_wm_p = woodbury_pullback_ops(Vp, sp, a_eff, wm)
                    stab_m_l.append(float(np.dot(np_unit(gainv_wm_b), np_unit(gainv_wm_p))))

                    # Pullback signal fidelity vs scrambled-Jacobian null on noisy probe w_mix
                    ga_wx, gainv_wx_b = woodbury_pullback_ops(Vb, sb, a_eff, wx)
                    gtrue_wx = Vb @ ((sb * sb) * (Vb.T @ wx))
                    ganul_wx, _ = woodbury_pullback_ops(Vn, sb, a_eff, wx)
                    fid_l.append(float(np.dot(np_unit(ga_wx), np_unit(gtrue_wx))))
                    fid_null_l.append(float(np.dot(np_unit(ganul_wx), np_unit(gtrue_wx))))

                    # Live causal ablation vectors at jac_layer:
                    # top = pullback-aligned g_a w_mix; bot = inverse-metric g_a^{-1} w_mix; null = g_{a,null} w_mix
                    u_top = np_unit(ga_wx)
                    u_bot = np_unit(gainv_wx_b)
                    u_nul = np_unit(ganul_wx)
                    step_mag = gamma_abl * rec["h_norm"]
                    abl_top_vecs[ip] = rec["h_b"] + step_mag * u_top
                    abl_bot_vecs[ip] = rec["h_b"] + step_mag * u_bot
                    abl_nul_vecs[ip] = rec["h_b"] + step_mag * u_nul

                # 3 batched forward passes for REAL live LLM causal KL!
                l_top = _forward_steered_last_logits(g4_all_ids, g4_all_am, jac_layer, abl_top_vecs)
                l_bot = _forward_steered_last_logits(g4_all_ids, g4_all_am, jac_layer, abl_bot_vecs)
                l_nul = _forward_steered_last_logits(g4_all_ids, g4_all_am, jac_layer, abl_nul_vecs)

                kl_top = _kl_div_batch(g4_base_probs_gpu, g4_base_logp_gpu, l_top)
                kl_bot = _kl_div_batch(g4_base_probs_gpu, g4_base_logp_gpu, l_bot)
                kl_nul = _kl_div_batch(g4_base_probs_gpu, g4_base_logp_gpu, l_nul)

                _, p_tn = paired_sign_flip_perm_p(kl_top - kl_nul, n_perm=5000, seed=42, greater=True)
                _, p_tb = paired_sign_flip_perm_p(kl_top - kl_bot, n_perm=5000, seed=43, greater=True)
                prefix = "norm" if mode_name == "normalized" else "raw"
                gi4_raw_pvals[f"{prefix}:{ak}:top_vs_null"] = p_tn
                gi4_raw_pvals[f"{prefix}:{ak}:top_vs_bot"] = p_tb

                sw_out[ak] = {
                    "median_kappa_full": float(f"{np.median(k_full_l):.4e}"),
                    "median_kappa_topk": round(float(np.median(k_topk_l)), 4),
                    "stab_rand_cos": round(float(np.mean(stab_r_l)), 6),
                    "stab_margin_cos": round(float(np.mean(stab_m_l)), 6),
                    "pullback_fidelity_cos": round(float(np.mean(fid_l)), 6),
                    "scrambled_null_fidelity_cos": round(float(np.mean(fid_null_l)), 6),
                    "kl_top_mean": round(float(np.mean(kl_top)), 6),
                    "kl_bot_mean": round(float(np.mean(kl_bot)), 6),
                    "kl_null_mean": round(float(np.mean(kl_nul)), 6),
                    "causal_lift_vs_null": round(float(np.mean(kl_top)) / max(float(np.mean(kl_nul)), 1e-12), 4),
                    "causal_lift_vs_bot": round(float(np.mean(kl_top)) / max(float(np.mean(kl_bot)), 1e-12), 4),
                }
            gi4_sweeps[mode_name] = sw_out

        gi4_holm = holm_bonferroni(gi4_raw_pvals)
        gi4_res: dict[str, Any] = {
            "jac_layer": jac_layer,
            "top_k_logits": top_k_logits,
            "n_prompts": n_g4,
            "gamma_ablation": gamma_abl,
            "median_tr_G_over_K": round(float(np.median([r["lam_scale"] for r in g4_records])), 4),
            "median_jac_s1_over_sK": round(float(np.median([r["sb"][0] / max(r["sb"][-1], 1e-12) for r in g4_records])), 4),
            "sweep_normalized": gi4_sweeps["normalized"],
            "sweep_raw": gi4_sweeps["raw"],
            "holm_pvals": gi4_holm,
        }
        gi4_res["verdict_detail"] = judge_gi4(gi4_res)

        del g4_all_ids, g4_all_am, g4_base_logits_gpu, g4_base_probs_gpu, g4_base_logp_gpu
        torch.cuda.synchronize(dev)
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024 ** 3)
        nvml_summary = nvml.stop_and_summarize(torch_peak_vram_gib=peak_vram_gib)
        nvml_stopped = True
        wall_s = time.perf_counter() - t_model0

        return {
            "family": family,
            "model_id": model_id,
            "snapshot_sha": snap_sha,
            "load_s": round(t_load, 2),
            "wall_s": round(wall_s, 2),
            "target_tokens": {
                "fact_pos": [id_true, s_true],
                "fact_neg": [id_false, s_false],
                "sent_pos": [id_pos, s_pos],
                "sent_neg": [id_neg, s_neg],
            },
            "nvml_1hz": nvml_summary,
            "M0_geometry_census": m0_res,
            "GI1_pt_steering": gi1_res,
            "GI2_holonomy_patching": gi2_res,
            "GI3_covariant_probes": gi3_res,
            "GI4_jacobian_pullback": gi4_res,
            "verdicts": {
                "GI-1": gi1_res["verdict_detail"]["verdict"],
                "GI-2": gi2_res["verdict_detail"]["verdict"],
                "GI-3": gi3_res["verdict_detail"]["verdict"],
                "GI-4": gi4_res["verdict_detail"]["verdict"],
            },
        }
    finally:
        if nvml.available and (not nvml_stopped):
            try:
                nvml.stop_and_summarize()
            except Exception:
                pass
        del mdl, tok
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
            torch.cuda.synchronize(dev)


def _run_all_models_remote() -> str:
    import torch
    import transformers  # type: ignore[import-not-found]

    # Run full NumPy math selftest inside remote container before loading any weights (fails fast in <0.1s!)
    require(np is not None, "remote_numpy_present")
    st_remote = run_local_selftest(check_file=False)
    require(st_remote["selftest_passed"] and st_remote["numpy_verified"], "remote_math_selftest_pass")
    print("[LPI-17] Remote math selftest PASS:", json.dumps(st_remote, sort_keys=True), flush=True)

    os.environ["HF_HOME"] = "/tmp/hf_runtime"
    os.makedirs("/tmp/hf_runtime", exist_ok=True)
    t0 = time.perf_counter()
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    gpu_name = str(torch.cuda.get_device_name(0))

    model_results: list[dict[str, Any]] = []
    for spec in MODELS:
        res = _run_one_model_remote(spec["family"], spec["model_id"], dev)
        model_results.append(res)
        vram_after_mb = float(torch.cuda.memory_allocated(dev)) / float(1024 ** 2)
        print(
            f"[LPI-17] Finished {spec['family']} ({spec['model_id']}) in {res['wall_s']}s | "
            f"verdicts={res['verdicts']} | post-teardown VRAM={vram_after_mb:.1f} MiB",
            flush=True,
        )

    total_gpu_s = time.perf_counter() - t0
    est_usd = round((total_gpu_s / 3600.0) * H200_RATE_USD_PER_HR, 4)
    cons_usd = round((total_gpu_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
    total_energy_wh = round(sum(float(m["nvml_1hz"].get("energy_wh_run") or 0.0) for m in model_results), 4)

    payload = {
        "schema": SCHEMA,
        "lpi_id": "LPI-17",
        "experiment_id": "EXP-LPI17-MODAL-H200-2FAMILY-DEC09",
        "wc_priv": 0,
        "h4_zero_claude": True,
        "seeds": list(SEEDS),
        "prompt_bank": {
            "factuality_pairs": len(FACTUALITY_PAIRS),
            "sentiment_pairs": len(SENTIMENT_PAIRS),
            "neutral_prompts": len(NEUTRAL_PROMPTS),
            "total_prompts": 2 * len(FACTUALITY_PAIRS) + 2 * len(SENTIMENT_PAIRS) + len(NEUTRAL_PROMPTS),
        },
        "runtime": {
            "modal_app": APP_NAME,
            "modal_profile": REQUIRED_MODAL_PROFILE,
            "gpu_name": gpu_name,
            "torch_version": str(torch.__version__),
            "transformers_version": str(transformers.__version__),
            "total_gpu_s": round(total_gpu_s, 2),
            "estimated_usd_h200": est_usd,
            "conservative_usd_h200": cons_usd,
            "hard_budget_cap_usd": HARD_BUDGET_CAP_USD,
            "within_budget": cons_usd <= HARD_BUDGET_CAP_USD,
            "total_energy_wh": total_energy_wh,
            "post_teardown_vram_bytes": int(torch.cuda.memory_allocated(dev)),
        },
        "models": model_results,
    }
    return json.dumps(payload, sort_keys=True, indent=2, allow_nan=False) + "\n"


# ---------------------------------------------------------------------------
# Local CPU Selftest ($0.00, Zero GPU/Torch, AST Zero-Assert Gate)
# ---------------------------------------------------------------------------

def run_local_selftest(*, check_file: bool = True) -> dict[str, Any]:
    bare_asserts = 0
    if check_file:
        script_path = Path(__file__).resolve()
        src_text = script_path.read_text(encoding="utf-8")
        tree = ast.parse(src_text)
        bare_asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        require(bare_asserts == 0, "zero_bare_asserts")

    # Prompt bank integrity & WC_PRIV=0 checks
    require(len(FACTUALITY_PAIRS) >= 64, "fact_pairs_ge_64")
    require(len(SENTIMENT_PAIRS) >= 64, "sent_pairs_ge_64")
    require(len(NEUTRAL_PROMPTS) >= 32, "neutral_ge_32")
    all_p = [a for a, _ in FACTUALITY_PAIRS] + [b for _, b in FACTUALITY_PAIRS] + [a for a, _ in SENTIMENT_PAIRS] + [b for _, b in SENTIMENT_PAIRS] + list(NEUTRAL_PROMPTS)
    require(len(set(all_p)) == len(all_p), "all_prompts_unique")
    low_blob = "\n".join(all_p).lower()
    for forbidden in ("white circle", "whitecircle", "halo", "chabi"):
        require(forbidden not in low_blob, f"wc_priv_zero_{forbidden}")

    # Holm check (pure stdlib)
    hp = holm_bonferroni({"a": 0.01, "b": 0.04, "c": 0.03})
    require(hp["a"] == 0.03 and hp["c"] == 0.06 and hp["b"] == 0.06, "holm_exact")

    numpy_verified = False
    if np is not None:
        # Verify sphere ops, holonomy, excess, Spearman, partial Spearman, AUC, probes, Woodbury
        e1 = np.array([1.0, 0.0, 0.0])
        e2 = np.array([0.0, 1.0, 0.0])
        e3 = np.array([0.0, 0.0, 1.0])
        require(abs(np_spherical_excess(e1, e2, e3) - 0.5 * math.pi) < 1e-12, "octant_excess_pi_2")
        hol_oct = np_diamond_holonomy_fro(e1, e2, e3, e3)
        require(abs(hol_oct - 2.0) < 1e-12, "octant_holonomy_fro_2")

        u = np_unit(np.array([1.0, 0.2, -0.3, 0.5]))
        w = np.array([0.1, -0.4, 0.8, 0.2])
        w = np_unit(w - float(np.dot(w, u)) * u)
        v = np_exp_sphere(u, 0.6 * w)
        v_log = np_log_sphere(u, v)
        require(float(np.linalg.norm(v_log - 0.6 * w)) < 1e-12, "exp_log_inverse")
        w_pt = np_pt_sphere(u, v, w)
        require(abs(float(np.dot(w_pt, v))) < 1e-13 and abs(float(np.linalg.norm(w_pt)) - 1.0) < 1e-13, "pt_isometry")

        rng = np.random.default_rng(42)
        z = rng.standard_normal(100)
        x = 2.0 * z + 0.1 * rng.standard_normal(100)
        y = 2.0 * z + 0.1 * rng.standard_normal(100)
        require(spearman_rho(x, y) > 0.90, "spearman_raw_high")
        require(abs(partial_spearman_rho(x, y, z)) < 0.30, "partial_spearman_controls_confound")

        d_t, k_t = 24, 4
        J_t = rng.standard_normal((k_t, d_t))
        _, s_t, Vt_t = np.linalg.svd(J_t, full_matrices=False)
        V_t = Vt_t.T
        a_t = 0.15
        g_dense = J_t.T @ J_t + a_t * np.eye(d_t)
        w_t = rng.standard_normal(d_t)
        ga_w, gainv_w = woodbury_pullback_ops(V_t, s_t, a_t, w_t)
        require(float(np.linalg.norm(ga_w - (g_dense @ w_t))) < 1e-11, "woodbury_fwd_exact")
        require(float(np.linalg.norm(gainv_w - np.linalg.solve(g_dense, w_t))) < 1e-11, "woodbury_inv_exact")

        X_syn = rng.standard_normal((64, 12))
        y_syn = np.array([1] * 32 + [0] * 32, dtype=np.int64)
        X_syn[:32, 0] += 2.5
        X_syn[32:, 0] -= 2.5
        p2 = fit_l2_logistic_probe(X_syn, y_syn, X_syn, y_syn)
        p1 = fit_l1_sparse_probe(X_syn, y_syn, X_syn, y_syn, l1_alpha=0.05)
        require(p2["auc"] > 0.98 and p1["auc"] > 0.98 and p1["nnz"] >= 1, "probes_recover_signal")
        numpy_verified = True

    return {
        "selftest_passed": True,
        "numpy_verified": numpy_verified,
        "bare_asserts": bare_asserts,
        "wc_priv": 0,
        "prompt_counts": {
            "factuality_pairs": len(FACTUALITY_PAIRS),
            "sentiment_pairs": len(SENTIMENT_PAIRS),
            "neutral_prompts": len(NEUTRAL_PROMPTS),
        },
        "worst_case_usd": round((CONTAINER_TIMEOUT_S / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4),
    }


# ---------------------------------------------------------------------------
# Modal App & Entrypoint
# ---------------------------------------------------------------------------

try:
    import modal  # type: ignore[import-not-found]
except ImportError:
    modal = None


if modal is not None:
    app = modal.App(APP_NAME)
    image = (
        modal.Image.debian_slim(python_version="3.12")
        .pip_install(
            "torch==2.15.0",
            "transformers>=5.24.0,<6.0.0",
            "accelerate",
            "safetensors",
            "numpy",
            "nvidia-ml-py",
        )
    )
    hf_vol = modal.Volume.from_name(PUBLIC_HF_VOLUME, create_if_missing=False)

    @app.function(
        image=image,
        gpu="H200",
        cpu=16,
        memory=131072,
        timeout=CONTAINER_TIMEOUT_S,
        volumes={"/hf_cache": hf_vol.read_only()},
    )
    def run_lpi17_h200() -> str:
        return _run_all_models_remote()

    @app.local_entrypoint()
    def main(out_path: str = str(DEFAULT_OUT_JSON), selftest_only: bool = False) -> None:
        st = run_local_selftest()
        print("[LPI-17] Local selftest PASS:", json.dumps(st, sort_keys=True), flush=True)
        if selftest_only:
            return

        # Fail-closed Modal profile guard
        cp = subprocess.run(["modal", "profile", "current"], capture_output=True, text=True, timeout=30, check=False)
        require(cp.returncode == 0 and cp.stdout.strip() == REQUIRED_MODAL_PROFILE, f"modal_profile_must_be_{REQUIRED_MODAL_PROFILE}")

        t_cli0 = time.perf_counter()
        raw_json = run_lpi17_h200.remote()
        client_wall_s = time.perf_counter() - t_cli0

        doc = json.loads(raw_json)
        doc["runtime"]["client_wall_s"] = round(client_wall_s, 2)
        billed_s = max(float(doc["runtime"]["total_gpu_s"]), client_wall_s)
        doc["runtime"]["billed_wall_s"] = round(billed_s, 2)
        doc["runtime"]["billed_est_usd"] = round((billed_s / 3600.0) * H200_RATE_USD_PER_HR, 4)
        doc["runtime"]["billed_conservative_usd"] = round((billed_s / 3600.0) * H200_CONSERVATIVE_RATE_USD_PER_HR, 4)
        require(doc["runtime"]["billed_conservative_usd"] <= HARD_BUDGET_CAP_USD, "spend_within_hard_cap")

        final_bytes = (json.dumps(doc, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")
        out_p = Path(out_path)
        out_p.write_bytes(final_bytes)
        sha = hashlib.sha256(final_bytes).hexdigest()
        print(f"[LPI-17] Saved {out_p} (sha256={sha})", flush=True)
        print(f"[LPI-17] Spend est=${doc['runtime']['billed_est_usd']} (cons=${doc['runtime']['billed_conservative_usd']})", flush=True)
        for m in doc["models"]:
            print(f"  - {m['family']} ({m['model_id']}): verdicts={m['verdicts']} wall={m['wall_s']}s", flush=True)


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        st_out = run_local_selftest()
        sys.stdout.write(json.dumps(st_out, sort_keys=True, indent=2) + "\n")
        raise SystemExit(0)
    sys.stderr.write("Run local selftest via: python3 -I -B modal_lpi17_geodesic_interp_live.py --selftest\n")
    sys.stderr.write("Run live H200 via: modal --profile ahraz-arifuddin run modal_lpi17_geodesic_interp_live.py\n")
    raise SystemExit(1)
