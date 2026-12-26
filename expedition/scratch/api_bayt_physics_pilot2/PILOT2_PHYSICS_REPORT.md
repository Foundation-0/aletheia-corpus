# Bayt al-Hikma Archaeology, Pilot 2: Historical Physics, Optics, Mechanics, Astronomy & Acoustics

Generated 2026-12-16 05:50 UTC by `bayt_physics_pilot2.py` (API Instrument #2, per PI directive LPI-103). The run used Message Batches only, with no chat calls. Pilot 1's pricing, guard, ledger and exact-Q evaluator were imported unchanged. H4 scope: historical physics, optics, mechanics, astronomy, acoustics and physics-facing mathematics.

## Summary

- Models (live discovery): Stage 1 `claude-haiku-5-5`, Stage 3 `claude-opus-5-5`. Batches: `msgbatch_01V7hUPbhuHvQjPzby2Q9S8w`, `msgbatch_01Tk6E5C3YSevxhveWb35oBR`.
- Chunks: 240 (5 catalog negative controls), 29 sources; 0 overlap with Pilot 1 spans; parsed 240.
- Concrete operators (non-control): 149. Domains: {"astronomy": 75, "optics": 29, "pure_mathematics": 24, "geodesy": 10, "none": 3, "statics_hydrostatics": 3, "acoustics": 3, "kinematics": 2}.
- Claim quotes for concrete operators: {"NONE": 50, "NOT_FOUND": 6, "VERBATIM": 93} (VERBATIM = the quote was found character-for-character in the passage).
- Exact-Q verdicts (all parsed): {"NO_CLAIM": 202, "TRUE": 37, "UNDECIDED": 1}. TRUE on concrete operators: 37, of which 34 also have a verbatim quote.
- Survivors (priority >= 3, readable): 70; interposed: 48; frontier-audited: 14.
- Frontier verdicts: novelty {"N0": 14, "N1": 0}; unfaithful extractions pruned: 0; bridges TRUE 0, FALSE_FRIEND 82, UNDETERMINED 2.
- Lean 4 v4.36.0 local check: 24/35 blueprints compile with `#print axioms` empty.
- Negative controls correctly rejected: 5/5.
- Spend: 1.626763 USD of the 10.00 cap. Net prompt-cache savings were 0.127394 USD.

## Corpus availability (read before interpreting coverage)

Several figures named in the directive have **no primary full text** in this dataset. Their folders hold only small modern catalog stubs: al-Khāzinī (*Mīzān al-Ḥikma*: a 7-row specific-gravity table), Kamāl al-Dīn al-Fārisī (*Tanqīḥ al-Manāẓir*), the Banū Mūsā and al-Jazarī (*Ḥiyal*), Taqī al-Dīn, al-Ṭūsī's *Shakl al-qaṭṭāʿ*, and the al-Battānī / *Tafhīm* catalogs. Ibn al-Shāṭir and al-Ṭūsī's *Tadhkira* (where the Ṭūsī couple appears) are absent. Al-Kindī and al-Fārābī acoustics are reached only through Sezgin and the *Mafātīḥ*. These figures are therefore covered only by Sezgin's GAS IV/V/VI secondary passages and by targeted keyword sampling. Catalog stubs were not treated as primary evidence.

## Operator families (concrete operators)

| family | n |
|---|---|
| epicycle_eccentric_model | 22 |
| planetary_parameter | 20 |
| plane_geometry | 18 |
| vision_ray_geometry | 13 |
| spherical_trigonometry | 12 |
| chord_sine_table | 10 |
| none | 7 |
| optics_reflection | 7 |
| conic_sections | 5 |
| geodesy_earth_measure | 5 |
| number_ratio_theory | 5 |
| optics_refraction | 5 |
| sexagesimal_arithmetic | 5 |
| parallax_refraction_astronomical | 3 |
| acoustics_ratio | 2 |
| burning_mirror_focus | 2 |
| catoptrics_spherical_mirror | 2 |
| mechanical_device | 2 |
| statics_lever_balance | 2 |
| interpolation | 1 |
| kinematics_motion_time | 1 |

## Sources

| source | kind | author / work | chunks | concrete ops | exact-Q TRUE |
|---|---|---|---|---|---|
| manazir | primary | Ibn al-Haytham: Kitab al-Manazir | 64 | 22 | 0 |
| shifa | primary | Ibn Sina: al-Shifa': al-Tabi'iyyat (al-Sama' al-tabi'i) | 14 | 3 | 0 |
| gas4 | secondary_scholarship | Fuat Sezgin (GAS IV): Geschichte des arabischen Schrifttums IV | 6 | 1 | 0 |
| qanun | primary | al-Biruni: al-Qanun al-Mas'udi | 22 | 20 | 2 |
| gas6 | secondary_scholarship | Fuat Sezgin (GAS VI, astronomy): Geschichte des arabischen Schrifttums VI | 14 | 5 | 3 |
| battani | primary | al-Battani: al-Zij al-Sabi' | 10 | 10 | 6 |
| astrolabe | primary | al-Biruni: Isti'ab al-wujuh al-mumkina fi san'at al-asturlab | 6 | 6 | 1 |
| durar | primary | al-Biruni: al-Durar fi sath al-ukar | 3 | 3 | 0 |
| pal-tahrir | primary | Nasir al-Din al-Tusi: Tahrir al-Majisti | 8 | 7 | 1 |
| pal-majisti | primary | Ptolemy (tr. Ishaq/Thabit): al-Majisti | 7 | 5 | 2 |
| pal-khazin | primary | Abu Ja'far al-Khazin: Sharh al-Majisti | 4 | 4 | 1 |
| pal-shukuk | primary | Ibn al-Haytham: Hall shukuk fi Kitab al-Majisti | 8 | 7 | 1 |
| pal-thabit-idah | primary | Thabit ibn Qurra: Fi Idah al-wajh alladhi dhakara Batlamyus | 2 | 2 | 0 |
| pal-tastih | primary | Ptolemy (Arabic tr.): Kitab Tastih basit al-kura | 3 | 3 | 3 |
| pal-iqtisas | primary | Ptolemy (Arabic tr.): Kitab al-Iqtisas | 4 | 2 | 2 |
| pal-tashil | primary | Thabit ibn Qurra: Tashil al-Majisti | 2 | 2 | 2 |
| pal-ikhtilafat | primary | Anonymous: Muqaddima nafi'a fi ma'rifat al-ikhtilafat | 1 | 1 | 0 |
| gas5 | secondary_scholarship | Fuat Sezgin (GAS V, mathematics): Geschichte des arabischen Schrifttums V | 24 | 17 | 2 |
| zilal | primary | al-Biruni: Ifrad al-maqal fi amr al-zilal | 10 | 9 | 0 |
| awtar | primary | al-Biruni: Istikhraj al-awtar fi al-da'ira | 3 | 3 | 1 |
| conics | primary | Apollonius (Arabic, Thabit ibn Qurra): Kitab al-Makhrutat | 2 | 2 | 0 |
| nicomachus | primary | Nicomachus (tr. Thabit ibn Qurra): al-Madkhal ila 'ilm al-'adad | 4 | 4 | 3 |
| mafatih | primary | Abu 'Abdallah al-Khwarizmi al-Katib: Mafatih al-'ulum | 6 | 4 | 3 |
| hind | primary | al-Biruni: Tahqiq ma li-l-Hind | 8 | 7 | 4 |
| ctl-bl-astro-a | catalog_control | British Library QDL astronomy manuscripts catalog (records from start): catalog records (negative control) | 1 | 0 | 0 |
| ctl-bl-astro-b | catalog_control | British Library QDL astronomy manuscripts catalog (records from #55): catalog records (negative control) | 1 | 0 | 0 |
| ctl-pal-facs | catalog_control | Ptolemaeus Arabus manuscript facsimile catalog: catalog records (negative control) | 1 | 0 | 0 |
| ctl-jazari | catalog_control | al-Jazari machines catalog (modern descriptive records): catalog records (negative control) | 1 | 0 | 0 |
| ctl-sufi | catalog_control | al-Sufi constellations catalog (modern descriptive records): catalog records (negative control) | 1 | 0 | 0 |

## Negative controls

| control | has_concrete_math_operator | family |
|---|---|---|
| ctl-bl-astro-a-0000 | False | none |
| ctl-bl-astro-b-0000 | False | none |
| ctl-pal-facs-0000 | False | none |
| ctl-jazari-0000 | False | none |
| ctl-sufi-0000 | False | none |

## Stage 2: exact-Q verified claims (TRUE, concrete operators)

These checks confirm the arithmetic of each claim as the Stage 1 model encoded it, using `fractions.Fraction` (exact) or a rigorous rational interval enclosure (for π, roots and sines). The quote column shows whether the claim quote appears verbatim in the passage. The digits column shows whether numerals greater than 12 appear as Hindu-Arabic digits; abjad numerals cannot be checked this way.

| chunk | family | claim | check | method | quote | digits |
|---|---|---|---|---|---|---|
| qanun-0202 | geodesy_earth_measure | The degree arc length stated by the passage is 56 and two-thirds miles. | `56+2/3 == 170/3` | exact_Q | VERBATIM | NONE |
| qanun-0386 | planetary_parameter | The passage states that summer lasts ninety-two and a half days. | `92+1/2 == 92.5` | exact_Q | VERBATIM | NONE |
| gas6-0013 | geodesy_earth_measure | Circumference = 360 times the stated degree length 111.815 km; the derived value is stated as 402534 km in the | `360*111.815 approx 40253.4` (tol 1/20) | rigorous_Q_interval | VERBATIM | SOME |
| gas6-0018 | planetary_parameter | Al-Battani's tropical year (365 d 5 h 46 min 24 s) is shorter than Ptolemy's (365 d 5 h 55 min 12 s). | `365+5/24+46/1440+24/86400 < 365+5/24+55/1440+12/86400` | exact_Q | VERBATIM | SOME |
| gas6-0097 | geodesy_earth_measure | The Earth's radius is stated as 1050 farsakh, which is half the stated diameter of 2100 farsakh. | `2100/2 == 1050` | exact_Q | VERBATIM | ALL |
| battani-0027 | planetary_parameter | Thirty time-units (al-thilthayn) are the times of two equal hours, i.e. 2 times 15 equals 30. | `2*15 == 30` | exact_Q | VERBATIM | NONE |
| battani-0045 | epicycle_eccentric_model | The deferent radius (the circle equal to the ecliptic) is stated to be 60 parts. | `60 == 60` | exact_Q | VERBATIM | NONE |
| battani-0052 | chord_sine_table | In radius 60, the half-chord of the maximal lunar first anomaly 5;1 degrees is approximately 5;15 (5 1/4). | `60*sin_deg(5+1/60) approx 5;15` (tol 1/120) | rigorous_Q_interval | VERBATIM | NONE |
| battani-0079 | epicycle_eccentric_model | Epicycle radius stated as 5 and one-sixth (5;10 approximately in text: 'خمسة اجزاء وسدسا' = 5 and 1/6), with t | `5+1/6 approx 5;10` (tol 1/(2*60)) | rigorous_Q_interval | VERBATIM | NO_LITERALS |
| battani-0113 | parallax_refraction_astronomical | Multiplying a sixth of an hour by six gives one full hour. | `6*(1/6) == 1` | exact_Q | VERBATIM | NO_LITERALS |
| battani-0133 | planetary_parameter | The astrologers' trepidation rate: one degree every 80 years, over an oscillation range of 8 degrees. | `80*8 == 640` | exact_Q | VERBATIM | NONE |
| astrolabe-0008 | sexagesimal_arithmetic | Fifteen degrees of the diurnal arc make one hour, and each degree makes four minutes, so 15 degrees times 4 mi | `15*4 == 60` | exact_Q | VERBATIM | NONE |
| pal-tahrir-0005 | chord_sine_table | The circle is divided into 360 parts and the diameter into 120 parts. | `360/120 == 3` | exact_Q | VERBATIM | NONE |
| pal-majisti-0012 | chord_sine_table | In a circle of diameter 120 parts, the chord of an arc of 1.5 parts (degrees) is approximately 1;34,15 parts. | `60*crd_deg(1.5) approx 1;34,15` (tol 1/7200) | rigorous_Q_interval | VERBATIM | NONE |
| pal-majisti-0022 | sexagesimal_arithmetic | The time of the first sign (27;50), the second sign (29;54) and the third sign (32;16) sum to 90 time units, t | `27;50+29;54+32;16 == 90` | exact_Q | NOT_FOUND | NONE |
| pal-khazin-0010 | plane_geometry | The surface of the great circle of the sphere is one quarter of the sphere's surface (sphere surface = 4 times | `4*1 == 4` | exact_Q | VERBATIM | NO_LITERALS |
| pal-shukuk-0008 | planetary_parameter | Ptolemy states that the fixed stars move one part (degree) in every hundred years | `1 == 1` | exact_Q | VERBATIM | NO_LITERALS |
| pal-tastih-0004 | chord_sine_table | The chord subtending arc BH of 78 degrees 20 minutes, in a radius-60 circle, is 75 units 47 minutes (rounded t | `60*crd_deg(78;20) approx 75;47` (tol 1/120) | rigorous_Q_interval | VERBATIM | NONE |
| pal-tastih-0006 | sexagesimal_arithmetic | Subtracting 48 parts 52 minutes 42 seconds from 73 parts 39 minutes 7 seconds leaves 24 parts 46 minutes 25 se | `(73*3600+39*60+7-(48*3600+52*60+42))/3600 == 24+46/60+25/3600` | exact_Q | VERBATIM | NONE |
| pal-tastih-0011 | sexagesimal_arithmetic | The combined rising times of Pisces and Aquarius equal 41 times 58 minutes, which is the sum of Aquarius alone | `22;46+19;12 == 41;58` | exact_Q | VERBATIM | NONE |
| pal-iqtisas-0004 | epicycle_eccentric_model | The ratio of the eccentric radius to the epicycle radius equals 60 to 6 and one third. | `60/(6+1/3) == 180/19` | exact_Q | VERBATIM | NONE |
| pal-iqtisas-0008 | planetary_parameter | The ratio of the eccentric radius to the offset between centres is 60 to (2 + 1/2 + 1/4), i.e. 2.75. | `2+1/2+1/4 == 2.75` | exact_Q | VERBATIM | NONE |
| pal-tashil-0000 | planetary_parameter | An equinoctial hour equals 15 degrees of the sphere's rotation. | `15 == 360/24` | exact_Q | VERBATIM | NONE |
| pal-tashil-0002 | planetary_parameter | The passage states that Ptolemy found the total obliquity to be 23 degrees and 51 minutes, i.e. 23;51 in sexag | `23+51/60 == 23;51` | exact_Q | VERBATIM | SOME |
| gas5-0053 | number_ratio_theory | Sezgin reports that the product of 4 and 3 is 12, and 12 multiplied by itself is 144. | `(4*3)^2 == 144` | exact_Q | VERBATIM | ALL |
| gas5-0120 | plane_geometry | The height of the isosceles triangle with legs 10 and base 12 is 8. | `sqrt(10^2-6^2) == 8` | exact_Q | VERBATIM | NO_LITERALS |
| awtar-0040 | planetary_parameter | Adding a full quarter circle (360/4 degrees) to the planet's degree gives its quadrature, which has no latitud | `360/4 == 90` | exact_Q | NOT_FOUND | NONE |
| nicomachus-0004 | acoustics_ratio | The triple ratio is the ratio of the octave together with the fifth: 2 times 3/2 equals 3. | `2*(3/2) == 3` | exact_Q | VERBATIM | NO_LITERALS |
| nicomachus-0017 | number_ratio_theory | Doubling the prime 3 (the sum 1+2) gives the perfect number 6. | `3*2 == 6` | exact_Q | VERBATIM | NO_LITERALS |
| nicomachus-0033 | number_ratio_theory | The double ratio is composed of the sesquialter ratio 3:2 and the sesquitertia ratio 4:3, so their product equ | `(3/2)*(4/3) == 2` | exact_Q | VERBATIM | NO_LITERALS |
| mafatih-0003 | none | A mina weighs 257 and 1/7 dirhams, which equals 180 mithqal when a mithqal is one dirham plus 3/7 dirham. | `180*(1+3/7) == 257+1/7` | exact_Q | VERBATIM | NONE |
| mafatih-0045 | none | A qintar equals 120 ratl, as stated in the passage. | `120 == 120` | exact_Q | NOT_FOUND | NONE |
| mafatih-0061 | mechanical_device | The index-finger fret is fixed at one-ninth of the string length. | `1/9 == 1/9` | exact_Q | VERBATIM | NO_LITERALS |
| hind-0067 | statics_lever_balance | The mithqal contains five and five-sevenths mashas (5 + 5/7 masha). | `5+5/7 == 40/7` | exact_Q | VERBATIM | NONE |
| hind-0175 | sexagesimal_arithmetic | The farsakh is stated as sixteen thousand cubits (ذراع). | `16000 == 16000` | exact_Q | VERBATIM | NONE |
| hind-0177 | geodesy_earth_measure | A cubit (dhira') is stated to be 24 fingers (isba'). | `24 == 24` | exact_Q | VERBATIM | NONE |
| hind-0178 | planetary_parameter | The minute of Saturn's orbit is 262 times the minute of the Moon's orbit. | `262 == 262` | exact_Q | VERBATIM | NONE |

### Claims not verified (FALSE / UNDECIDED / PARSE_ERROR)

| chunk | verdict | check | quote |
|---|---|---|---|
| pal-tahrir-0008 | UNDECIDED | `sqrt(3/4) == sin_deg(60)`  | VERBATIM |

## Stage 2: H4-quarantined interposition (epistemic_rag.sqlite, read-only)

Eligible archive nodes are restricted to `aska-physical` and `Foundation-0/{point-charges, continuum, incentre-lattices, math0, quotient-lp-bounds, bayt-al-hikma}`. Of these, 134 are allowed. A further 13 in-scope nodes mention ML/RL/quantization/LLM/hardware content in their id, title or summary, so they were quarantined locally and never sent. Before submission, every archive-derived string in the Stage 3 payload was checked again against the deny pattern, and the run would have stopped on any match.

| chunk | allowed matches (node: shared terms) | quarantined hits |
|---|---|---|
| nicomachus-0004 | `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: ratios,ratio; `astra:findings_astra_w9x_electrodynamics_waveguide_dispersion_certs_dec11`: octave; `astra:findings_astra_w8w_optics_fresnel_stokes_mueller_certs_dec11`: ratio,composition; `pr:Foundation-0/incentre-lattices#114`: ratio | 1 |
| battani-0079 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: point,centre,degrees,chord; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: point,centre,radius,root; `astra:findings_astra_b47_gdm_torax_continuum_dec12`: point,centre,below; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: point,sqrt,chord,root | 6 |
| gas6-0013 | `astra:findings_astra_b40_krawczyk_optifab_dec12`: length,degree; `astra:findings_astra_b47_gdm_torax_continuum_dec12`: measured,value; `portal:P592`: baseline; `astra:findings_astra_b51_funi_floors_vault_dec12`: measured | 1 |
| gas6-0018 | `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13`: seconds; `astra:findings_astra_w12x_composite_laminate_clt_tsai_wu_certs_dec11`: comparison; `astra:findings_astra_w9d_circuit_kirchhoff_tellegen_certs_dec11`: comparison; `astra:findings_astra_w13s_piezoelectric_resonator_bvd_coupling_certs_dec12`: lengths | 2 |
| pal-iqtisas-0004 | `pr:Foundation-0/incentre-lattices#114`: ratio,radius; `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: ratio,radius; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: ratio,radius; `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: ratio | 1 |
| qanun-0202 | `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11`: circle,defined,full,unit; `astra:findings_astra_b40_krawczyk_optifab_dec12`: length,degree,unit; `astra:findings_astra_b43_cfrp_strengthening_dec12`: length,conditional; `astra:findings_astra_w5u_kinematics_screw_certs_dec11`: length,unit | 1 |
| mafatih-0062 | `pr:aska-physical/optifab#33`: quarter; `astra:findings_astra_w1_continuum_dec11`: division,fraction; `astra:findings_astra_b43_cfrp_strengthening_dec12`: fraction,length; `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: fifth,ninth | 0 |
| battani-0045 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: centre,radius,fixed,units; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: centre,rate,radius,fixed; `pr:Foundation-0/incentre-lattices#114`: circle,centre,radius; `pr:Foundation-0/incentre-lattices#100`: centre,fixed | 2 |
| battani-0113 | `astra:findings_astra_w1_continuum_dec11`: give,separation,compared; `astra:findings_astra_w14l_pressure_vessel_lame_buckling_certs_dec12`: time,correction,give; `pr:Foundation-0/bayt-al-hikma#28`: iterative; `astra:findings_astra_w13y_corrosion_tafel_evans_passivation_certs_dec12`: time,give | 2 |
| gas6-0097 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: radius,units,gives; `pr:Foundation-0/incentre-lattices#114`: radius; `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: half,gives; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: radius | 2 |
| hind-0067 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: unit,weight,units; `pr:Foundation-0/math0#109`: weight; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: unit; `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: unit,weight | 3 |
| hind-0178 | `astra:findings_astra_b43_cfrp_strengthening_dec12`: area,rate,gives; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: orbit,area; `pr:Foundation-0/math0#109`: distance; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: fixed,gives | 2 |
| pal-iqtisas-0008 | `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: parameter,fixed,ratio,radius; `pr:Foundation-0/incentre-lattices#100`: fixed,angle; `pr:Foundation-0/incentre-lattices#114`: ratio,radius; `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: ratio,radius,angle | 1 |
| pal-tashil-0000 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: fixed,degrees; `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13`: increment,turn; `astra:findings_astra_w1_aska_dec11`: hour,fixed,turn; `pr:Foundation-0/incentre-lattices#100`: fixed | 2 |
| pal-tashil-0002 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: degrees,found,total; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: parameter,found; `astra:findings_astra_lz1_math0_general_q_dec13`: parameter,found; `astra:findings_astra_b20_math0_openai_tensor_abc_dec12`: numerical,found | 3 |
| qanun-0386 | `astra:findings_astra_b51_funi_floors_vault_dec12`: measured,exceeds,point; `astra:findings_astra_b40_krawczyk_optifab_dec12`: spring,point; `astra:findings_astra_w13q_photovoltaic_shockley_queisser_pn_certs_dec12`: half,point; `repo:Foundation-0/point-charges`: point | 3 |
| awtar-0040 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: sine,fixed; `astra:findings_astra_w14q_strip_rolling_von_karman_friction_hill_certs_dec12`: sine,cosine,projected,ratio; `astra:findings_astra_w10u_optics_diffraction_fraunhofer_grating_certs_dec11`: sine,cosine,ratio; `pr:Foundation-0/math0#67`: onto | 2 |
| battani-0011 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: point,sign,positive; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: point,sign,positive; `astra:findings_astra_w8e_control_kalman_riccati_certs_dec11`: positive,right; `astra:findings_astra_w14w_wire_drawing_extrusion_die_angle_certs_dec12`: linear,sign | 2 |
| gas5-0033 | `astra:findings_astra_w14w_wire_drawing_extrusion_die_angle_certs_dec12`: find,reduces,angle; `pr:Foundation-0/point-charges#39`: point,points; `pr:Foundation-0/incentre-lattices#100`: angle; `pr:Foundation-0/point-charges#38`: point,points | 1 |
| hind-0100 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: height; `pr:aska-physical/optifab#38`: biruni; `pr:Foundation-0/incentre-lattices#114`: radius; `astra:findings_astra_b1_blueprint_ambiguity_dec12`: visibility | 1 |
| hind-0181 | `pr:Foundation-0/incentre-lattices#65`: motion; `astra:findings_astra_w9u_chemical_stoichiometry_gibbs_certs_dec11`: input,products; `pr:aska-physical/optifab#38`: shadow; `astra:findings_astra_w9x_electrodynamics_waveguide_dispersion_certs_dec11`: products,plus | 1 |
| pal-ikhtilafat-0001 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: sine,comparison,gives; `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: ratio,gives,strict,center; `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: ratio,gives,strict; `astra:findings_astra_w7l_robotics_inverse_kinematics_certs_dec11`: ratio,comparison,strict,show | 3 |
| pal-shukuk-0003 | `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: centre,inside,line; `pr:aska-physical/optifab#35`: rays; `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: toward,line; `pr:Foundation-0/bayt-al-hikma#10`: outside | 2 |
| qanun-0069 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: square,root,quarter; `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: squares,square,sine; `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13`: halving,maximum; `pr:aska-physical/optifab#33`: quarter | 1 |
| qanun-0309 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: radius,fixed,units,squares; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: radius,fixed,components; `repo:aska-physical/funi-frame`: centres; `pr:Foundation-0/incentre-lattices#114`: radius | 2 |
| qanun-0311 | `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: centre,read,line; `pr:Foundation-0/incentre-lattices#100`: centre,angle; `astra:findings_astra_b47_gdm_torax_continuum_dec12`: measured,centre,read; `astra:findings_astra_w14w_wire_drawing_extrusion_die_angle_certs_dec12`: read,angle,line | 3 |
| qanun-0330 | `pr:Foundation-0/incentre-lattices#65`: motion; `astra:findings_astra_w7l_robotics_inverse_kinematics_certs_dec11`: motion,agree; `astra:findings_astra_b11_math0_stepanov_dec12`: intervals,follows; `astra:findings_astra_w13l_welding_rosenthal_heat_affected_zone_certs_dec11`: agree,time | 2 |
| qanun-0590 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: chord,sine,radius,total; `pr:Foundation-0/incentre-lattices#114`: ratio,radius; `repo:aska-physical/fibral-rigidity`: equation,equations; `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: ratio,radius | 2 |
| gas5-0284 | `astra:findings_astra_b40_krawczyk_optifab_dec12`: mirror,find,reflection,point; `astra:findings_astra_b32_tangential_optifab_modulo_ksy_so3_dec12`: mirror,find,quartic; `pr:aska-physical/optifab#35`: mirror; `pr:aska-physical/optifab#34`: mirror | 2 |
| qanun-0397 | `pr:Foundation-0/incentre-lattices#114`: circle,ratio; `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: ratio; `repo:Foundation-0/point-charges`: point,ratio; `track:track-s21h-point-charges-lean-compiler`: point,ratio | 3 |
| qanun-0547 | `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: point,lies,centre,offset; `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: equant,point,centre; `repo:aska-physical/funi-frame`: centre,centres; `pr:aska-physical/optifab#37`: offset | 4 |
| qanun-0598 | `pr:aska-physical/optifab#34`: recover; `astra:findings_astra_w14y_casting_chvorinov_riser_solidification_certs_dec12`: side,sides; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: side,opposite; `astra:findings_astra_b51_funi_floors_vault_dec12`: ratios | 0 |
| qanun-0602 | `pr:Foundation-0/incentre-lattices#100`: angle,centre,fixed; `pr:Foundation-0/incentre-lattices#65`: motion,point,centre; `astra:findings_astra_w1_aska_dec11`: uniform,fixed,returns; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: point,centre,fixed | 4 |
| nicomachus-0033 | `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: ratios,ratio; `astra:findings_astra_w8w_optics_fresnel_stokes_mueller_certs_dec11`: composition,ratio,product; `pr:Foundation-0/incentre-lattices#114`: ratio; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: double,ratio | 1 |
| astrolabe-0008 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: unit,degrees,degree; `astra:findings_astra_w1_aska_dec11`: hour; `astra:findings_astra_b40_krawczyk_optifab_dec12`: unit,degree; `astra:findings_astra_w8h_elastoplastic_yield_vonmises_certs_dec11`: unit,time | 0 |
| battani-0052 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: radius,sine,degrees; `pr:Foundation-0/incentre-lattices#100`: angle; `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: radius,angle; `astra:findings_astra_w14w_wire_drawing_extrusion_die_angle_certs_dec12`: angle | 0 |
| mafatih-0003 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: unit,mina; `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: unit,mina; `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11`: unit,mina; `portal:P593`: unit | 3 |
| nicomachus-0017 | `astra:findings_astra_w9u_chemical_stoichiometry_gibbs_certs_dec11`: powers,power,perfect,gives; `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: summing,gives; `astra:findings_astra_w5u_kinematics_screw_certs_dec11`: powers,power,gives; `astra:findings_astra_b51_funi_floors_vault_dec12`: perfect,gives | 1 |
| pal-majisti-0012 | `pr:Foundation-0/incentre-lattices#123`: square; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: square; `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: smaller; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: chord | 2 |
| pal-tastih-0004 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: chord,degrees,radius,units; `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11`: circle,table,rounded; `pr:Foundation-0/incentre-lattices#114`: circle,radius; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: radius | 4 |
| pal-tastih-0006 | `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13`: halving,seconds; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: within,chord,exact; `astra:findings_astra_w13h_fracture_mechanics_griffith_paris_certs_dec11`: halving; `repo:Foundation-0/continuum`: within | 2 |
| pal-tastih-0011 | `astra:findings_astra_w13b_cnc_machining_chatter_stability_lobe_certs_dec11`: checked,example,times; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: base,alone; `astra:findings_astra_b9_cfrp_multibay_dec12`: example,alone; `astra:findings_astra_w12y_semiconductor_lithography_rayleigh_opc_certs_dec11`: combined,paired,checked,example | 2 |
| pal-majisti-0022 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: degree,units,total,sign; `astra:findings_astra_w14w_wire_drawing_extrusion_die_angle_certs_dec12`: time,sign; `pr:Foundation-0/math0#88`: sign; `astra:findings_astra_b12_funi_floors_dec12`: partition,full | 0 |
| gas5-0120 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: height,base,square; `pr:Foundation-0/incentre-lattices#123`: square; `astra:findings_astra_w14y_casting_chvorinov_riser_solidification_certs_dec12`: base,side,plus; `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: base,plus | 2 |
| pal-khazin-0010 | `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: volume,area,base; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: base,height; `pr:Foundation-0/math0#89`: cone; `pr:Foundation-0/incentre-lattices#114`: sphere,radius,circle | 4 |
| pal-tahrir-0005 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: table,degrees,chord,tables; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: table,subdivisions; `astra:findings_astra_w14y_casting_chvorinov_riser_solidification_certs_dec12`: table,tables; `astra:findings_astra_w13f_battery_electrochemistry_butler_volmer_sei_certs_dec11`: increments | 3 |
| pal-tahrir-0008 | `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: sine,degrees,sixth,radius; `pr:Foundation-0/incentre-lattices#123`: sqrt,square; `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: radius,root; `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: square,root | 4 |
| astrolabe-0031 | `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: base,height,ratio; `pr:aska-physical/optifab#38`: shadow,ratio; `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: base,sine; `pr:Foundation-0/math0#109`: distance | 4 |

## Stage 3: frontier own-terms-first synthesis

### nicomachus-0004: Nicomachus (tr. Thabit ibn Qurra), *al-Madkhal ila 'ilm al-'adad*

- **Fidelity:** faithful. The quoted claim is verbatim: 'wa-amma al-thalatha al-amthal fa-innaha nisbat alladhi bi-l-kull wa-l-khams ma'an'. Thabit's rendering of Nicomachus, Introductio Arithmetica I.3, gives these intervals: the fourth (alladhi bi-arba') as nisbat al-mithl wa-thulth (4:3); the fifth (alladhi bi-khams) as nisbat al-mithl wa-l-nisf (3:2); the octave (alladhi bi-l-kull) as nisbat al-di'f (2:1); the triple (3:1) as octave plus fifth together. The extraction is correct on all four. It omits one sentence: the quadruple ratio (al-arba'a al-amthal) is 'the most perfect consonance', namely di'f alladhi bi-l-kull, the double octave (4 = 2*2). The fifth*fourth = octave identity (3/2 * 4/3 = 2) is implicit but not stated here, so it is used below as a standard companion, not as the passage's claim. Minor OCR damage: 'wa-amsa' should read 'wa-amma'. Abjad and sexagesimal numerals are absent, as is any radius convention; numbers appear only as words. The rest of the passage (quadrivium priority, astronomy by numbers, the Creator's numerical paradigm) is philosophical and contains no operator.
- **Own terms (Stage A):** Every ta'lif (consonance) is a nisba 'adadiyya. Al-ittifaq alladhi bi-arba' has nisbat al-mithl wa-thulth (4:3). Alladhi bi-khams has nisbat al-mithl wa-l-nisf (3:2). Alladhi bi-l-kull has nisbat al-di'f (2:1). The nisba of al-thalatha al-amthal (3:1) is alladhi bi-l-kull together with alladhi bi-khams (al-kull wa-l-khams ma'an). Al-arba'a al-amthal (4:1) is atamm al-ittifaqat, the consonance di'f alladhi bi-l-kull (the double octave). Joining two consonances means compounding (ta'lif) their nisab.
- **Historical context:** Nicomachus of Gerasa (c. 100 CE) argues in Introductio Arithmetica I.3 that arithmetic is prior to geometry, music and sphaerics: musical consonances are named by numbers and are numerical ratios. This is the Pythagorean harmonic canon, as in Philolaus, the Sectio Canonis and Ptolemy's Harmonics. Thabit ibn Qurra's Arabic version (9th c.) transmitted it to al-Kindi, al-Farabi and Ibn Sina, whose musical treatises use the same ratio vocabulary.
- **Modern exact operator (Stage B):** Intervals are elements of the multiplicative group Q_{>0}. Adding (stacking) intervals is multiplying ratios. Octave 2/1, fifth 3/2, fourth 4/3. Octave+fifth: 2 * 3/2 = 3 (the twelfth). Octave+octave: 2*2 = 4 (the double octave). Fifth+fourth: 3/2 * 4/3 = 2. The last is a case of superparticular telescoping, ((n+2)/(n+1)) * ((n+1)/n) = (n+2)/n, here with n = 2. On the log scale (cents) this is additivity. The relevant subgroup is generated by 2 and 3.
- **Novelty:** N0. These are the standard Pythagorean consonance ratios and their multiplicative composition, which are thoroughly documented. The value of this item is a sourced, machine-checked formalization of Thabit's Arabic wording, including the triple and double-octave identities. It is not a new datum.
- **Exact-Q script spec:** from fractions import Fraction as F. Set oct = F(2), fifth = F(3,2), fourth = F(4,3). Build checks = [(oct*fifth, F(3)), (oct*oct, F(4)), (fifth*fourth, oct)]. For each pair (l, r): if l != r, raise ValueError with the values. Finally print 'TRUE' and each pair as strings. Optionally loop n in range(1, 50) checking F(n+2,n+1)*F(n+1,n) == F(n+2,n), raising on failure. No floats.
- **Exact-Q diagnosis:** The local verifier returned TRUE. The quote is verbatim, and NO_LITERALS is expected because the numbers are written as words (thalatha, khams, di'f). There is no discrepancy to diagnose. The only textual defect is the OCR 'wa-amsa' for 'wa-amma', which does not touch the claim.
- Bridge `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: **FALSE_FRIEND**. The only shared words are 'ratio/ratios'. Crank-Nicolson stability certificates have nothing to do with multiplicative composition of consonance ratios.
- Bridge `astra:findings_astra_w9x_electrodynamics_waveguide_dispersion_certs_dec11`: **FALSE_FRIEND**. 'Octave' there is a frequency-band term in waveguide dispersion; no 2:1 interval-composition statement transfers.
- Bridge `astra:findings_astra_w8w_optics_fresnel_stokes_mueller_certs_dec11`: **FALSE_FRIEND**. 'Composition' there means Mueller matrix products and 'ratio' means Fresnel coefficients. This is a different operator from scalar ratio compounding of musical intervals.
- Bridge `pr:Foundation-0/incentre-lattices#114`: **FALSE_FRIEND**. The radius-ratio rows of the Nine Chapters incircle rule are geometric. They do not concern harmonic ratios or their products.
- Bridge `astra:findings_astra_w8e_control_kalman_riccati_certs_dec11`: **FALSE_FRIEND**. The shared words are generic ('ratio', 'together'); Riccati recursion is unrelated.
- Bridge `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: **FALSE_FRIEND**. Gear-train ratios also compose multiplicatively, but the certified objects are involute geometry and contact stresses. No consonance statement could be transported verbatim.
- Lean blueprint `BaytAlHikma.Nicomachus.consonance_compounds` → `Foundation-0/bayt-al-hikma`. Local check: **NO_MAIN_THEOREM**. With nisab encoded as numerator/denominator pairs, compounding multiplies numerators and denominators, and equality is cross-multiplication. Under that encoding: octave+fifth equals the triple (3:1), octave+octave equals the quadruple (4:1, di'f alladhi bi-l-kull), and fifth+fourth equals the octave.

```lean
namespace BaytAlHikma.Nicomachus

structure Nisba where
  num : Nat
  den : Nat

def Nisba.mul (a b : Nisba) : Nisba := ⟨a.num * b.num, a.den * b.den⟩

def Nisba.equiv (a b : Nisba) : Prop := a.num * b.den = b.num * a.den

def octave : Nisba := ⟨2, 1⟩
def fifth : Nisba := ⟨3, 2⟩
def fourth : Nisba := ⟨4, 3⟩
def triple : Nisba := ⟨3, 1⟩
def quadruple : Nisba := ⟨4, 1⟩

theorem consonance_compounds :
    Nisba.equiv (Nisba.mul octave fifth) triple ∧
    Nisba.equiv (Nisba.mul octave octave) quadruple ∧
    Nisba.equiv (Nisba.mul fifth fourth) octave :=
  ⟨rfl, rfl, rfl⟩

end BaytAlHikma.Nicomachus
```
  Strategy: Each conjunct unfolds by delta and projection reduction to a closed Nat equation (6*1 = 3*2, 4*1 = 4*1, 12*1 = 2*6). These are closed by Eq.refl through kernel evaluation of Nat literals, so no axioms are used.
- Lean blueprint `BaytAlHikma.Nicomachus.superparticular_telescope` → `Foundation-0/bayt-al-hikma`. Local check: **NO_MAIN_THEOREM**. For every n, the superparticular ratios (n+2):(n+1) and (n+1):n compound to (n+2):n. The case n = 2 is the mithl-wa-thulth (4:3) joined with the mithl-wa-nisf (3:2) giving the di'f (2:1 = 4:2).

```lean
namespace BaytAlHikma.Nicomachus

structure Nisba where
  num : Nat
  den : Nat

def Nisba.mul (a b : Nisba) : Nisba := ⟨a.num * b.num, a.den * b.den⟩

def Nisba.equiv (a b : Nisba) : Prop := a.num * b.den = b.num * a.den

theorem telescope_general (n : Nat) :
    Nisba.equiv (Nisba.mul ⟨n + 2, n + 1⟩ ⟨n + 1, n⟩) ⟨n + 2, n⟩ := by
  show (n + 2) * (n + 1) * n = (n + 2) * ((n + 1) * n)
  exact Nat.mul_assoc (n + 2) (n + 1) n

theorem superparticular_telescope :
    (∀ n : Nat, Nisba.equiv (Nisba.mul ⟨n + 2, n + 1⟩ ⟨n + 1, n⟩) ⟨n + 2, n⟩) ∧
    Nisba.equiv (Nisba.mul ⟨4, 3⟩ ⟨3, 2⟩) ⟨2, 1⟩ :=
  ⟨telescope_general, rfl⟩

end BaytAlHikma.Nicomachus
```
  Strategy: The general case reduces definitionally (via show) to Nat associativity, closed by core Nat.mul_assoc, which is proved by structural induction without axioms. The historical instance 12*1 = 2*6 closes by rfl.

### battani-0079: al-Battani, *al-Zij al-Sabi'*

- **Fidelity:** partially_faithful. The first pass captures the procedure but gets the numbers wrong. (1) Epicycle radius: the text says 'al-khamsa ajza' wa-l-rub'' = 5;15, not 5;30. The multiplier written 'ه به' is OCR damage, most plausibly for 'ه يه' = 5;15. (2) 'Khamsa ajza' wa-suds' = 5;10 is not the ratio of epicycle to eccentric radius. It is the same epicycle radius rescaled to a scale where Earth radius = 1 and the Moon's distance from the Earth's surface at eccentric apogee is 59 (abjad 'نط'): 5;15 x 59/60 = 5;9,45, which rounds to 5;10 ('bi-l-taqrib'). Likewise the diameter 10;30 x 59/60 = 10;19,30, which rounds to 10;20 = 10 1/3. (3) The stage-1 check '5+1/6 vs 5;10' is a tautology (5;10 = 31/6 exactly), so the local TRUE verdict certifies nothing. The real numerical content is the rescaling and the four limits (al-hudud al-arba'a), read as abjad: 64;10 (سد ي), 53;50 (نج ن), 43;53 (مج نج), 33;33 (لج لج). It also includes eccentric perigee 39;22 (لط كب) rescaled to 38;43 (لح مج), i.e. 39;22 x 59/60 = 38;42,38. (4) 'ش' (300) in 'fa-nqushā min ش' is OCR damage for 'شس' (360); 'قف' = 180. (5) 'Watar' as used in the rule, multiplied by r and divided by the radius 60, must function as a sine (half-chord); a literal chord would give a wrong distance. (6) The first pass omits the solar datum: Ptolemy's ratio of 1 to 1210 for the Sun's distance, with solar parallax 'ghayr mahsus'. (7) The quoted claim 'wa-khudh jidhr ma ijtama'a min dhalika' is verbatim but contains no numerals; it is the square-root step of the distance rule.
- **Own terms (Stage A):** Al-Battani (after Ptolemy) works on the scale where the apogee of al-falak al-kharij al-markaz lies 60 ajza' from markaz al-ard. Taking nisf qutr al-ard as one juz', the Moon at that apogee is 59 ajza' from the surface of the Earth (zahr al-ard). On this scale nisf qutr falak al-tadwir, 5;15, becomes about 5;10, and the whole diameter becomes about 10;20.

The four hudud are:
- First hadd: epicycle centre at eccentric apogee (mean conjunctions and oppositions), Moon at the top of the epicycle: 64;10.
- Second hadd: same position, Moon at the bottom of the epicycle: 53;50.
- Third hadd: epicycle centre at eccentric perigee, 39;22 from the centre, i.e. 38;43 on the new scale (the two quadratures flanking full moon), Moon at the top of the epicycle: 43;53.
- Fourth hadd: same position, Moon at the nearest point of the epicycle: 33;33.

The rule (qanun) for mean syzygies:
1. Take the equated anomaly (hassa mu'addala) a; if a > 180, use 360 - a.
2. If a < 90, take the watar of a and of its tamam to 90. Multiply each by 5;15 and divide by nisf al-qutr 60.
3. Add the complement term to 60, square it, add the square of the other term, and take the jidhr.
4. If a > 90, subtract 90 from a. The term from the watar of the remainder is subtracted from 60, and the term from the watar of the complement is the one squared alone.
5. The jidhr is the Moon's distance from the centre of the Earth. Subtract one daqiqa per daraja to obtain the distance in Earth radii.

The Sun's parallax is insensible: per Ptolemy, its distance is 1210 Earth radii.
- **Historical context:** This is the parallax and lunar-distance chapter of al-Battani's Sabian Zij (Raqqa, c. 900). It reproduces Ptolemy's Almagest V.13 lunar distances (64;10 and 33;33 Earth radii as extreme limits; eccentric perigee 39;22) and the solar distance of 1210 Earth radii. Ptolemy's procedure is recast as an arithmetic qanun using sine-like 'watar' tables, a root extraction, and a 59/60 rescaling, so that a zij user can compute the distance (and hence the parallax) for any anomaly.
- **Modern exact operator (Stage B):** Epicycle centre at distance R = 60 from the observer, Moon on an epicycle of radius r = 5;15, epicyclic anomaly a measured from the epicycle apogee. By the law of cosines (Pythagoras on the components):

D(a) = sqrt((R + r cos a)^2 + (r sin a)^2) = sqrt(R^2 + 2Rr cos a + r^2).

For a > 90 the text's rule uses sin(a - 90) = -cos a, which gives the subtraction from 60. The reduction a -> 360 - a reflects the evenness of cos.

Conversion to Earth radii multiplies by 59/60, i.e. D' = D - D/60 ('one minute per degree'). This is the homothety mapping eccentric apogee 60 to 59 Earth radii from the surface. The four limits are (R +/- r)(59/60) for R = 60 and R = 39;22:
- 64;9,45, rounded to 64;10
- 53;50,15, rounded to 53;50
- 43;53, obtained as 38;43 + 5;10
- 33;33, obtained as 38;43 - 5;10

The rescaled values are rounded to sixtieths.
- **Novelty:** N0. The distance formula is the standard law of cosines for an epicycle. The limit values 64;10, 53;50, 43;53, 33;33 and the solar distance of 1210 are Ptolemy's (Almagest V.13) and well documented. Al-Battani's arithmetic packaging (complement-chord rule, 'one minute per degree' rescaling) is a faithful, sourced object worth machine-checking, but it is not a new result.
- **Exact-Q script spec:** Use Fraction and int only; set S = 60.
1. Check 5;15 = Fraction(21,4), 5;10 = Fraction(31,6), and |21/4 * 59/60 - 31/6| = 1/240 <= 1/120.
2. Check the diameter: |21/2 * 59/60 - 31/3| = 1/120 <= 1/120. This is exactly the half-unit boundary; record it as such.
3. Check the eccentric perigee: |(39 + 22/60) * 59/60 - (38 + 43/60)| = 22/3600 <= 1/120.
4. Check the limits exactly in sixtieths:
   - 59 + 31/6 = 64 + 10/60
   - 59 - 31/6 = 53 + 50/60
   - (38 + 43/60) + 31/6 = 43 + 53/60
   - (38 + 43/60) - 31/6 = 33 + 33/60
5. Cross-check via the rule: |(60 + 21/4) * 59/60 - (64 + 1/6)| <= 1/120 and |(60 - 21/4) * 59/60 - (53 + 5/6)| <= 1/120.
6. Root step at a = 90: in sixtieths, with N = 3600^2 + 315^2 = 13059225, verify 3613^2 <= N < 3614^2.

Report each result as a boolean in a dict; raise ValueError on failure (no bare asserts).
- **Exact-Q diagnosis:** The local TRUE is vacuous: the extractor compared 5+1/6 with its own sexagesimal transcription 5;10 of the same number. The quoted claim is verbatim but numeral-free (NO_LITERALS), so the verification is not grounded in the quote. The extractor also misread the epicycle radius as 5;30 (the text says 5;15, 'khamsa wa-rub''; 'ه به' is OCR damage) and misidentified 5;10 as a ratio rather than a 59/60 rescaling. The numerical claims actually present are the abjad values نط, سد ي, نج ن, لط كب, لح مج, مج نج, لج لج, plus 1210. All are consistent with the rescaling to within half a sixtieth.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **FALSE_FRIEND**. This is methodologically adjacent: zij-table certification in the same repository family. But the title indicates table-auditing and copy-error detection, not the epicycle law-of-cosines distance operator or the 59/60 homothety. No statement transfers verbatim.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13 (Four positive charges, eleven equilibria)`: **FALSE_FRIEND**. The overlap is only the words point, centre, radius and root. Electrostatic equilibrium counting is unrelated to lunar distance.
- Bridge `astra:findings_astra_b47_gdm_torax_continuum_dec12 (Exact transport boxes)`: **FALSE_FRIEND**. The shared generic words carry no common operator.
- Bridge `astra:findings_astra_b38_tangential_fibral_rigidity_dec12 (Double-bridge CFRP, Bloch stability)`: **FALSE_FRIEND**. Here 'chord' means a structural member and 'sqrt/root' come from a stability analysis. Neither is the planetary chord/sine or the epicycle distance.
- Bridge `pr:Foundation-0/incentre-lattices#114 (Nine Chapters incircle rule)`: **FALSE_FRIEND**. The incircle radius-ratio is a different operator from the epicycle-distance law of cosines. The shared words are just centre and radius.
- Bridge `pr:Foundation-0/math0#109 (qLDPC distance)`: **FALSE_FRIEND**. 'Distance' here is code (Hamming) distance, not geometric distance.
- Lean blueprint `battani_lunar_limits` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Works in sixtieths. (a) The 59/60 rescalings round correctly to within half a sixtieth: 5;15 -> 5;10, 10;30 -> 10;20, 39;22 -> 38;43, 65;15 -> 64;10, 54;45 -> 53;50. (b) The four hudud are 59 +/- 5;10 = 64;10, 53;50 and 38;43 +/- 5;10 = 43;53, 33;33.

```lean
def scaleOK (a b : Nat) : Bool :=
  Nat.ble (a * 59) (b * 60 + 30) && Nat.ble (b * 60) (a * 59 + 30)

theorem battani_lunar_limits :
    scaleOK 315 310 = true ∧ scaleOK 630 620 = true ∧ scaleOK 2362 2323 = true ∧
    scaleOK 3915 3850 = true ∧ scaleOK 3285 3230 = true ∧
    3540 + 310 = 3850 ∧ 3540 - 310 = 3230 ∧
    2323 + 310 = 2633 ∧ 2323 - 310 = 2013 := by
  decide
```
  Strategy: All values are Nat literals in units of 1/60. scaleOK a b encodes |a*59/60 - b| <= 1/2 sixtieth by cross-multiplication; decide closes the closed boolean and arithmetic goals by kernel evaluation.
- Lean blueprint `battani_minute_per_degree` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. The rule 'subtract one minute from every degree' is exactly the homothety D' = (59/60)·D, for every distance D measured in sixtieths: D*59 + D = D*60. It is instantiated at 65;15 (= 3915 sixtieths).

```lean
theorem battani_minute_per_degree :
    (∀ D : Nat, D * 59 + D = D * 60) ∧ 3915 * 59 + 3915 = 3915 * 60 := by
  constructor
  · intro D
    omega
  · decide
```
  Strategy: omega handles linear arithmetic with literal coefficients for the universally quantified part; decide handles the instance.
- Lean blueprint `battani_root_quadrature` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. The jidhr step of the rule at anomaly 90 (cosine term 0, sine term 5;15). The sum (60;0)^2 + (5;15)^2, in sixtieths 3600^2 + 315^2, has integer root bracket [3613, 3614). So D lies in [60;13, 60;14).

```lean
theorem battani_root_quadrature :
    3613 * 3613 ≤ 3600 * 3600 + 315 * 315 ∧
    3600 * 3600 + 315 * 315 < 3614 * 3614 := by
  decide
```
  Strategy: These are closed Nat inequalities on literals: 13053769 <= 13059225 < 13060996. decide evaluates them via kernel Nat arithmetic.

### gas6-0013: Fuat Sezgin (GAS VI, astronomy), *Geschichte des arabischen Schrifttums VI*

- **Fidelity:** faithful. The extraction is faithful. The passage (Sezgin, GAS VI, Arabic ed. p.21) states that the measurement 'between Tadmur and al-Raqqa' gave '٥٦ ميلاً عربياً وثلثين (١١١,٨١٥ كم) لكل درجة', so the circumference is '٤۰۲۵۳٤كم', against '٤٠٠۷۰ كم' today. In '١١١,٨١٥' the comma is a decimal separator, so the value is 111.815 km. The OCR has dropped the same separator from the circumference: 402534 should read 40253.4 km. The extraction diagnosed this correctly.

Three minor points:
(1) 'qiyas al-ard' is not literal. The passage says 'قياس العرب' (Nallino quote) and 'محيط الأرض'.
(2) The km conversion is Nallino's modern one, using an Arabic mile of about 1973.2 m. The passage does not state the mile length.
(3) The second method, measuring nisf qutr al-ard by inhitat al-ufuq from a mountain over the sea, is only mentioned (cross-reference to p.138). It carries no numbers here and must not be imported into this claim.

This is Sezgin reporting a result. It is not a primary text.
- **Own terms (Stage A):** By order of al-Ma'mun, the astronomers measured the length of one daraja of a qaws min aqwas wasat al-sama' (qaws nisf al-nahar, the meridian arc). They planted rods (qudban) along the meridian line on a plain, after fixing carefully the geographic positions of the two end points of the masafa. Between Tadmur and al-Raqqa the result was 56 2/3 Arabic miles (mil) per daraja. Hence muhit al-ard = 360 x (56 2/3) = 20400 mil. With Nallino's conversion (111.815 km per daraja), this is 360 x 111.815 = 40253.4 km, against 40070 km quoted as the modern value.
- **Historical context:** The Ma'munid geodetic survey (c. 827-833 CE) sought a 'certain starting point' for astronomical and surveying computation by re-measuring the degree. Predecessors were Eratosthenes (252,000 stades) and Ptolemy (500 stades per degree). The survey gave the canonical Arabic value of 56 2/3 miles per degree, later used by al-Farghani and others. Sezgin follows Nallino (1892), who judged it 'the first real measurement carried out entirely directly'. Sezgin adds that the horizon-dip (inhitat al-ufuq) method for the Earth's radius was already requested under al-Ma'mun, before al-Biruni.
- **Modern exact operator (Stage B):** Arc-length proportionality on a sphere: arc = R*theta. For a meridian baseline s spanning a latitude difference of delta degrees, one degree is D = s/delta and the circumference is C = 360*D, which follows from C = 2*pi*R = (360/delta)*s. pi never enters.

Instance in Arabic miles: D = 170/3 mi, so C = 360*170/3 = 20400 mi exactly.

Instance in modern units: with Nallino's D = 111815/1000 km, C = 360*111815/1000 = 201267/5 = 40253.4 km. This exceeds 40070 by a ratio of 402534/400700, which is about 1.0046 and below 201/200.

Consistency of the conversion: (170/3)*1973.2 m = 111814.67 m, which rounds to the stated 111.815 km (error 1/3 m < 1/2 m).
- **Novelty:** N0. Circumference = 360 x degree length is elementary and fully documented. The Ma'munid 56 2/3 miles/degree is a well-known datum, extensively studied by Nallino, Honigmann, King and Rius. The value here is a sourced, machine-checked record of the datum and of the OCR decimal correction. No new result.
- **Exact-Q script spec:** from fractions import Fraction as F.
- D_mi = F(170,3); C_mi = 360*D_mi; check C_mi == 20400.
- D_km = F(111815,1000); C_km = 360*D_km; check C_km == F(201267,5) (= 40253.4).
- OCR = 402534; check F(OCR,10) == C_km (decimal-loss hypothesis) and OCR != C_km.
- mile = F(19732,10000) km (Nallino, external); deg = D_mi*mile; check abs(deg - D_km) < F(1,2000) (rounding to metres).
- modern = 40070; r = C_km/modern; check 1 < r < F(201,200).
- Report each check via if/else printing PASS/FAIL, collecting failures and exiting nonzero. No bare asserts, no floats.
- **Exact-Q diagnosis:** The local verdict TRUE is correct, but it checks 360*111.815 against the corrected value 40253.4. The literal OCR number 402534 is wrong by a factor of 10: the decimal separator was lost, just as it survives as a comma in '١١١,٨١٥'.

Digit grounding is SOME because '40253' never occurs as a standalone token. Only '٤۰۲۵۳٤' does.

The km figures are Nallino's modern conversion. The historically primary datum is 56 2/3 miles/degree, which gives 20400 miles exactly.

The modern '40070' is Sezgin's figure. The standard equatorial value is about 40075 km and the meridional about 40008 km. This is no scribal error, just a choice of reference.
- Bridge `astra:findings_astra_b40_krawczyk_optifab_dec12 (Exact mirror assemblies and two-reflection paths)`: **FALSE_FRIEND**. The overlap is only the words 'length' and 'degree'. That item is about reflection-path geometry; this one is arc-length scaling on a sphere. There is no shared operator.
- Bridge `astra:findings_astra_b47_gdm_torax_continuum_dec12 (Exact transport boxes)`: **FALSE_FRIEND**. The overlap is only 'measured' and 'value'. Transport interval enclosures are unrelated to the 360 x degree circumference relation.
- Bridge `portal:P592 (math0 active peer WIP)`: **FALSE_FRIEND**. 'baseline' here is a software/branch status term, not a surveyed geodetic baseline. Nothing about an operator is indicated.
- Bridge `astra:findings_astra_b51_funi_floors_vault_dec12 (Exact vault envelope)`: **FALSE_FRIEND**. The overlap is only 'measured'. Structural vault envelopes share no operator with meridian-degree geodesy.
- Bridge `pr:Foundation-0/incentre-lattices#64`: **FALSE_FRIEND**. This is a README/status maintenance PR, and the overlap is only the word 'text'.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13 (Four positive charges, eleven equilibria)`: **FALSE_FRIEND**. The overlap is only 'lost'. Electrostatic equilibrium counting is unrelated.
- Lean blueprint `mamun_degree_circumference` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Ma'munid geodesy: 360 x (56 2/3 miles) = 20400 miles, encoded as 360*170 = 3*20400. 360 x 111.815 km = 40253.4 km, encoded in metres as 360*111815 = 40253400. The OCR literal 402534 is exactly 100 m-units off, i.e. a lost decimal. Nallino's mile of 1973.2 m gives (170/3)*19732 dm = 3354440/3 dm, which differs from 1118150 dm by 10/3 dm < 5 dm. A parameterized scaling lemma is included.

```lean
def circumference (deg : Nat) : Nat := 360 * deg

theorem circumference_scale (k d : Nat) : circumference (k * d) = k * circumference d := by
  unfold circumference
  exact Nat.mul_left_comm 360 k d

theorem mamun_degree_circumference :
    360 * 170 = 3 * 20400 ∧
    circumference 111815 = 40253400 ∧
    40253400 = 100 * 402534 ∧
    170 * 19732 < 3 * 1118150 ∧
    3 * 1118150 - 170 * 19732 = 10 ∧
    10 < 3 * 5 := by
  decide
```
  Strategy: circumference_scale: unfold the definition and apply core Nat.mul_left_comm (a*(b*c) = b*(a*c)). Main theorem: a conjunction of closed small Nat arithmetic facts, discharged by decide, which uses kernel-evaluated Nat.decEq and Nat.decLt. No axioms.
- Lean blueprint `mamun_vs_modern_error` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. In tenths of a km, the Ma'munid circumference 402534 exceeds Sezgin's modern 400700. The ratio is below 201/200, so the relative error is < 0.5%. Cross-multiplied: 402534*200 < 400700*201.

```lean
def mamunTenthsKm : Nat := 360 * 111815 / 100

theorem mamunTenthsKm_eq : mamunTenthsKm = 402534 := by decide

theorem mamun_vs_modern_error :
    mamunTenthsKm = 402534 ∧ 400700 < mamunTenthsKm ∧ mamunTenthsKm * 200 < 400700 * 201 := by
  decide
```
  Strategy: All quantities are closed Nat expressions. 360*111815 = 40253400 is exactly divisible by 100, so Nat division introduces no rounding. decide evaluates the equalities and strict inequalities through kernel Nat arithmetic. No axioms.

### gas6-0018: Fuat Sezgin (GAS VI, astronomy), *Geschichte des arabischen Schrifttums VI*

- **Fidelity:** partially_faithful. The quoted claim is verbatim, but OCR has moved '٣٦٥' out of place ('عنده ٣٦٥' at the line start). The sentence reads: al-Battani's year is 365 days 5 h 46 min 24 s, against Ptolemy's (Almagest) 365 days 5 h 55 min 12 s; Sezgin's modern value is 365 d 5 h 48 min 46 s. Sezgin cites Battani's Zij p. 64 and Nallino I, 42. The Arabic says 'السنة الكبيسة' (literally the intercalary year). The parameter is in fact the solar or tropical year (al-sana al-shamsiyya), so the extraction's gloss 'tropical' is correct in substance but should be flagged as an interpretation. ERROR in the extraction's bare operator: the difference is 55m12s - 46m24s = 8 min 48 s (= 0;0,22 days = 528 s), not 9 min 12 s. The exact check itself (lhs < rhs) is correctly encoded and TRUE. Digit grounding is 'SOME' because 24, 1440 and 86400 are unit-conversion constants, not passage numerals. Other numerals on the page are not part of this claim and carry OCR damage: Zarqali's 1° per 279 years gives 3600/279 ≈ 12.9 s/yr, so the printed '١٢,٠٩' is a likely misprint or OCR error. The sun-diameter limits '۳۱۲۰'/'٣٣٤٠' are 31;20 and 33;40 minutes of arc.
- **Own terms (Stage A):** According to al-Battani (al-Zij al-Sabi'), the length of the year (tul al-sana) is 365 ayyam, 5 sa'at, 46 daqa'iq, 24 thawani. In sexagesimal days this is 365;14,26. It is a tashih jawhari of Ptolemy's value in al-Majisti, 365 ayyam, 5 sa'at, 55 daqa'iq, 12 thawani = 365;14,48 days = 365 + 1/4 - 1/300. The Battani year is shorter by 0;0,22 of a day (8 daqa'iq 48 thawani). Sezgin notes that it lies nearer to the modern value, 365 d 5 h 48 m 46 s.
- **Historical context:** Ptolemy took over Hipparchus' tropical year 365 1/4 - 1/300 days, derived from equinox and solstice timings. Al-Battani (Raqqa, c. 880-900) compared his own equinox observations with Ptolemy's over roughly 743 years and obtained 365;14,26 days. Sezgin cites this among early Abbasid corrections of Ptolemaic parameters: precession, moving solar apogee, obliquity, and the variation of the solar diameter.
- **Modern exact operator (Stage B):** Year length L = (t2 - t1)/N for N years elapsed between two equinox epochs. The sexagesimal or hms datum is converted by the Z-linear map (d,h,m,s) -> 86400d + 3600h + 60m + s seconds, equivalently a;b,c days = a + b/60 + c/3600, with 1 unit of 60^-2 day = 24 s. Results: L_Battani = 657433/1800 d = 31556784 s and L_Ptolemy = 54787/150 d = 109574/300 d = 31557312 s. The difference is 528 s = 22/3600 d. With Sezgin's modern 31556926 s, L_B < L_mod < L_P, with errors -142 s and +386 s.
- **Novelty:** N0. Both year lengths (Ptolemy 365;14,48 and al-Battani 365;14,26) are standard, well-documented parameters. The value of this item is a sourced, machine-checked formalization of the comparison and its sexagesimal encoding, not a new result.
- **Exact-Q script spec:** from fractions import Fraction as F. Define hms(d,h,m,s) = F(d) + F(h,24) + F(m,1440) + F(s,86400) and sexa(a,b,c) = F(a) + F(b,60) + F(c,3600). Compute B = hms(365,5,46,24), P = hms(365,5,55,12), M = hms(365,5,48,46). Record each check as a boolean and print it (no bare asserts): B == F(657433,1800); P == F(54787,150); B == sexa(365,14,26); P == sexa(365,14,48); P == 365 + F(1,4) - F(1,300); P - B == F(22,3600) (equivalently (P-B)*86400 == 528); B < M < P; M - B == F(142,86400); P - M == F(386,86400); abs(M-B) < abs(P-M). Exit nonzero if any check is False.
- **Exact-Q diagnosis:** The local verdict TRUE is correct and the enclosures are exact: 657433/1800 < 54787/150. The quote is verbatim except that the displaced '365' must be restored from the preceding OCR line. The only defect is the extraction's stated difference of '9 minutes 12 seconds', an arithmetic error in the first pass. The correct gap is 8 min 48 s = 0;0,22 days.
- Bridge `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13 (Effective abc multipliers and cubic thresholds)`: **FALSE_FRIEND**. Shared word 'seconds' only. abc-conjecture multipliers have no relation to year-length arithmetic.
- Bridge `astra:findings_astra_w12x_composite_laminate_clt_tsai_wu_certs_dec11 (Composite laminate verification receipt)`: **FALSE_FRIEND**. Shared word 'comparison' only. Laminate failure criteria are a different operator.
- Bridge `astra:findings_astra_w9d_circuit_kirchhoff_tellegen_certs_dec11 (Circuit certificates)`: **FALSE_FRIEND**. Shared word 'comparison' only. Kirchhoff/Tellegen network identities are unrelated.
- Bridge `astra:findings_astra_w13s_piezoelectric_resonator_bvd_coupling_certs_dec12 (Piezoelectric resonator certificates)`: **FALSE_FRIEND**. Shared word 'lengths' only. Resonator circuit models are unrelated to calendar or year lengths.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **UNDETERMINED**. Same heritage domain: zij tables may encode mean motions derived from year length, and sexagesimal encoding is shared. However, the title does not show that the year-length comparison or the hms/sexagesimal map is the operator certified there, so verbatim transport cannot be confirmed.
- Bridge `astra:findings_astra_w14n_lpbf_laser_melt_pool_keyhole_certs_dec12 (LPBF melt-pool and keyhole certificates)`: **FALSE_FRIEND**. Shared word 'lengths' only. Additive-manufacturing melt-pool physics is unrelated.
- Lean blueprint `battani_year_lt_ptolemy_year` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. General lemma: with the same days and hours, a smaller minute count (and seconds below 60) gives a shorter duration. Historical instance: al-Battani's 365d5h46m24s is shorter than Ptolemy's 365d5h55m12s, by exactly 528 s (8 min 48 s).

```lean
def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

theorem toSec_lt_of_min_lt (d h m₁ s₁ m₂ s₂ : Nat) (hs : s₁ < 60) (hm : m₁ < m₂) :
    toSec d h m₁ s₁ < toSec d h m₂ s₂ := by
  unfold toSec
  omega

theorem battani_year_lt_ptolemy_year :
    toSec 365 5 46 24 < toSec 365 5 55 12 ∧
    toSec 365 5 55 12 - toSec 365 5 46 24 = 528 :=
  ⟨toSec_lt_of_min_lt 365 5 46 24 55 12 (by decide) (by decide), by decide⟩
```
  Strategy: Prove the parameterized lemma with omega after unfolding; it is linear with literal coefficients. The instance's strictness follows from the lemma. The 528 s gap is a closed Nat computation by decide, using kernel-accelerated Nat arithmetic.
- Lean blueprint `year_lengths_sexagesimal` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. The two hms data equal the sexagesimal day values 365;14,26 (Battani) and 365;14,48 (Ptolemy), with 1 unit of 60^-2 day = 24 s. Ptolemy's value equals 365 + 1/4 - 1/300 = 109574/300 days, checked by cross-multiplication. The gap is 0;0,22 days.

```lean
def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

def sexa2 (a b c : Nat) : Nat := a * 3600 + b * 60 + c

theorem year_lengths_sexagesimal :
    sexa2 365 14 26 * 24 = toSec 365 5 46 24 ∧
    sexa2 365 14 48 * 24 = toSec 365 5 55 12 ∧
    sexa2 365 14 48 * 300 = (365 * 300 + 75 - 1) * 3600 ∧
    sexa2 365 14 48 - sexa2 365 14 26 = 22 := by
  decide
```
  Strategy: All four conjuncts are closed Nat equalities, decided by decide (Nat.decEq on accelerated literals). The third conjunct encodes 1314888/3600 = 109574/300 by integer cross-multiplication.
- Lean blueprint `battani_closer_to_modern` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. With Sezgin's modern value 365d5h48m46s, al-Battani's year lies below it and Ptolemy's above it. Battani's error (142 s) is smaller than Ptolemy's (386 s).

```lean
def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

theorem battani_closer_to_modern :
    toSec 365 5 46 24 < toSec 365 5 48 46 ∧
    toSec 365 5 48 46 < toSec 365 5 55 12 ∧
    toSec 365 5 48 46 - toSec 365 5 46 24 = 142 ∧
    toSec 365 5 55 12 - toSec 365 5 48 46 = 386 ∧
    toSec 365 5 48 46 - toSec 365 5 46 24 < toSec 365 5 55 12 - toSec 365 5 48 46 := by
  decide
```
  Strategy: Closed decidable conjunction of Nat order and equality facts on concrete literals, proved by decide. No axioms are used.

### pal-iqtisas-0004: Ptolemy (Arabic tr.), *Kitab al-Iqtisas*

- **Fidelity:** faithful. The claim is quoted verbatim: 'وتكون نسبة نصف قطر الفلك الخارج المركز إلى نصف قطر فلك التدوير كنسبة الستّين إلى الستّة والثُلث'. The ratio is eccentric radius : epicycle radius = 60 : 6 1/3, i.e. sexagesimal 6;20 in a radius-60 convention. The eccentric radius, not the Earth-to-apogee distance, is set to 60. The numerals are written in words, which is why digit grounding is NONE; 180/19 is a derived reduction and is not in the text. The extraction is correct but omits the passage's other exact data. (1) The epicycle centre advances at twice the mean elongation; it makes 490 returns in 19 Egyptian years 300 days, about 4 minutes in excess. (2) Lunar anomaly: 348 returns in 26 Egyptian years 99 days, about 1 minute short. (3) Epoch at Thoth 1, noon at Alexandria, Year 1 after Alexander's death: northern limit 230;19,13 deg; eccentric apogee 82;40 deg; epicycle centre 260;40 deg; Moon on epicycle 85;17 deg. (4) Mercury: inclination 1/6 deg; the eccentric centre makes 144 returns in 144 Egyptian years 37 days, 2 minutes in excess. OCR and scribal notes: 'لأتّه' is a typo for 'لأنّه'. In 'وتسع عشر دقيقة وثلاث عشرة' the word for seconds (ثوان) is missing. Author and work come from the metadata: this is the Arabic Planetary Hypotheses (Kitab al-Iqtisas), book I, lunar section followed by the start of I.10 on Mercury.
- **Own terms (Stage A):** For the Moon, markaz falak al-tadwir (the epicycle centre) always lies on al-falak al-kharij al-markaz (the eccentric), within the plane of al-falak al-mai'l (the inclined circle). The nisba of nisf qutr al-falak al-kharij al-markaz (eccentric radius) to nisf qutr falak al-tadwir (epicycle radius) is as al-sittin to al-sitta wa-l-thuluth, i.e. 60 : 6;20. The epicycle centre moves eastward from the eccentric's awj at twice the mean elongation (al-haraka al-wusta li-bu'd ma bayna al-nayyirayn). It returns 490 times in 19 Egyptian years and 300 days, bi-l-taqrib. The Moon moves westward on the epicycle from its awj in harakat al-ikhtilaf (anomaly), returning 348 times in 26 Egyptian years and 99 days.
- **Historical context:** This is Ptolemy's Planetary Hypotheses, which survives complete only in Arabic as Kitab al-Iqtisas. It restates the Almagest models as physical nested spheres, with each model's eccentric radius normalized to 60. The Almagest second lunar model has eccentric radius 49;41 and epicycle radius 5;15 (with R + e = 60). Renormalized to R = 60, the epicycle becomes about 6;20,24, which Ptolemy rounds to 6;20. The mean-motion return periods replace the Almagest tables with integer return counts, a format that Arabic zij makers and the hay'a tradition inherited.
- **Modern exact operator (Stage B):** Epicycle-on-eccentric position vector: P(t) = O_ecc(t) + R u(lambda(t)) + r u(lambda(t) + alpha(t)), where u(theta) = (cos theta, sin theta). The parameter is rho = r/R = (19/3)/60 = 19/180. The underlying exact operator is just the rational ratio 60 : 19/3 = 180 : 19. Its derivation is sexagesimal: 6;20 = 6 + 20/60 = 19/3, so 60/(19/3) = 180/19. Consequences: the epicycle's maximum equation at the eccentric's mean distance is arcsin(19/180), and Earth-to-Moon distance extrema scale linearly in rho. The period data are rational mean motions: 490 double-elongation returns per 19*365+300 = 7235 days (14;45,... days each, half a synodic month). Anomaly: 348 returns per 26*365+99 = 9589 days (27;33,... days, the anomalistic month). Mercury: 144 returns per 144*365+37 = 52597 days (365;15,... days, a sidereal year).
- **Novelty:** N0. The 60 : 6;20 lunar ratio of the Hypotheses is standard and edited (Goldstein 1967; Hamm 2011; Morelon). It is the Almagest lunar model rescaled to R = 60. Its value here is a faithful, sourced, machine-checked formalization. The bracket 6;20 <= 60*5;15/49;41 < 6;21 is a small sourced consistency certificate, not a new result.
- **Exact-Q script spec:** from fractions import Fraction as F. Compute the following and print each together with a boolean flag (no assert).
- sixtwenty = F(6) + F(20,60); print sixtwenty == F(19,3).
- ratio = F(60) / sixtwenty; print ratio == F(180,19).
- Text literal check: F(6) + F(1,3) == sixtwenty.
- Almagest cross-check, labelled EXTERNAL: R = F(49) + F(41,60), r = F(5) + F(15,60), rescaled = 60*r/R = F(18900,2981). Print F(380,60) <= rescaled < F(381,60).
- Periods in days: d1 = 19*365+300 = 7235, d2 = 26*365+99 = 9589, d3 = 144*365+37 = 52597. Print F(885,60) <= F(d1,490) < F(886,60), F(1653,60) <= F(d2,348) < F(1654,60), and F(21915,60) <= F(d3,144) < F(21916,60).
Report PASS only if all flags are True.
- **Exact-Q diagnosis:** The local verdict TRUE is correct: 60/(6+1/3) = 180/19 exactly, and the quote is verbatim. Digit grounding is NONE only because the passage spells the numbers in words. The literals 180 and 19 come from the extractor's reduction, not from the text. There is no radius-60 confusion: 60 is the eccentric radius, as the passage says. The 6;20 value is a rounding of 6;20,24, the Almagest 5;15 rescaled from R = 49;41 to R = 60. It is not a scribal error.
- Bridge `pr:Foundation-0/incentre-lattices#114`: **FALSE_FRIEND**. Incircle and tangent-sphere radius ratios from the Nine Chapters are a different geometric operator; the only overlap is the words 'ratio' and 'radius'.
- Bridge `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: **FALSE_FRIEND**. Bend radius ratios in sheet-metal forming are unrelated to an epicycle/eccentric radius ratio.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: **FALSE_FRIEND**. Counting equilibria of point charges shares no operator with this passage.
- Bridge `astra:findings_astra_w14p_gear_involute_lewis_agma_contact_certs_dec12`: **FALSE_FRIEND**. Planetary gear-train ratios constrain angular velocities through tooth counts. The fixed ratio of model radii here is not that operator, so no statement transports verbatim.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: **FALSE_FRIEND**. Zij table certification concerns tabulated functions and copy errors under a radius-60 sine convention. The shared word 'radius' does not make it the lunar model-ratio operator.
- Bridge `astra:findings_astra_w13y_corrosion_tafel_evans_passivation_certs_dec12`: **FALSE_FRIEND**. Corrosion and Tafel ratios are unrelated; the only overlap is the word 'ratio'.
- Lean blueprint `iqtisas_lunar_radius_ratio` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. 6;20 (in units of 1/60) equals 19/3, and the ratio 60 : 6;20 equals 180 : 19 by cross-multiplication. A scaling lemma shows the ratio is invariant for any common multiple k.

```lean
/-- Sexagesimal 6;20 in units of 1/60. -/
def sixTwenty : Nat := 6 * 60 + 20

theorem sixTwenty_eq : sixTwenty = 380 := rfl

/-- 60 : 6;20 as 3600 : 380 (both in units of 1/60) equals 180 : 19 for any common multiple k. -/
theorem ratio_scale (k : Nat) : (3600 * k) * 19 = 180 * (380 * k) := by
  omega

/-- Kitab al-Iqtisas: eccentric radius : epicycle radius = 60 : 6 1/3 = 180 : 19. -/
theorem iqtisas_lunar_radius_ratio :
    sixTwenty * 3 = 19 * 60 ∧ (60 * 60) * 19 = 180 * sixTwenty := by
  decide
```
  Strategy: Decide on small Nat equalities after the kernel unfolds sixTwenty; the scaling lemma is linear arithmetic, closed by omega.
- Lean blueprint `iqtisas_mean_motion_brackets` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Egyptian-year day counts from the passage: 7235, 9589 and 52597 days. One double-elongation return lies in [14;45, 14;46) days. One anomaly return lies in [27;33, 27;34) days. One return of Mercury's eccentric centre lies in [365;15, 365;16) days. All are rational cross-multiplications.

```lean
/-- Days in y Egyptian years of 365 days plus d days. -/
def egyptianDays (y d : Nat) : Nat := 365 * y + d

theorem egyptianDays_succ (y d : Nat) :
    egyptianDays (y + 1) d = egyptianDays y d + 365 := by
  unfold egyptianDays
  omega

theorem iqtisas_mean_motion_brackets :
    egyptianDays 19 300 = 7235 ∧ egyptianDays 26 99 = 9589 ∧ egyptianDays 144 37 = 52597 ∧
    885 * 490 ≤ egyptianDays 19 300 * 60 ∧ egyptianDays 19 300 * 60 < 886 * 490 ∧
    1653 * 348 ≤ egyptianDays 26 99 * 60 ∧ egyptianDays 26 99 * 60 < 1654 * 348 ∧
    21915 * 144 ≤ egyptianDays 144 37 * 60 ∧ egyptianDays 144 37 * 60 < 21916 * 144 := by
  decide
```
  Strategy: All conjuncts are closed Nat (in)equalities, decided by the kernel with GMP-accelerated Nat arithmetic. The structural lemma is closed by unfold plus omega.
- Lean blueprint `iqtisas_epicycle_rescaling_bracket` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. External cross-check against the Almagest second lunar model (not in this passage). Rescaling epicycle 5;15 from eccentric radius 49;41 to 60 gives 60*5;15/49;41 = 18900/2981. That value lies in [6;20, 6;21), so the Hypotheses' 6;20 is its truncation to minutes.

```lean
/-- Almagest lunar eccentric radius 49;41, in units of 1/60. -/
def almR : Nat := 49 * 60 + 41
/-- Almagest lunar epicycle radius 5;15, in units of 1/60. -/
def almr : Nat := 5 * 60 + 15

theorem alm_values : almR = 2981 ∧ almr = 315 := ⟨rfl, rfl⟩

/-- 380/60 <= 60 * almr / almR < 381/60, cross-multiplied with everything in units of 1/60. -/
theorem iqtisas_epicycle_rescaling_bracket :
    380 * almR ≤ (60 * almr) * 60 ∧ (60 * almr) * 60 < 381 * almR := by
  decide
```
  Strategy: Kernel decision of two closed Nat inequalities: 1132780 <= 1134000 < 1135761.

### qanun-0202: al-Biruni, *al-Qanun al-Mas'udi*

- **Fidelity:** partially_faithful. The quoted claim is verbatim: 'sitta wa-khamsin milan wa-thulthay mil' (OCR ثلتى = ثلثي). The unit chain is correct: the mil is 4000 black cubits (dhira' sawda'), each of 24 fingers (asabi'). Corrections: (1) Al-Biruni's own dip-of-horizon test in India gave a value that 'hovered around fifty-seven miles' (fa-hama hawla al-sab'a wa-l-khamsin milan). That is close to 56 2/3, not 'the same arc'. He therefore relies on al-imtihan al-Ma'muni (OCR 'الموصلى'). (2) The closing sentence does not say the Earth would 'turn 360 times in 24 hours'. It says that if the Earth moved, the zone (mintaqa) of its motion would traverse 360 times the stated miles in 24 hours, i.e. 360 x 56 2/3 = 20400 miles per day. (3) 'qiyas' is not in the passage. (4) Only 'tilka al-zawiya' appears; reading it as one degree of meridian is a contextual inference, since the antecedent is lost in the OCR. Other OCR damage: حهتها is probably حصتها ('its share'). The passage also contains al-Biruni's statement that the Earth has no circular motion about its centre (laysa li-l-ard fi makaniha haraka dawriya), and the sixth principle on the two first motions (westward diurnal, eastward on other poles). Indian figure: the Indians put these miles at nearly double.
- **Own terms (Stage A):** The observers of al-Ma'mun found the share (hissa) of miles for that angle (one part of the great circle on the meridian) to be 56 2/3 mil. The mil is 4000 black dhira', and the dhira' is 24 asabi'. The Indians reckon these miles at about double (qarib min di'fiha). Al-Biruni holds that eyewitness ('iyan) is preferable to report (khabar). In India he obtained the measure of inhitat al-ufuq from the summit (qulla) of a mountain whose perpendicular ('amud) he had made known. From it he extracted the measure of that angle, which came to about 57 mil, so he adopts the Ma'munic test. Were the Earth moving, its mintaqa would cover 360 times those miles in 24 hours.
- **Historical context:** The Abbasid degree measurement under al-Ma'mun (c. 827, plain of Sinjar / Syrian desert) gave 56 2/3 Arabic miles per degree, refining Ptolemy's 500 stadia. In the Qanun (and in more detail in the Tahdid) al-Biruni checks it with his own dip-of-horizon method at a mountain in the Punjab (Nandana), getting about 57 miles. He then uses the figure to show the enormous surface speed a rotating Earth would require, in his discussion of the Earth's rest.
- **Modern exact operator (Stage B):** Definitions: the degree length is d = 56 + 2/3 = 170/3 mi, and the circumference is C = 360 d = 20400 mi. With 1 mi = 4000 cubits and 1 cubit = 24 fingers, C = 81,600,000 cubits = 1,958,400,000 fingers. The equatorial speed under rotation is C/24 = 850 mi/h. Dip method: a tangent from height h touches the sphere of radius R at dip angle a, with cos a = R/(R+h). Hence R(1 - cos a) = h cos a, i.e. R = h cos a / (1 - cos a). With rational cos a = p/q this reads R q = (R+h) p, equivalently R q = R p + h p. Al-Biruni's value differs from the Ma'munic one by 57 - 170/3 = 1/3 mi, a ratio of 171/170.
- **Novelty:** N0. The Ma'munic 56 2/3 miles per degree, al-Biruni's dip method and his roughly 57-mile result are standard and well documented (Nallino, Kennedy, Barmore). The value here is a sourced, machine-checked historical formalization, not a new datum.
- **Exact-Q script spec:** Script steps, using Fraction and int only:
1. d = Fraction(56) + Fraction(2,3); check d == Fraction(170,3).
2. C = 360*d; check C == 20400.
3. Check C*4000 == 81600000 and C*4000*24 == 1958400000.
4. Check C/24 == 850.
5. Check Fraction(57) - d == Fraction(1,3) and Fraction(57)/d == Fraction(171,170).
6. Dip identity on sample rationals (R,h) = (3,1), cos = R/(R+h) = 3/4: check h*c/(1-c) == R.
Collect (name, bool) pairs, print them, and raise SystemExit(1) if any is False. No assert statements.
- **Exact-Q diagnosis:** The local verifier returned TRUE, but its check 56+2/3 == 170/3 is a tautological rewrite of the claim rather than a test of a relation. The informative checks are the circumference 20400 mi, the unit conversions, the 20400 mi per 24 h of the rotation argument, and the 1/3-mile gap to al-Biruni's 57. Digit grounding is NONE because every numeral is written in words (ستة وخمسين، ثلثي، اربعة آلاف، اربع وعشرون، ثلثمائة وستين), not because the claim is missing. The quote is verbatim with the OCR variant ثلتى.
- Bridge `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11 (Signal filter certificates)`: **FALSE_FRIEND**. The shared words 'unit circle / full' refer to the z-plane unit circle. That has nothing to do with the degree length of the terrestrial meridian.
- Bridge `astra:findings_astra_b40_krawczyk_optifab_dec12 (Exact mirror assemblies)`: **FALSE_FRIEND**. 'length/degree' is shared vocabulary only. Two-reflection optics is a different operator from arc-length-per-degree or the dip relation.
- Bridge `astra:findings_astra_b43_cfrp_strengthening_dec12 (CFRP flexure)`: **FALSE_FRIEND**. This is structural flexure. 'length/conditional' is a lexical coincidence.
- Bridge `astra:findings_astra_w5u_kinematics_screw_certs_dec11 (kinematics-screw-certs)`: **FALSE_FRIEND**. Screw kinematics shares only 'length/unit'. No geodetic operator appears on that side.
- Bridge `portal:P321 (math0 PR / Ramsey 6-6)`: **FALSE_FRIEND**. Ramsey-number work shares only the word 'conditional'.
- Bridge `astra:findings_astra_w13y_corrosion_tafel_evans_passivation_certs_dec12 (Corrosion)`: **FALSE_FRIEND**. Electrochemistry shares only the word 'length'.
- Lean blueprint `mamun_degree_circumference` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Works in thirds of a mile. The Ma'munic degree is 56 2/3 mi = 170 thirds, so 360 degrees give 20400 mi. That is 81,600,000 black cubits and 1,958,400,000 fingers, and 20400 mi in 24 h is 850 mi per hour. A parameterized lemma covers any degree length a + b/3.

```lean
def mamunDegreeThirds : Nat := 56 * 3 + 2

theorem circumference_thirds (a b : Nat) : 360 * (3 * a + b) = 3 * (360 * a + 120 * b) := by
  omega

theorem mamun_degree_circumference :
    mamunDegreeThirds = 170 ∧ 360 * mamunDegreeThirds = 3 * 20400 ∧
    20400 * 4000 = 81600000 ∧ 81600000 * 24 = 1958400000 ∧ 24 * 850 = 20400 := by
  decide
```
  Strategy: Linear identity by omega (constant coefficients only). The historical instance is closed by kernel decide on small Nat literals.
- Lean blueprint `biruni_dip_near_mamun` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Al-Biruni's dip result (about 57 mi) exceeds the Ma'munic 56 2/3 mi by exactly 1/3 mi. In thirds, 3*57 - 170 = 1, which is less than one mile (3 thirds). The ratio 57 : 170/3 equals 171 : 170 by cross-multiplication.

```lean
theorem biruni_dip_near_mamun :
    56 * 3 + 2 < 57 * 3 ∧ 57 * 3 - (56 * 3 + 2) = 1 ∧ 1 < 3 ∧
    57 * 3 * 170 = 171 * (56 * 3 + 2) := by
  decide
```
  Strategy: Pure numeral arithmetic closed by decide. The ratio equality is encoded as an integer cross-multiplication.
- Lean blueprint `dip_radius_relation` → `aska-physical`. Local check: **COMPILES_WITH_AXIOMS**. Dip-of-horizon operator. If the dip cosine p/q equals R/(R+h), encoded as R*q = (R+h)*p, then R*q = R*p + h*p, i.e. R(1 - cos a) = h cos a. A historical-shaped numerical instance is included as R=3, h=1, cos a = 3/4.

```lean
theorem dip_radius_relation (R h p q : Nat) (hcos : R * q = (R + h) * p) :
    R * q = R * p + h * p := by
  rw [hcos, Nat.add_mul]

theorem dip_instance : 3 * 4 = (3 + 1) * 3 ∧ 3 * 4 = 3 * 3 + 1 * 3 := by
  decide
```
  Strategy: Rewrite the hypothesis and distribute with core Nat.add_mul; the goal then closes by rfl. The instance is checked by decide.

### mafatih-0062: Abu 'Abdallah al-Khwarizmi al-Katib, *Mafatih al-'ulum*

- **Fidelity:** partially_faithful. The quote 'وهو يفصل تسع الوتر' is verbatim. Stage A is essentially right: the octave is the open note against the string stopped at its half, the fifth stops it 'على ثلاثة' (at a third), the fourth at its quarter (رُبع الوتر), and the tone cuts off a ninth (يفصل تسع الوتر). The Stage B operator is wrong. Stopping 'at a quarter' cuts off a quarter, so the sounding length is 1 - f, not f. The correct sounding lengths are 1/2, 2/3, 3/4 and 8/9, giving frequency ratios 2, 3/2, 4/3 and 9/8. The extraction also omits checkable content and set exact_checkable_claim to null, which is why the local verdict is NO_CLAIM. That omitted content is: the octave at the half; the khinsir of the bamm equals the open mathlath (tuning in fourths), so the fifth is the fourth plus the sabbaba of the mathlath; the fadla/baqiya is 'approximately half a mudda'; and the three ajnas. The ajnas are tanini (mudda, mudda, half mudda), lawni/mulawwan and ta'lifi (quarter, quarter, two muddas). The lawni text 'نصف مدة ونصف مدة وثلث مدة وثلاثة أنصاف مدة' has four parts and is likely corrupt or garbled; the expected chromatic is half, half, one-and-a-half. The passage also lists the 15 notes of the double octave, which are Arabic calques of the Greek Greater Perfect System (proslambanomenos to nete hyperbolaion). Further noise: 'يبن' for 'بين', 'نعمتا' for 'نغمتا', a duplicated phrase, and 'الفرس' standing for an unclear term. No abjad numerals and no sexagesimal values occur.
- **Own terms (Stage A):** On a single string (watar) the bu'd dhi al-kull lies between the open note (mutlaq), which is sajjah, and the note with the string held (zumma) at its half (nisf), which is siyah. The bu'd dhu al-khams (al-ladhi bi-l-khamsa) lies between the mutlaq and the note with the string held at a third (thuluth). The bu'd dhu al-arba' (al-ladhi bi-l-arba'a) lies between the mutlaq of the bamm and its khinsir, where a quarter (rub') of the string is cut off. The bu'd tanini (mudda, 'awda) lies between the mutlaq and the sabbaba, which cuts off a ninth (tus') of the string; the same interval separates sabbaba and binsir. The remainder, fadla or baqiya, lies between binsir and khinsir and is 'nearly half a mudda' (nisf al-mudda bi-l-taqrib). The fourth is named for its four notes: mutlaq, sabbaba, wusta or binsir, and khinsir. The fifth adds the sabbaba of the mathlath, since the khinsir of the bamm and the mutlaq of the mathlath are one note under the tuning (taswiya) of the 'ud. The fourth is divided by three ajnas. Tanini (qawi) uses mudda, mudda, nisf mudda. Lawni (mulawwan) uses semitones plus a larger remainder. Ta'lifi (nazim, rasim) uses rub' mudda, rub' mudda, muddatan.
- **Historical context:** The Mafatih al-'ulum (c. 977) is al-Khwarizmi al-Katib's encyclopaedia of technical terms. Its music chapter glosses the Greek harmonic vocabulary on the 'ud. It follows the Pythagorean-Euclidean string-division tradition (Sectio canonis, Ptolemy's Harmonics) as transmitted through al-Kindi. Its ajnas are the Aristoxenian/Greek diatonic, chromatic and enharmonic genera, and its 15-note double octave is the Greek systema teleion. It is a lexicographic digest close to al-Kindi and al-Farabi, not original theory.
- **Modern exact operator (Stage B):** Let a string of length L be stopped so that a fraction f is cut off. The sounding length becomes (1-f)L. By Mersenne's law (frequency inversely proportional to length at fixed tension and density), the interval ratio is 1/(1-f). Taking f = 1/n gives the superparticular ratio n/(n-1). With n = 2, 3, 4, 9 this yields the octave 2/1, fifth 3/2, fourth 4/3 and tone 9/8. Intervals compose by multiplication: (4/3)(9/8) = 3/2 and (3/2)(4/3) = 2. In general (n+1)/n * (n+2)/(n+1) = (n+2)/n. The tanini genus is the diatonic tetrachord (9/8)^2 * (256/243) = 4/3, whose remainder is the limma 256/243. Since (256/243)^2 = 65536/59049 < 9/8 (cross-multiplied, 524288 < 531441), the limma is slightly less than half a tone, which is what 'bi-l-taqrib' means. The overshoot is the Pythagorean comma (9/8)^6 / 2 = 3^12/2^19 > 1. Concretely, a 324-unit string has mutlaq 324, sabbaba 288, binsir 256, khinsir 243 (= mutlaq of the mathlath), fifth 216 (= sabbaba of the mathlath) and octave 162.
- **Novelty:** N0. Superparticular string division (2:1, 3:2, 4:3, 9:8), the diatonic tetrachord with limma 256/243 and the comma are standard Greek-Arabic harmonics, documented in Euclid's Sectio canonis, al-Kindi and al-Farabi. The value here is a faithful, sourced, machine-checked formalization of al-Khwarizmi's lexicon. The quarter-tone and garbled chromatic genera are given only qualitatively and add no new exact datum.
- **Exact-Q script spec:** Use only fractions.Fraction and int. Define ratio(n) = Fraction(n, n-1), the open-to-stopped ratio after cutting off 1/n. Check the following and print each as a PASS/FAIL line, collecting results in a list without using assert:
- ratio(2) == 2, ratio(3) == Fraction(3,2), ratio(4) == Fraction(4,3), ratio(9) == Fraction(9,8).
- ratio(4)*ratio(9) == ratio(3) (fourth plus tone equals fifth).
- ratio(3)*ratio(4) == 2 (fifth plus fourth equals octave).
- L = 324: compute L - L//2, L - L//3, L - L//4, and s = L - L//9, b = s - s//9, k = L - L//4. Check these equal 162, 216, 243, 288, 256, 243, and that k - k//9 == 216 (sabbaba of the mathlath equals the fifth).
- limma = Fraction(4,3)/Fraction(9,8)**2; check limma == Fraction(256,243).
- Check limma**2 < Fraction(9,8) < limma**2 * Fraction(3**12, 2**19) * Fraction(1) or, more simply, that limma**2 < Fraction(9,8) and that Fraction(9,8)/limma**2 is between 1 and Fraction(11,10) (approximately half).
- Check Fraction(9,8)**6 > 2, and Fraction(9,8)**6/2 == Fraction(3**12, 2**19).
Exit with code 0 iff all PASS.
- **Exact-Q diagnosis:** The local verdict NO_CLAIM is an extraction error, not a defect of the passage. The first pass set exact_checkable_claim to null even though the passage states exact rational divisions (half, third, quarter, ninth) and an approximation claim ('fadla is about half a mudda'). Its operator also confused the cut-off fraction with the sounding length. No radius-60, sexagesimal or abjad issues arise. The approximation claim needs the inequality limma^2 < 9/8, not an equality.
- Bridge `pr:aska-physical/optifab#33 (quarter-wave buckling)`: **FALSE_FRIEND**. 'Quarter' there is a structural buckling wavelength; here it is a string-length division. There is no shared operator.
- Bridge `astra:findings_astra_w1_continuum_dec11`: **FALSE_FRIEND**. Only the generic words 'division' and 'fraction' are shared. Continuum PDE findings have no superparticular-ratio content.
- Bridge `astra:findings_astra_b43_cfrp_strengthening_dec12`: **FALSE_FRIEND**. 'Fraction' and 'length' are shared, but CFRP flexure mechanics are unrelated to monochord ratios.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12`: **FALSE_FRIEND**. 'Fifth' and 'ninth' are shared, but zij certification concerns astronomical tables and copy errors, not musical intervals or string division.
- Bridge `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12`: **FALSE_FRIEND**. The Steklov-gap interval boxes share only 'division' and 'quarter'.
- Bridge `astra:findings_astra_w1_aska_dec11 (OptiFab #11)`: **FALSE_FRIEND**. An optics-fabrication note that shares only the word 'quarter'.
- Lean blueprint `khwarizmi_ud_324` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. On a 324-unit 'ud string, cutting off 1/2, 1/3, 1/4 and 1/9 gives the octave 162, fifth 216, khinsir 243 and sabbaba 288. A second ninth gives the binsir 256. The ninth of the mathlath, whose open string equals the khinsir 243, lands on 216, the fifth. Cross-multiplied, the ratios are 2:1, 3:2, 4:3, 9:8, 9:8. The fadla 256:243, taken twice, is less than a tone, so it is only 'approximately half a mudda'.

```lean
def stopped (L n : Nat) : Nat := L - L / n

theorem khwarizmi_ud_324 :
    stopped 324 2 = 162 ∧ stopped 324 3 = 216 ∧ stopped 324 4 = 243 ∧
    stopped 324 9 = 288 ∧ stopped 288 9 = 256 ∧ stopped 243 9 = 216 ∧
    324 * 1 = 162 * 2 ∧ 324 * 2 = 216 * 3 ∧ 324 * 3 = 243 * 4 ∧
    324 * 8 = 288 * 9 ∧ 288 * 8 = 256 * 9 ∧
    256 * 256 * 8 < 243 * 243 * 9 := by
  decide
```
  Strategy: Closed numerals throughout. Nat subtraction and division reduce in the kernel via GMP acceleration, and the conjunction is decidable through instDecidableAnd, so a single `decide` closes it without axioms.
- Lean blueprint `mafatih_tanini_genus` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. A parameterized lemma: superparticulars chain, (n+1)/n * (n+2)/(n+1) = (n+2)/n, so for n = 2 the fifth plus the fourth gives the octave. The historical instances: fourth plus tone equals fifth; the tanini genus (mudda, mudda, fadla 256/243) fills the fourth exactly; six tones exceed the octave (the Pythagorean comma 3^12 > 2^19).

```lean
theorem superparticular_chain (n : Nat) :
    (n + 1) * (n + 2) * n = n * (n + 1) * (n + 2) := by
  rw [Nat.mul_comm ((n + 1) * (n + 2)) n, ← Nat.mul_assoc]

theorem mafatih_tanini_genus :
    (3 * 4) * 1 = 2 * 3 * 2 ∧
    4 * 9 * 2 = 3 * 8 * 3 ∧
    9 * 9 * 256 * 3 = 8 * 8 * 243 * 4 ∧
    9 ^ 6 > 2 * 8 ^ 6 ∧
    3 ^ 12 > 2 ^ 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := superparticular_chain 2
    decide
  · decide
  · decide
  · decide
  · decide
```
  Strategy: The general lemma uses only Nat.mul_comm and Nat.mul_assoc, both proved by structural induction with no axioms, and the final rewrite closes by rfl. The numerical instances are small closed Nat (in)equalities, each closed by `decide`. The first component (fifth plus fourth equals octave, written as 3/2 * 4/3 = 2/1 cross-multiplied) is also decided directly.

### battani-0045: al-Battani, *al-Zij al-Sabi'*

- **Fidelity:** partially_faithful. What the extraction says is accurate, but its checkable claim is trivial and it misses the passage's real data. Supported by the text: the two hypotheses (epicycle, and an eccentric 'bi-sa'atihi', i.e. of equal size), the statement 'fa-l-ma'na wahid' that they give the same anomaly, al-Battani's choice of the first, the deferent radius of 60 parts, and the verbatim quote. Omitted: (a) the solar epicycle radius 'juz'an wa-arba' daqa'iq wa-nisf wa-rub'', i.e. 2;4,45 parts with R = 60, carried over from the first figure; (b) the worked example, arc tz = 30 degrees from the epicycle apogee t, with the anomaly to be found; (c) the motion rule: the sun moves on the epicycle 'ila khilaf tawali al-buruj', i.e. retrograde, at the daily mean rate, while the epicycle centre moves direct at the same rate. Rule (c) is exactly what makes the two models equivalent. (d) The observation date, year 1194 of Dhu'l-Qarnayn (Seleucid era, c. 882-3 CE). OCR and text damage: 'fadkan' should read 'falakan'; 'al-mutl' should read 'al-mithl'; the lone letter shin after 'falak al-tadwir' is an abbreviation (abjad shin = 300; read 360 parts); 'khatt h' at the end is truncated (probably h-a); the epicycle radius is labelled h-z although in this figure it is a-z = a-t, which looks like a label carried over from the eccentric figure. All numerals are spelled out in words, which explains digit_grounding NONE; it is not an error.
- **Own terms (Stage A):** Al-Battani, al-Zij al-Sabi'. The ikhtilaf (anomaly) of the sun is to be divided degree by degree and tabulated as ta'dil al-shams. Following Batlamiyus, the anomalistic motions can be conceived in two ways (jihatan).
(1) A falak centred on the centre of falak al-buruj carries the centre of a small falak al-tadwir, not enclosing the Earth, toward the succession of the signs at the mean motion in longitude. The body moves on the tadwir.
(2) A falak 'bi-sa'atihi', of equal size, is kharij al-markaz: its centre lies off the ecliptic centre and its circle cuts the first in two points.
Whichever is supposed, 'the meaning is one' for this anomaly.
Worked model: the ecliptic circle abgd has centre h. The tadwir centre is at a, and the diameter is extended to t, al-bu'd al-ab'ad (apogee) of the tadwir. The sun is at z, and a perpendicular zm is dropped to line at. The nisf qutr (radius) of the tadwir is 2 parts 4 minutes and a half and a quarter (2;4,45), in units in which the radius of the falak equal to falak al-buruj is 60 parts. The sun moves on the tadwir contrary to the order of the signs, each day by the mean solar motion, with the tadwir counted as 360 parts. The tadwir centre moves in the order of the signs at the same mean motion, with circle bgd counted as 360 parts. Take arc tz = 30 parts and seek the ikhtilaf at that point.
- **Historical context:** This is the solar model of Almagest III. Ptolemy took over Hipparchus's equivalence of the eccentric and epicycle hypotheses, which goes back to Apollonius. Al-Battani (Harran/Raqqa, d. 929) observed the sun at the equinoxes and the solstice in 1194 Seleucid (c. 882-3 CE) and re-derived the solar eccentricity as 2;4,45 (R = 60), replacing Ptolemy's 2;30. This chapter turns that parameter into a degree-by-degree equation table (Nallino's edition).
- **Modern exact operator (Stage B):** Let the deferent radius be R = 60, the epicycle radius r = 2;4,45 = 7485/3600 = 499/240, the mean longitude L and the anomaly from apogee alpha.
- Position: P = R u(L) + r u(L - alpha') with alpha' = L. The sun's retrograde epicyclic motion at the mean rate cancels the rotation of the radius line, so the epicycle vector has a fixed direction (the apsidal line).
- Equivalence: by commutativity of vector addition, P = r u_0 + R u(L), i.e. an eccentric circle of radius R with centre displaced by e = r.
- Equation of centre: tan q = r sin alpha / (R + r cos alpha). At alpha = 30 degrees this is tan q = (r/2)/(60 + r sqrt3/2) = 0.01682..., so q is about 0;57,50.
- Maximum: sin q_max = r/R = 7485/216000 = 499/14400, giving q_max about 1;59,10, al-Battani's tabulated maximum.
- The extraction's claim itself is only the unit convention R = 60.
- **Novelty:** N0. The eccentric-epicycle equivalence and the equation-of-centre formula are standard Almagest III material. Al-Battani's eccentricity 2;4,45 is a well-documented historical datum (Nallino, Toomer, Swerdlow). Formalizing it is a faithful, sourced certificate, not a new result. The extracted claim (R = 60) is a pure convention.
- **Exact-Q script spec:** Use Fraction and int only.
1. Set R = Fraction(60) and r = Fraction(2) + Fraction(4, 60) + Fraction(45, 3600). Check r == Fraction(499, 240).
2. Check that 'nisf wa rub'' of a minute equals 45 seconds: Fraction(1, 2) + Fraction(1, 4) == Fraction(45, 60) as a fraction of a minute.
3. Compute r / R == Fraction(499, 14400) and compare with Ptolemy's Fraction(150, 3600) / 60 == Fraction(1, 24), which is larger.
4. Enclose sqrt3/2 by c_lo = Fraction(1732, 2000) and c_hi = Fraction(1733, 2000), certified by 1732**2 < 3 * 10**6 < 1733**2.
5. Compute the bounds T_hi = (r / 2) / (R + r * c_lo) and T_lo = (r / 2) / (R + r * c_hi). Report T_lo > Fraction(1, 60) and T_hi < Fraction(17, 1000) as booleans collected in a results dict.
6. Report the trivial check 60 == 60.
Print the verdicts; do not use bare asserts.
- **Exact-Q diagnosis:** The local verdict TRUE is correct but vacuous: lhs and rhs are the same literal 60, which only restates the R = 60 sexagesimal convention. The quote is verbatim. Digit grounding is NONE because the passage writes 'sittun juz'an' in words; there is no digit to ground. The substantive checkable datum, 2;4,45 (= 499/240 parts, ratio 499/14400 to the radius), was missed by the extraction. So was the alpha = 30 degrees example: its value is not stated in this chunk and must be computed, not quoted.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **UNDETERMINED**. This is plausibly a zij-table certification pipeline that could ingest an equation-of-centre table generated from r = 499/240. The title alone does not show whether the same operator, tan q = r sin a / (R + r cos a), is formalized there.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13 (Four positive charges, exactly eleven equilibria)`: **FALSE_FRIEND**. Electrostatic equilibrium counting; it shares only 'centre/radius/rate'.
- Bridge `pr:Foundation-0/incentre-lattices#114 (Nine Chapters incircle rule)`: **FALSE_FRIEND**. Incircle radius of a right triangle; this is a different operator from the epicycle/eccentric composition.
- Bridge `pr:Foundation-0/incentre-lattices#100 (fixed-angle fold response)`: **FALSE_FRIEND**. Structural fold mechanics; the shared words 'centre/fixed' are lexical only.
- Bridge `astra:findings_astra_b47_gdm_torax_continuum_dec12 (Exact transport boxes)`: **FALSE_FRIEND**. Plasma transport bounds; unrelated operator.
- Bridge `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11 (Signal filter certificates)`: **FALSE_FRIEND**. 'Circle' there is the unit circle of the z-transform, not a deferent or epicycle.
- Lean blueprint `battani_solar_epicycle_radius` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. States four facts about the sexagesimal value 'juz'an wa-arba' daqa'iq wa-nisf wa-rub'': (1) adding 'nisf wa rub'' of a minute (30 + 15 seconds) to 2;4 gives 2;4,45 = 7485 seconds; (2) relative to R = 60;0,0 the ratio is 499/14400; (3) it is smaller than Ptolemy's 2;30; (4) a general digit-expansion lemma for all a, b, c.

```lean
def sexa3 (a b c : Nat) : Nat := a * 3600 + b * 60 + c

theorem sexa3_expand (a b c : Nat) : sexa3 a b c = 3600 * a + 60 * b + c := by
  unfold sexa3
  rw [Nat.mul_comm a 3600, Nat.mul_comm b 60]

theorem battani_solar_epicycle_radius :
    sexa3 2 4 0 + 60 / 2 + 60 / 4 = sexa3 2 4 45 ∧
    sexa3 2 4 45 = 7485 ∧
    sexa3 2 4 45 * 14400 = 499 * sexa3 60 0 0 ∧
    sexa3 2 4 45 < sexa3 2 30 0 := by
  decide
```
  Strategy: All quantities are closed Nat terms, so the kernel evaluates them by decide using GMP-accelerated Nat literals. The general lemma is proved by unfolding and rewriting with Nat.mul_comm. No axioms are used.
- Lean blueprint `epicycle_eccentric_equivalence` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. Models 'fa-l-ma'na wahid' (the meaning is one). Let the deferent vector be D (radius 60, at the mean longitude) and the epicycle vector E (radius 2;4,45). E keeps a fixed apsidal direction because the sun's retrograde epicyclic motion equals the mean motion. Then epicycle-on-deferent, D + E, equals the eccentric model: an eccentric centre displaced by E plus a radius D. This holds for all integer coordinate vectors.

```lean
structure V2 where
  x : Int
  y : Int

def V2.add (u v : V2) : V2 := ⟨u.x + v.x, u.y + v.y⟩

theorem epicycle_eccentric_equivalence (D E : V2) : V2.add D E = V2.add E D := by
  cases D with
  | mk dx dy =>
    cases E with
    | mk ex ey =>
      show (⟨dx + ex, dy + ey⟩ : V2) = ⟨ex + dx, ey + dy⟩
      rw [Int.add_comm dx ex, Int.add_comm dy ey]
```
  Strategy: Case on both structures, then rewrite componentwise with Int.add_comm; rw closes the goal by rfl. No simp is used, so no propext is introduced.
- Lean blueprint `battani_tan30_bounds` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. Al-Battani's example arc tz = 30 degrees with r = 499/240 and R = 60. Write c = a/b for cos 30 = sqrt3/2. Then tan q = (r/2)/(R + r c) = 499b / (28800b + 998a). For every rational c in (1732/2000, 1733/2000), an interval that contains sqrt3/2 because 1732^2 < 3*10^6 < 1733^2, we have 1/60 < tan q < 17/1000, so q is just under 1 degree.

```lean
theorem sqrt3_bracket : 1732 * 1732 < 3000000 ∧ 3000000 < 1733 * 1733 := by
  decide

theorem battani_tan30_bounds (a b : Int) (hb : 0 < b)
    (hlo : 1732 * b < 2000 * a) (hhi : 2000 * a < 1733 * b) :
    1 * (28800 * b + 998 * a) < 60 * (499 * b) ∧
    1000 * (499 * b) < 17 * (28800 * b + 998 * a) := by
  exact ⟨by omega, by omega⟩
```
  Strategy: Cross-multiply tan q = 499b/(28800b + 998a) against 1/60 and 17/1000. The lower bound reduces to 499a < 570b, which follows from 2000a < 1733b and b > 0. The upper bound reduces to 9400b < 16966a, which follows from 1732b < 2000a and b > 0. Both are linear integer arithmetic closed by omega. The bracket lemma is closed numerals, proved by decide. If #print axioms reports propext from omega, replace it by explicit Int.lt_of_lt_of_le chains with Int.mul_lt_mul_of_pos_left.

### hind-0067: al-Biruni, *Tahqiq ma li-l-Hind*

- **Fidelity:** partially_faithful. The quoted claim (ماشات المثقال خمسة وخمسة اسابع ماشة) is verbatim and arithmetically correct. Three corrections are needed. (1) Wrong unit in the refuted claim. The informants did not say that two suvarna make a mithqal. They said that two of the dirshakam (درشكم = 6 masha) make a mithqal. Al-Biruni gives the true ratio dirshakam : mithqal = 21 : 20, i.e. dirshakam = mithqal + 1/4 of its 1/5. He suggests the informant meant 'one dirshakam ≈ one mithqal' and doubled it. (2) Wrong physical domain. The passage is metrology: comparing coin and weight units with the mizan held level (موازرة عمود الالة الافق). There is no lever law, centre of gravity or specific weight here. Calling it statics_lever_balance is a mislabel; the mizan is the physical balance, not the alchemical one. (3) The figure 5 5/7 is derived, not stated outright. It follows from: tola = 3/4 suvarna; suvarna = 16 masha, so tola = 12 masha; tola = 3 dirham = 2 + 1/10 mithqal (dirham = 7/10 mithqal); hence mithqal = 12·10/21 = 40/7 masha. The line واعظم اجزاء تولة عشر is damaged: the 12-masha division is implied by 3/4·16. The totals in فاذن في كل سورن ماشة اندي جو كل باذة مدري have dropped out (OCR or scribal loss). Reconstructed from the stated chain they are 16, 64, 256, 1600, 6400, 25600. The local verifier's 'digit_grounding NONE' is expected: the numerals are written as words, and 40 appears only as the reduced numerator.
- **Own terms (Stage A):** Al-Biruni relates the Indian gold units to the mithqal through the dirham.
- The suvarna (سورن) has sixteen masha (ماشة); three quarters of it is the tola (تولة), so the tola has twelve masha.
- The tola balances three of 'our' dirhams, so it is two mithqal and a tenth of a mithqal (مثقالين وعشر مثقال).
- Hence ماشات المثقال خمسة وخمسة اسابع ماشة: the mithqal is five and five-sevenths masha.
- The dirshakam (درشكم, six masha) stands to the mithqal in the nisba of twenty-one to twenty, i.e. it is a mithqal and a quarter of its fifth (مثل المثقال ومثل ربع خمسه).
- So the informants' 'two dirshakam make a mithqal' is a khata'. Two dirshakam are in fact twelve masha, a tola.

Subdivision chain: masha = 4 andi; andi = 4 jau; jau = 6 1/4 kala; kala = 4 pada; pada = 4 mudri.

A Somnath informant gave mithqal = 8 ruh = 16 bal = 256 jau (sha'ira). Al-Biruni judges that this equates the wrong units: their unit is really the tola, and ruh is another name for the masha.

Varahamihira's chain:
- Weights: 4 jau = andi, 4 andi = masha, 16 masha = suvarna, 4 suvarna = pala.
- Dry measures: 4 pala = kurava, 4 kurava = prastha, 4 prastha = adhaka.
- Liquid measures: 8 pala = kurava, 8 kurava = prastha, 4 prastha = adhaka, 4 adhaka = drona.
- **Historical context:** This comes from chapter 15 of al-Biruni's India (c. 1030), on Indian metrology. He compares the gold-weighing units of Hindu sources (Varahamihira, the Arabic Charaka) and of oral informants with the Islamic dirham–mithqal standard of 7:10. The passage reflects his habit of rationalizing heterogeneous systems and exposing informants' errors by exact ratio (nisba). He also reflects explicitly on the unit as a conventional magnitude (مقدار مصطلح على وحدانيته) that varies across places, times and languages.
- **Modern exact operator (Stage B):** Unit conversion is composition of positive rational scale factors (a homomorphism of the multiplicative group Q_{>0}).

Derivation:
- tola/masha = (3/4)·16 = 12.
- tola/mithqal = 3·(7/10) = 21/10.
- Hence mithqal/masha = 12 ÷ 21/10 = 120/21 = 40/7 = 5 + 5/7.
- dirshakam/mithqal = 6 ÷ 40/7 = 42/40 = 21/20 = 1 + (1/4)(1/5).
- 2·dirshakam/mithqal = 21/10 ≠ 1; 2·dirshakam = 12 masha = 1 tola.

Chain products:
- Suvarna = 16 masha = 64 andi = 256 jau = 256·25/4 = 1600 kala = 6400 pada = 25600 mudri.
- Somnath mithqal: 8·2 = 16 bal, 16·16 = 256 jau.
- Varahamihira: dry adhaka = 4^3 = 64 pala; liquid adhaka = 8·8·4 = 256 pala; drona = 1024 pala.
- **Novelty:** N0. The operator is elementary rational unit conversion. The numerical data (mithqal = 5 5/7 masha, dirshakam : mithqal = 21:20) are well documented in Sachau's translation and the standard metrology literature. The value lies in a faithful, sourced, machine-checked record of al-Biruni's derivation and correction, not in any new result.
- **Exact-Q script spec:** Use from fractions import Fraction only.

1. Set:
   - suvarna = Fraction(16) (in masha)
   - tola = Fraction(3,4)*suvarna
   - dirham = Fraction(7,10) (in mithqal)
   - tola_mq = 3*dirham
   - mithqal = tola/tola_mq
2. Check each of the following with if/raise SystemExit (no bare asserts):
   - tola == 12
   - tola_mq == Fraction(21,10)
   - mithqal == Fraction(40,7) and mithqal == 5+Fraction(5,7)
   - dirshakam = Fraction(6); dirshakam/mithqal == Fraction(21,20) == 1+Fraction(1,4)*Fraction(1,5)
   - 2*dirshakam != mithqal and 2*dirshakam == tola
   - chain [16, 16*4, 16*16, 256*Fraction(25,4), 1600*4, 6400*4] == [16, 64, 256, 1600, 6400, 25600]
   - Somnath 8*2*16 == 256
   - Varahamihira 4*4*16 == 256, 4*4*4 == 64, 8*8*4 == 256, 256*4 == 1024
3. Print PASS.
- **Exact-Q diagnosis:** The local verdict TRUE (5+5/7 = 40/7) is correct and the quote is verbatim. However, the first-pass check only restates the mixed number. It does not verify the derivation that al-Biruni's text actually supports (tola = 12 masha = 21/10 mithqal). The spec above adds that check. There is no radius-60 or sexagesimal issue. The text is mildly damaged: 'عشر' for the twelfth division, and the dropped totals in the suvarna chain.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **FALSE_FRIEND**. Shares only 'unit/weight'. Zij table certification (interval enclosures of trigonometric or astronomical tables) is a different operator from rational metrological conversion. The thematic link (detecting copyist errors) is not an operator transfer.
- Bridge `pr:Foundation-0/math0#109 (Weight-6 girth-6 qLDPC)`: **FALSE_FRIEND**. 'Weight' there is Hamming weight of code checks, unrelated to physical weight units.
- Bridge `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12 (Exact boxes, Steklov gap)`: **FALSE_FRIEND**. Spectral enclosure and Krawczyk boxes; the shared word 'unit' is incidental.
- Bridge `astra:findings_astra_w7s_heat_diffusion_cranknicolson_certs_dec11`: **FALSE_FRIEND**. Crank–Nicolson stability certificates; 'weight' means scheme weights, with no unit-conversion operator.
- Bridge `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11`: **FALSE_FRIEND**. Z-transform filter coefficients and unit circle; lexical overlap only.
- Bridge `portal:P593 (Foundation-0/continuum#53)`: **FALSE_FRIEND**. A continuum PR portal sharing the word 'unit'; no metrological ratio operator.
- Lean blueprint `biruni_mithqal_eq_five_five_sevenths_masha` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Tola = 3/4 suvarna = 12 masha (with suvarna = 16 masha). Tola = 3 dirham = 21/10 mithqal (dirham = 7/10 mithqal). Hence mithqal = 40/7 = 5 + 5/7 masha, checked by cross-multiplication.

```lean
def suvarnaMasha : Nat := 16
def tolaMasha : Nat := 12
def dirhamPerTola : Nat := 3
-- dirham = dirhamNum/dirhamDen mithqal
def dirhamNum : Nat := 7
def dirhamDen : Nat := 10

-- mithqal in masha = tolaMasha / (dirhamPerTola*dirhamNum/dirhamDen) = 40/7
theorem biruni_mithqal_eq_five_five_sevenths_masha :
    4 * tolaMasha = 3 * suvarnaMasha ∧
    dirhamPerTola * dirhamNum * 10 = 21 * dirhamDen ∧
    tolaMasha * dirhamDen * 7 = 40 * (dirhamPerTola * dirhamNum) ∧
    40 = 5 * 7 + 5 := by
  decide
```
  Strategy: All conjuncts are closed Nat equalities on small literals behind defs; `decide` evaluates them in the kernel with no axioms.
- Lean blueprint `biruni_dirshakam_mithqal_ratio` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Work in units of 1/7 masha: masha = 7, mithqal = 40, dirshakam = 6 masha = 42. Then dirshakam : mithqal = 21 : 20 = 1 + (1/4)(1/5). Two dirshakam do not make a mithqal; they make 12 masha, one tola. A scaled form holds for all n.

```lean
def mashaU : Nat := 7
def mithqalU : Nat := 40
def dirshakamU : Nat := 6 * mashaU
def tolaU : Nat := 12 * mashaU

theorem dirshakam_mithqal_scaled (n : Nat) : n * 42 * 20 = n * 40 * 21 :=
  (Nat.mul_assoc n 42 20).trans (Nat.mul_assoc n 40 21).symm

theorem biruni_dirshakam_mithqal_ratio :
    20 * dirshakamU = 21 * mithqalU ∧
    21 = 20 + 1 ∧ 4 * 5 = 20 ∧
    2 * dirshakamU ≠ mithqalU ∧
    2 * dirshakamU = tolaU ∧
    dirshakamU = 42 := by
  decide
```
  Strategy: The main theorem is closed Nat arithmetic via `decide`. The parametric helper uses core `Nat.mul_assoc` (proved by structural induction, axiom-free). It chains with Eq.trans, where 42*20 and 40*21 reduce definitionally to 840.
- Lean blueprint `biruni_indian_weight_chains` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Suvarna = 16 masha = 64 andi = 256 jau = 1600 kala (jau = 25/4 kala) = 6400 pada = 25600 mudri. Somnath mithqal = 8 ruh = 16 bal = 256 jau. Varahamihira: suvarna = 256 jau; dry adhaka = 64 pala; liquid adhaka = 256 pala; drona = 1024 pala.

```lean
def suvarnaAndi : Nat := 16 * 4
def suvarnaJau : Nat := suvarnaAndi * 4
-- jau = 25/4 kala, so 4 * kala = 25 * jau
def suvarnaKala : Nat := 1600
def suvarnaPada : Nat := suvarnaKala * 4
def suvarnaMudri : Nat := suvarnaPada * 4

theorem biruni_indian_weight_chains :
    suvarnaAndi = 64 ∧ suvarnaJau = 256 ∧
    4 * suvarnaKala = 25 * suvarnaJau ∧
    suvarnaPada = 6400 ∧ suvarnaMudri = 25600 ∧
    8 * 2 = 16 ∧ 8 * 2 * 16 = 256 ∧
    4 * 4 * 16 = suvarnaJau ∧
    4 * 4 * 4 = 64 ∧ 8 * 8 * 4 = 256 ∧ 8 * 8 * 4 * 4 = 1024 := by
  decide
```
  Strategy: Closed Nat products of small literals; a single `decide` with no axioms.

### hind-0178: al-Biruni, *Tahqiq ma li-l-Hind*

- **Fidelity:** partially_faithful. The claim quote is verbatim: 'fa-l-daqiqa fi falak Zuhal mi'atan wa-ithnan wa-sittun di'fan li-l-daqiqa fi falak al-qamar', i.e. 262 times. The numeral is written in words, which is why digit grounding is NONE. The extraction has five errors. (1) 'misaha' here means linear measure, the length of the circuit in yojanas (jawzan). It is not an area. (2) The procedure is garbled. Divide the kalpa total of yojanas by a planet's revolutions to get its circumference. Then multiply by the diameter term of the diameter:circumference ratio and divide by the circumference term, which gives the radius (bu'd min markaz al-ard). The circumference is not divided by the revolution count to give a radius. (3) The names are garbled. 'Blinks' is Pulisa (b-l-s). 'Brahmahar' is Varahamihira (b-r-a-h-m-h-r). Brahmagupta is b-r-h-m-k-w-b-t. b-l-b-h-d-r is Balabhadra. (4) The rounding rule applies to Biruni's tabulated radii: fractions under 1/2 are dropped and fractions over 1/2 are completed. It is not part of the model. (5) The extraction omits four items: Biruni's Ptolemaic nested-sphere premise (the farthest distance of each planet equals the nearest distance of the next); his criticism that the Indian scheme needs an axis-like holder (masik), as if aether had weight; the only two means of ordering planets, occultation (satr) and parallax (ikhtilaf al-manzar), the latter imperceptible except for the Moon; and Pulisa's circuit of 21600 with radius 3438. OCR damage: many numerals are blank (Varahamihira's solar and stellar distances, the Moon's body diameter, kalpa and caturyuga totals, the two pi ratios). Nothing should be reconstructed into them from this passage. Substantive problem: the passage gives no derivation of 262. Under the Indian equal-linear-speed model the ratio should equal the Moon's revolutions divided by Saturn's. With the Brahmasphutasiddhanta kalpa counts (external to this passage) that is about 394.04, not 262. The figure is therefore internally unexplained.
- **Own terms (Stage A):** Al-Biruni reports the Indian doctrine (madhhab al-Hind) of tasawi al-harakat wa-ikhtilaf al-masafat: every planet covers an equal linear distance in equal times. Hence the slowness of the upper planet comes from the width (ittisa') of its falak, and the speed of the lower from its narrowness. A daqiqa of the falak of Zuhal is therefore 262 di'f of the daqiqa of the falak of the Moon, and their periods differ while their motions are equal. The asl, which Biruni himself calls majhul to him, is that the misaha of one daqiqa of the lunar falak is 15 jawzan. Balabhadra derives it thus: the Moon's rising or setting takes 32 daqa'iq of the circuit (dawr al-falak); the jawzan of the Moon's body-diameter, divided by these 32 daqa'iq, gives 15 jawzan per daqiqa. Multiplied by the daqa'iq of the circuit (21600), this gives the lunar circuit in jawzan. Times the lunar revolutions in a kalpa (or caturyuga) it gives the jawzan of the sky (jawzan falak al-buruj), which is equal for every planet. Divided by any planet's revolutions it gives that planet's circuit. Then nisbat al-qutr ila al-dawr turns the circuit into nisf al-qutr, the planet's distance from markaz al-ard. Pulisa takes the dawr of every falak as 21600 and its nisf qutr as 3438.
- **Historical context:** The chapter of the Kitab fi tahqiq ma li-l-Hind on planetary distances contrasts the Ptolemaic nested-sphere scheme of the Planetary Hypotheses (contiguous spheres, no void) with the Indian siddhantic scheme. In the Indian scheme the yojana-orbit of each planet is fixed by equal linear velocity, from the Paulisa, Brahmagupta (Brahmasphutasiddhanta, Khandakhadyaka) and Varahamihira traditions. Biruni reports and recomputes the Indian figures in tables, openly doubts their empirical basis (the 15-yojana minute), and notes the Ptolemaic point that only occultation and lunar parallax can order the planets.
- **Modern exact operator (Stage B):** Equal linear speed model. Let V be the yojanas traversed in a kalpa by every planet and N_p the revolutions of planet p per kalpa. Then circumference C_p = V/N_p, so C_S/C_M = N_M/N_S, and the arc-minute measure is C_p/21600, so minute ratio = N_M/N_S. The lunar circuit is C_M = 15*21600 = 324000 yojanas, with 15 = (Moon diameter in yojanas)/32. The radius is r_p = C_p*d/c, where c/d approximates pi. Pulisa: r = 21600/(2*pi), which lies in [3437.5, 3438.5) for pi in (3.14159, 3.14160) and rounds to 3438, the classical Indian sine-radius (R = 3438 arc-minutes, one radian in minutes). With Brahmagupta's counts N_M = 57753300000 and N_S = 146567298, N_M/N_S lies in (394, 395), which does not give 262.
- **Novelty:** N0. Equal-velocity orbit sizing, the 324000-yojana lunar orbit and the R = 3438 radius are standard and well documented in the history of Indian astronomy (Pingree, Sachau's notes). The formalization is a faithful sourced certificate, not a new result. The only distinctive item, the 262 ratio, is a datum whose derivation is not reproducible from the standard revolution numbers. It should be logged as a textual anomaly rather than a verified object.
- **Exact-Q script spec:** Use Fraction and int only. (a) Quoted claim: check that Fraction(262) == Fraction(262) and record it as tautological; the input is word-numeral transcription only. (b) Lunar orbit: check that 15*360*60 == 324000. (c) Pulisa radius: take PI_LO = Fraction(314159, 100000) and PI_HI = Fraction(314160, 100000), justified by any rigorous enclosure, e.g. a Machin series with remainder bound. Check that Fraction(21600)/(2*PI_HI) >= Fraction(6875, 2) and Fraction(21600)/(2*PI_LO) < Fraction(6877, 2). Conclude that round(21600/(2*pi)) == 3438. (d) Model consistency, using external Brahmagupta counts NM = 57753300000 and NS = 146567298: compute q = Fraction(NM, NS). Check that 394 < q < 395 and q != 262, and print that the 262 figure is NOT reproduced. Report results through if/else with printed verdict strings, not bare asserts.
- **Exact-Q diagnosis:** The local verdict TRUE is vacuous. lhs and rhs are the same transcribed number, so all it confirms is that the words mi'atan wa-ithnan wa-sittun mean 262. The quote is VERBATIM and digit grounding is NONE only because the numeral is spelled out. The physically meaningful check fails or is undetermined: the passage's own model (equal linear speeds) makes the minute ratio equal the revolution ratio, about 394.04 with Brahmagupta's kalpa counts (about 394.05 with Pulisa's caturyuga counts 57753336/146564). Possible explanations are a scribal or edition corruption of the number word, a figure taken from a different source or parameter set, or an error by Biruni or his informant; the passage cannot decide among them. Many other numerals in the chunk are OCR-blanked and cannot be checked.
- Bridge `astra:findings_astra_b43_cfrp_strengthening_dec12 (CFRP flexure companion)`: **FALSE_FRIEND**. The shared words are 'area', 'rate' and 'gives'. CFRP flexural strengthening has no orbit-sizing or ratio-of-periods operator, and 'misaha' here is a length, not an area.
- Bridge `astra:findings_astra_b38_tangential_fibral_rigidity_dec12 (Double-bridge CFRP and continuous Bloch stability)`: **FALSE_FRIEND**. Here 'orbit' means a dynamical or Bloch orbit in stability analysis, not a planetary circuit; there is no shared operator.
- Bridge `pr:Foundation-0/math0#109 (qLDPC exact frontier, distance closure)`: **FALSE_FRIEND**. 'Distance' here is Hamming or code distance, unrelated to geocentric planetary distance.
- Bridge `astra:findings_astra_b41_continuum_exact_box_krawczyk_dec12 (Exact boxes, Steklov gap)`: **FALSE_FRIEND**. Interval/Krawczyk enclosures of a spectral problem share only the words 'fixed' and 'gives'. Rational enclosure as a method is generic and does not transport any statement.
- Bridge `astra:findings_astra_b32_tangential_optifab_modulo_ksy_so3_dec12 (Interferometric phase and mirror alignment)`: **FALSE_FRIEND**. An optical phase and alignment operator has no relation to equal-speed orbit scaling.
- Bridge `astra:findings_astra_w9d_circuit_kirchhoff_tellegen_certs_dec11 (Circuit certificates)`: **FALSE_FRIEND**. 'Circuit' here is an electrical network (Kirchhoff/Tellegen), not dawr al-falak.
- Lean blueprint `balabhadra_moon_orbit` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. The circuit has 360*60 = 21600 daqa'iq. With the misaha of one lunar daqiqa equal to 15 jawzan, the lunar circuit is 324000 jawzan. This is the historical instance of the general law orbit = (jawzan per minute) * 21600.

```lean
def minutesInCircuit : Nat := 360 * 60

def orbitMeasure (jawzanPerMinute : Nat) : Nat := jawzanPerMinute * minutesInCircuit

theorem orbitMeasure_eq (m : Nat) : orbitMeasure m = m * 21600 := rfl

theorem balabhadra_moon_orbit : orbitMeasure 15 = 324000 ∧ (∀ m : Nat, orbitMeasure m = m * 21600) :=
  ⟨by decide, orbitMeasure_eq⟩
```
  Strategy: The general clause holds by rfl, since the kernel reduces the literal product 360*60 to 21600. The instance is closed by decide on a Nat equality, using kernel GMP-accelerated literals.
- Lean blueprint `pulisa_radius_rounds_to_3438` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Pulisa gives dawr 21600 and nisf qutr 3438. For pi in (314159/100000, 314160/100000) we have 3437.5 <= 21600/(2*pi) < 3438.5, encoded by cross-multiplication as 6875*piHi <= 21600*den and 21600*den < 6877*piLo. The exact radius therefore rounds to 3438, and Biruni's rounding rule (drop fractions under 1/2, complete those over 1/2) reproduces it.

```lean
def piLoNum : Nat := 314159

def piHiNum : Nat := 314160

def piDen : Nat := 100000

theorem pulisa_radius_rounds_to_3438 :
    6875 * piHiNum ≤ 21600 * piDen ∧ 21600 * piDen < 6877 * piLoNum := by
  decide
```
  Strategy: Closed by decide on two Nat comparisons of about 10 digits, evaluated in the kernel via Nat.ble on literals. The enclosure 3.14159 < pi < 3.14160 is cited externally; the theorem is the rational cross-multiplied consequence.
- Lean blueprint `equal_speed_ratio_saturn_moon` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Under tasawi al-harakat, the Saturn/Moon minute ratio equals N_Moon/N_Saturn. With Brahmagupta's kalpa revolutions (Moon 57753300000, Saturn 146567298; external to this passage) the ratio lies strictly between 394 and 395 and is not 262. This certifies that the quoted 262 is not derivable from the model with these parameters.

```lean
def moonRevKalpa : Nat := 57753300000

def saturnRevKalpa : Nat := 146567298

theorem equal_speed_ratio_saturn_moon :
    394 * saturnRevKalpa < moonRevKalpa ∧ moonRevKalpa < 395 * saturnRevKalpa ∧ moonRevKalpa ≠ 262 * saturnRevKalpa := by
  decide
```
  Strategy: Closed by decide on a conjunction of Nat order and disequality facts between 11-digit literals, using kernel Nat literal arithmetic.

### pal-iqtisas-0008: Ptolemy (Arabic tr.), *Kitab al-Iqtisas*

- **Fidelity:** partially_faithful. The checked claim is correct and verbatim: the ratio of the eccentric's radius to the distance between its centre and the ecliptic centre is 60 : (2 + 1/2 + 1/4), i.e. 60 : 2;45. The extraction has four problems. (1) It glosses falak al-tadwir as 'deferent'. It is the epicycle. The deferent is al-falak al-kharij al-markaz, and the ecliptic-centred outer sphere only carries the inclined sphere. (2) It omits the equant construction. Two points lie on the apsidal line, with the gap between them equal to the distance from the ecliptic centre to the nearer point (bisected eccentricity). The nearer point is the eccentric centre. The farther point is the centre of uniform motion of the epicycle centre. (3) It omits other data the passage does contain: the epicycle ratio 60 : 11;30; the apsidal line 20 parts preceding the northern limit; the period of 18 returns in 213 Egyptian years 240 days (plus about one minute); and the second inclination of 1;30 for the epicyclic plane. (4) The '75' flagged as a literal is the extraction's decimal 2.75. It does not occur in the passage, where all numerals are written out in words. The final sentence breaks off before the apogee longitude is given, so nothing about that value may be supplied.
- **Own terms (Stage A):** Fi kurat al-Mushtari. An outer sphere centred on markaz falak al-buruj moves uniformly from west to east with the motion of the fixed-star sphere. It carries an inclined sphere (falak ma'il) with the same centre, whose plane is inclined by 1;30 parts where a right angle is 90 parts. In the inclined plane, a straight line runs from the ecliptic centre toward the point 20 parts preceding the northern limit (muntaha al-shamal). On this line lie two points, each the same distance farther out: ecliptic centre to near point equals near point to far point. The nearer point is the fixed centre of al-falak al-kharij al-markaz. The nisba of its radius to the distance between its centre and the ecliptic centre is 60 : 2;45 (al-ithnayn wa-l-nisf wa-l-rub'). The centre of falak al-tadwir always lies on the eccentric. It moves uniformly in the order of the signs about the farther point. In 213 Egyptian years and 240 days it makes 18 returns, approximately, the excess being one minute. The epicycle's apogee and perigee (al-awj, al-bu'd al-aqrab) are fixed by the line through the farther point. A small sphere concentric with the epicycle rotates against the motion, carrying an inclined sphere at 1;30. The nisba of the eccentric's radius to the epicycle's radius is 60 : 11;30. The planet moves uniformly on the epicycle from the awj, contrary to the motion of the universe, with the sun's mean motion relative to the fixed stars.
- **Historical context:** Kitab al-Iqtisas is the Arabic version of Ptolemy's Planetary Hypotheses (Book I). Book I turns the geometric models of the Almagest into a stated arrangement of spheres, giving their motions, inclinations and size ratios. The Jupiter parameters repeat those of Almagest IX-XI: eccentricity 2;45 with a bisected eccentricity (equant at 5;30) and epicycle radius 11;30 on R = 60. The Almagest's separate latitude theory is replaced here by fixed plane inclinations of 1;30. The Arabic text, edited by Goldstein (1967) and studied by Hamm (2011), shaped the later hay'a tradition and its critiques of the equant.
- **Modern exact operator (Stage B):** Model in the inclined plane, with unit vector u toward the eccentric's apogee and radius R = 60.
- Eccentric centre: C = e u, with e = 2;45 = 11/4.
- Equant point: Q = 2e u = (11/2) u.
- Epicycle centre P: lies on |P - C| = R, and its direction seen from Q advances uniformly, arg(P - Q) = omega t. Here omega = 2 pi * 18 / (213*365 + 240) per day, a period of 4332;30 days.
- Planet: P + r (cos phi, sin phi), with r = 11;30 = 23/2 and phi uniform at the solar mean rate.

Exact dimensionless data:
- e/R = 11/240
- 2e/R = 11/120
- r/R = 23/120
- deferent and epicycle plane inclinations 1;30 = (1/60) of a right angle.

The bisection condition is the betweenness identity |C - 0| = |Q - C| = e, so C is the midpoint of O and Q. Modern comparison: Jupiter's Kepler eccentricity is about 0.048, and the equant offset 2e/R ≈ 0.092 approximates the Keplerian 2e at first order. This is a comparison only, not something the passage contains.
- **Novelty:** N0. These are the standard Ptolemaic Jupiter parameters: e = 2;45, equant at 2e, r = 11;30, sidereal period about 4332.5 days. They are well documented in the Almagest and in the Hypotheses literature (Goldstein, Hamm, Neugebauer HAMA). Their value here is a sourced, machine-checked encoding of the Arabic Hypotheses text, not a new result.
- **Exact-Q script spec:** Use Fraction and int only.
1. e = Fraction(2) + Fraction(1,2) + Fraction(1,4); confirm e == Fraction(11,4) and e == Fraction(2*60+45, 60) (sexagesimal 2;45).
2. Eccentricity ratio: confirm e / 60 == Fraction(11,240); equant offset 2*e == Fraction(5*60+30, 60).
3. Epicycle: r = Fraction(11) + Fraction(1,2); confirm r / 60 == Fraction(23,120).
4. Inclination: i = Fraction(1) + Fraction(1,2); confirm i / 90 == Fraction(1,60).
5. Period: days = 213*365 + 240; confirm days == 77985 and Fraction(days, 18) == Fraction(8665, 2), i.e. 4332;30 days.
6. Report each check by recording a boolean in a results dict and printing PASS/FAIL. Raise an exception on failure; do not use bare asserts.
- **Exact-Q diagnosis:** The local verdict TRUE is correct: 2 + 1/2 + 1/4 = 11/4 exactly, and the quote is verbatim. Digit grounding NONE is expected because the passage writes every numeral in words (al-sittin, al-ithnayn wa-l-nisf wa-l-rub'). The literal '75' comes from the extraction's decimal rendering 2.75, not from the text. The canonical encoding is sexagesimal 2;45 = 165/60 on a radius-60 base. No radius-60 versus unit-circle conflict arises, because the claim is a pure ratio.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13`: **FALSE_FRIEND**. Counting the equilibria of point charges shares only the words ratio, radius and offset. There is no eccentric, equant or epicycle operator.
- Bridge `pr:Foundation-0/incentre-lattices#100`: **FALSE_FRIEND**. This is a fixed-angle fold response in lattice mechanics. The shared words 'fixed' and 'angle' are lexical only.
- Bridge `pr:Foundation-0/incentre-lattices#114`: **FALSE_FRIEND**. Incircle and tangent-sphere radius ratios form a different geometric operator from the eccentricity ratio R:e.
- Bridge `astra:findings_astra_w14r_sheet_metal_bending_springback_fld_certs_dec12`: **FALSE_FRIEND**. Bend radius ratios in sheet metal have no planetary-model content.
- Bridge `repo:aska-physical/funi-frame`: **FALSE_FRIEND**. The only shared word is 'centres'. No operator is shared.
- Bridge `pr:aska-physical/optifab#37`: **FALSE_FRIEND**. The CNC tolerance offset is unrelated to the eccentric offset.
- Lean blueprint `iqtisas_jupiter_parameters` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Encodes Jupiter's parameters in units of 1/60, using the convention a;b = 60a + b. It proves four facts: 2;45 = 2 + 1/2 + 1/4 = 11/4; e/R = 11/240 with R = 60; the equant lies at 2e = 5;30; and r/R = 23/120 for r = 11;30. It adds that the inclination 1;30 is 1/60 of a right angle (90 parts), and proves the bisection identity for every eccentricity e.

```lean
def sexa1 (a b : Nat) : Nat := a * 60 + b

theorem eccentric_bisect (e : Nat) : 2 * e - e = e - 0 := by omega

theorem iqtisas_jupiter_parameters :
    sexa1 2 45 * 4 = 11 * 60 ∧
    sexa1 2 45 * 240 = (60 * 60) * 11 ∧
    2 * sexa1 2 45 = sexa1 5 30 ∧
    sexa1 11 30 * 120 = (60 * 60) * 23 ∧
    sexa1 1 30 * 60 = sexa1 90 0 := by decide
```
  Strategy: Every conjunct is a closed Nat equality of moderate size, decided by kernel evaluation with `decide`. The parameterised bisection lemma is linear arithmetic over Nat, proved by `omega`. No axioms are used.
- Lean blueprint `iqtisas_jupiter_period` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. The passage gives 18 returns of the epicycle centre in 213 Egyptian years (365 days each) and 240 days. That is 77985 days, so one return takes 4332 1/2 days. The rational is encoded by cross-multiplication, and the Euclidean division is shown as 18*4332 + 9.

```lean
def egyptianDays (y d : Nat) : Nat := y * 365 + d

theorem egyptianDays_add (y d : Nat) : egyptianDays (y + 1) d = egyptianDays y d + 365 := by
  unfold egyptianDays
  omega

theorem iqtisas_jupiter_period :
    egyptianDays 213 240 = 77985 ∧
    egyptianDays 213 240 * 2 = 18 * 8665 ∧
    egyptianDays 213 240 = 18 * 4332 + 9 := by decide
```
  Strategy: The closed numeric equalities are proved by `decide`. The helper lemma states the calendar structure for every year count and is proved by unfolding and `omega`. No axioms are used.

### pal-tashil-0000: Thabit ibn Qurra, *Tashil al-Majisti*

- **Fidelity:** faithful. The quote occurs verbatim in the definition of al-sa'at al-mu'tadila: 'allati takunu kull sa'a minha, bi-miqdar ma yadur al-falak, khams 'ashrata daraja'. The extraction renders it correctly. Four minor corrections follow. (1) The passage states only '15 degrees per equinoctial hour'. The equation 15 = 360/24 is an inference: 360 and 24 appear nowhere in the passage. It is a correct inference, because day arc plus night arc is the full circle (qaws al-layl 'ma yabqa li-tamam al-da'ira') and each is divided into 12 hours. (2) The 15 degrees are degrees of the daily rotation measured on mu'addil al-nahar, i.e. time-degrees (azman). They are not ecliptic degrees. (3) The temporal hours are defined twice. First as nisf suds (1/12) of the day or of the night. Then, in time-degrees, as nisf suds of qaws al-nahar or qaws al-layl. The extraction's paraphrase is acceptable. (4) operator_family 'planetary_parameter' is a mislabel. This is a time-reckoning convention of the first (diurnal) motion. Digit grounding NONE is expected, because the numeral is spelled out in words (khams 'ashra), not written as digits or abjad. The rest of the chunk is definitional (mu'addil al-nahar, falak al-buruj, al-mayl, sa'at al-mashriq, matali', 'ard al-balad, al-'uqdatan / al-ra's wa-l-jawzahr / al-dhanab) and carries no further numerical claim.
- **Own terms (Stage A):** Al-sa'at al-mu'tadila (equal hours) are hours each of which is the amount through which al-falak turns, khams 'ashra daraja. Al-sa'at al-zamaniyya (also al-mu'wajja, unequal) are each nisf suds of the day or nisf suds of the night, and are not equal to one another. Qaws al-nahar is the arc above the earth of the circle parallel to mu'addil al-nahar on which the sun (or a kawkab) turns on a given day; qaws al-layl is what remains to complete that circle. Azman sa'at al-nahar is nisf suds qaws al-nahar, and azman sa'at al-layl is nisf suds qaws al-layl. It follows that a day-hour and a night-hour together amount to two equal hours. Only when qaws al-nahar equals qaws al-layl is a temporal hour equal to an equal hour.
- **Historical context:** Thabit ibn Qurra's Tashil al-Majisti is a primer of definitions preparing readers for Ptolemy's Almagest. It follows the Almagest's own distinction (II.9) between equinoctial and seasonal hours. That distinction goes back to Hellenistic astronomy (Geminus, Hipparchus) and was standard in the zij tradition. Here 15 time-degrees per equal hour is a definitional convention, not a measurement.
- **Modern exact operator (Stage B):** Uniform diurnal rotation runs at omega = 360 deg / 24 h = 15 deg/h of right ascension (hour angle). Equivalently, 1 deg of hour angle = 4 min of time. Let D be the diurnal (day) arc in time-degrees, 0 <= D <= 360. The night arc is 360 - D. The seasonal hour is D/12 by day and (360-D)/12 by night, so day-hour + night-hour = 360/12 = 30 = 2*15. The seasonal day-hour equals the equinoctial hour, D/12 = 15, iff D = 180, iff (360-D)/12 = 15. That is the case at the equinox, or for any place on the equator (sphaera recta). The number of equinoctial hours of daylight is D/15.
- **Novelty:** N0. The 15 deg = 1 equinoctial hour convention and the seasonal-hour definitions are standard and thoroughly documented (Almagest II.9 and every Arabic zij). Thabit's wording adds no distinctive parameter or method. The value lies only in a faithful, sourced, machine-checked formalization of the definitional relations.
- **Exact-Q script spec:** Use only Fraction and int. Steps: (1) set ok1 = (Fraction(360,24) == Fraction(15)); (2) set ok2 = (Fraction(15*60,15) == 60), i.e. 1 degree of turning = 4 minutes of time, via Fraction(60,15)==4; (3) loop over D in range(0,361) and check that Fraction(D,12) + Fraction(360-D,12) == 30; (4) for every D, check that (Fraction(D,12) == 15) == (D == 180) and (Fraction(360-D,12) == 15) == (D == 180). Collect failures in a list. Print 'PASS' if the list is empty, else print the failures and exit with sys.exit(1). No floats and no bare assert.
- **Exact-Q diagnosis:** The local verdict TRUE is correct: 360/24 = 15 exactly. The quote is verbatim. Digit grounding NONE is not an error: the passage writes the number in words (khams 'ashra), and 360 and 24 are supplied by the extraction rather than read from the text. The faithful check is therefore 'equal hour = 15 time-degrees', together with the implied closure 'day arc + night arc = full circle divided into 12 + 12 hours'. No radius-60, sexagesimal or abjad issue arises.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **FALSE_FRIEND**. The shared words 'fixed' and 'degrees' are generic. Zij table certification concerns tabulated function values and copy errors, not the 15 deg/h time-reckoning operator. It is thematically adjacent (Arabic astronomy) but has no common operator to transport.
- Bridge `astra:findings_astra_b64_math0_alpoge_oai_tower_dec13 (Effective abc multipliers and cubic thresholds)`: **FALSE_FRIEND**. Number-theoretic abc bounds. 'Increment' and 'turn' are lexical coincidences.
- Bridge `astra:findings_astra_w1_aska_dec11 (aska-physical OptiFab #11)`: **FALSE_FRIEND**. Optics fabrication findings. 'Hour', 'fixed' and 'turn' are not the diurnal-rotation operator.
- Bridge `pr:Foundation-0/incentre-lattices#100 (fixed-angle fold response)`: **FALSE_FRIEND**. A fold-mechanics fixed angle is unrelated to the hour-angle/time-degree conversion.
- Bridge `repo:Foundation-0/math0`: **FALSE_FRIEND**. There are no shared terms and no evidence of a 360/24 or seasonal-hour operator. The bare repository match carries no operator content.
- Bridge `pr:Foundation-0/incentre-lattices#64 (README staging cleanup)`: **FALSE_FRIEND**. A housekeeping PR with no shared terms or mathematical operator.
- Lean blueprint `thabit_equinoctial_hour` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. Al-sa'at al-mu'tadila: each equal hour is 15 degrees of the turning of al-falak. Hours add linearly. 24 equal hours make the full circle of 360, and any fewer hours fall short of the full circle.

```lean
/-! Thabit ibn Qurra, Tashil al-Majisti: al-sa'at al-mu'tadila,
    'bi-miqdar ma yadur al-falak, khams 'ashrata daraja'. Degrees are time-degrees on mu'addil al-nahar. -/

def fullTurnDeg : Nat := 360

def equinoctialHourDeg : Nat := 15

/-- n equal hours of the diurnal turning, in degrees of the equator. -/
def hoursToDeg (n : Nat) : Nat := equinoctialHourDeg * n

theorem hoursToDeg_add (m n : Nat) : hoursToDeg (m + n) = hoursToDeg m + hoursToDeg n := by
  unfold hoursToDeg
  exact Nat.mul_add _ _ _

theorem thabit_equinoctial_hour :
    hoursToDeg 24 = fullTurnDeg ∧ (∀ n : Nat, n < 24 → hoursToDeg n < fullTurnDeg) := by
  refine ⟨rfl, ?_⟩
  intro n h
  show 15 * n < 360
  omega
```
  Strategy: The instance 15*24 = 360 reduces by rfl on Nat literals. The bound n < 24 implies 15*n < 360, which is linear with a literal coefficient. After `show` unfolds the defs definitionally, omega closes it. Additivity is core Nat.mul_add.
- Lean blueprint `thabit_temporal_hours` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. Let D be qaws al-nahar in time-degrees, D <= 360, and qaws al-layl = 360 - D. Each temporal hour is nisf suds of its arc. (i) A day-hour plus a night-hour equal two equal hours: D/12 + (360-D)/12 = 30, cross-multiplied as D + (360-D) = 12*30. (ii) The day-hour equals the 15-degree equal hour iff the night-hour does. (iii) This holds at D = 180, i.e. day arc equal to night arc.

```lean
/-! Thabit ibn Qurra, Tashil al-Majisti: al-sa'at al-zamaniyya.
    azman sa'at al-nahar = nisf suds qaws al-nahar; azman sa'at al-layl = nisf suds qaws al-layl;
    qaws al-layl = ma yabqa li-tamam al-da'ira. Rationals a/12 = 15 encoded as a * 1 = 15 * 12. -/

def nightArc (D : Nat) : Nat := 360 - D

theorem equinox_instance : 180 * 1 = 15 * 12 ∧ nightArc 180 * 1 = 15 * 12 := ⟨rfl, rfl⟩

theorem thabit_temporal_hours (D : Nat) (h : D ≤ 360) :
    D + nightArc D = 12 * 30 ∧ (D * 1 = 15 * 12 ↔ nightArc D * 1 = 15 * 12) := by
  unfold nightArc
  constructor
  · omega
  · constructor
    · intro hx
      omega
    · intro hx
      omega
```
  Strategy: Unfold nightArc to 360 - D. With the hypothesis D ≤ 360, truncated subtraction is exact, so both goals are linear arithmetic over Nat with literal coefficients and omega discharges them. The historical equinox instance is closed by rfl on literals.

### pal-tashil-0002: Thabit ibn Qurra, *Tashil al-Majisti*

- **Fidelity:** faithful. The quote 'ذكر أنه وجده ٢٣ جزءا و ٥١ دقيقة' appears verbatim, and the extraction reads it correctly as 23 juz' 51 daqiqa = 23;51°. The extraction also correctly gives the re-tested value 'in our time' (امتحن في دهرنا) as 23;33°. 'Jumlat al-mayl' means the total (maximum) obliquity, i.e. the greatest solar declination. Arabic-Indic digits are clean, there is no abjad and no radius-60 issue. Digit grounding is SOME only because the conversion base 60 is not written in the passage; that is expected. The passage also contains parameters the extraction omitted: the Moon's greatest latitude is 5 parts; planetary latitudes never exceed 8 degrees; the fixed stars (precession) move 1 degree per 100 years per Ptolemy; Saturn goes round in about 30 years, Jupiter about 12, Mars about 2, and the Sun, Venus and Mercury in 1 year (Venus and Mercury sharing the Sun's mean longitude through their epicycle centres); the Moon goes round in 27 days and a fraction. It also explains baraksis (parallaxis, ikhtilaf al-manzar), the eclipse conditions and retrogradation via the falak al-tadwir. Note that Ptolemy's actual value (Almagest I.12) is 23;51,20, from 2ε = 11/83 of the circle; the passage gives only 23;51. That refinement is context, not passage content.
- **Own terms (Stage A):** Jumlat al-mayl, the whole inclination of falak al-buruj to the equator, was reported by Batlamiyus as 23 ajza' and 51 daqa'iq. When it was examined (umtuhina) in Thabit's own era it was found to be 23 ajza' and 33 daqa'iq, which is 18 daqa'iq less. In the same summary:
- the greatest 'ard of the Moon is 5 ajza';
- the 'urud of the planets vary but never exceed 8 daraj;
- in al-masir al-mustawi the fixed stars move 1 daraja every 100 years;
- Zuhal goes round the falak in about 30 years, al-Mushtari in about 12 and al-Mirrikh in about 2;
- al-Shams, al-Zuhara and 'Utarid each go round in 1 year, and the centre of the falak al-tadwir of the two inferior planets is always with the Sun to the degree and minute;
- al-Qamar goes round in 27 days and a fraction.
- **Historical context:** The Tashil al-Majisti is a pedagogical summary of the Almagest by Thabit ibn Qurra (d. 901, Baghdad). It sets Ptolemy's parameters beside those of the Ma'muni observation programme of the 820s-830s; the value 23;33 is the obliquity of the Mumtahan zij, against Ptolemy's 23;51,20 inherited from Eratosthenes and Hipparchus. The correction is the founding instance of the Arabic astronomers' revision of Ptolemaic parameters, continued by al-Battani (23;35) and later observers.
- **Modern exact operator (Stage B):** Obliquity ε is the angle between the equatorial and ecliptic planes. It equals the Sun's maximum declination: δ(λ) = arcsin(sin ε sin λ), with δ_max = ε at λ = 90°. Ptolemy measured it as half the difference of the solstitial noon altitudes, 2ε = h_summer − h_winter.

The passage's datum is the sexagesimal map (d, m) ↦ d + m/60:
- 23;51 = 477/20 degrees;
- 23;33 = 471/20 degrees;
- the revision is 3/10 degree = 18'.

Modern secular theory (IAU/Laskar polynomial) gives ε ≈ 23°35.5' for c. 830 CE and ≈ 23°41' for c. 140 CE. So the Ma'muni 23;33 is about 2.5' low, and Ptolemy's value about 10' high.

The other data are mean-motion rates, rate = 360°/period: precession 1°/100 yr gives a period of 36000 yr; Saturn 12°/yr, Jupiter 30°/yr, Mars 180°/yr, Sun 360°/yr.
- **Novelty:** N0. Both obliquity values (Ptolemaic 23;51 and Ma'muni 23;33) and their transmission through Thabit are standard and well documented, e.g. in Morelon's edition of Thabit's astronomical works and the histories of the Mumtahan zij. The value here is a faithful, machine-checked record of a historical parameter revision, not a new result.
- **Exact-Q script spec:** Use fractions.Fraction and int only; on any failure, raise a ValueError with a message.
1. Define dm(d, m) = Fraction(d) + Fraction(m, 60).
2. Check dm(23, 51) == Fraction(477, 20) (the local claim).
3. Check dm(23, 33) == Fraction(471, 20).
4. Check dm(23, 51) − dm(23, 33) == Fraction(3, 10), and that (dm(23, 51) − dm(23, 33)) * 60 == 18 minutes.
5. Mean motions: Fraction(360, 30) == 12, Fraction(360, 12) == 30, Fraction(360, 2) == 180, Fraction(1, 100) * 36000 == 360.
6. Optional context check (not passage content), Ptolemy's 11/83 rule: e = Fraction(360 * 11, 2 * 83) = Fraction(1980, 83). Check dm(23, 51) + Fraction(19, 3600) < e < dm(23, 51) + Fraction(20, 3600). By cross-multiplication: 85879*83 = 7127957 < 7128000 = 1980*3600 < 7128040 = 85880*83.
7. Print the verdict TRUE only if all checks pass.
- **Exact-Q diagnosis:** The local verdict is TRUE (477/20 on both sides, zero width) and the quote is verbatim; no error to diagnose. The check is arithmetically trivial. The substantive content is the pair 23;51 / 23;33 and their 18' difference, which the expanded script adds. The SOME digit grounding comes only from the implicit base 60.
- Bridge `astra:findings_astra_b50_bayt_zij_krawczyk_dec12 (Exact zij certification and synthetic copy errors)`: **FALSE_FRIEND**. Shared words only ('degrees', 'found', 'total'). That node certifies tabulated zij functions and copy errors. This passage states a single obliquity parameter and no table or declination function, so no statement transports verbatim. Only the sexagesimal integer encoding is shared infrastructure.
- Bridge `astra:findings_astra_b63_pointcharges_maxwell_n4_global_dec13 (Four positive charges, exactly eleven equilibria)`: **FALSE_FRIEND**. Electrostatic equilibrium counting; it shares only the generic words 'parameter' and 'found'.
- Bridge `astra:findings_astra_lz1_math0_general_q_dec13 (General-order incidence and matroid certificates)`: **FALSE_FRIEND**. Combinatorial incidence/matroid certificates; there is no operator in common with an obliquity value.
- Bridge `astra:findings_astra_b20_math0_openai_tensor_abc_dec12 (Exponential systems, MZVs, cut rank, jets)`: **FALSE_FRIEND**. Unrelated pure-mathematics operators; it shares only 'numerical' and 'found'.
- Bridge `astra:findings_astra_w7l_robotics_inverse_kinematics_certs_dec11 (Exact manipulator kinematics verification)`: **FALSE_FRIEND**. Robot inverse kinematics; it shares only 'numerical' and 'value', with no celestial-sphere or sexagesimal operator.
- Bridge `astra:findings_astra_w7g_signal_filter_ztransform_certs_dec11 (Signal filter certificates)`: **FALSE_FRIEND**. Z-transform filter certificates; the only shared word is 'found'.
- Lean blueprint `thabit_obliquity_revision` → `Foundation-0/bayt-al-hikma`. Local check: **COMPILES_WITH_AXIOMS**. In daqa'iq (units of 60^-1 degree): Ptolemy's jumlat al-mayl 23;51 is 1431, and the value examined in Thabit's time, 23;33, is 1413. The revision is a decrease of exactly 18 minutes, and 23;51 = 477/20 by cross-multiplication. A general lemma gives the minute difference for any common degree.

```lean
def sexaDM (d m : Nat) : Nat := d * 60 + m

theorem sexaDM_sub_same_degree (d m1 m2 : Nat) (h : m2 ≤ m1) :
    sexaDM d m1 - sexaDM d m2 = m1 - m2 := by
  unfold sexaDM
  omega

theorem sexaDM_lt_same_degree (d m1 m2 : Nat) (h : m2 < m1) :
    sexaDM d m2 < sexaDM d m1 := by
  unfold sexaDM
  omega

theorem thabit_obliquity_revision :
    sexaDM 23 51 = 1431 ∧ sexaDM 23 33 = 1413 ∧
    sexaDM 23 51 - sexaDM 23 33 = 18 ∧
    sexaDM 23 33 < sexaDM 23 51 ∧
    sexaDM 23 51 * 20 = 477 * 60 ∧
    sexaDM 23 33 * 20 = 471 * 60 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · exact sexaDM_sub_same_degree 23 51 33 (by decide)
  · exact sexaDM_lt_same_degree 23 51 33 (by decide)
```
  Strategy: Unfold the sexagesimal map to the linear expression d*60+m and close the general lemmas with omega (multiplication by a literal is linear). Instantiate them at the historical values, and check the literal equalities, including the cross-multiplied rational identity 1431/60 = 477/20, by rfl. No axioms are used.
- Lean blueprint `tashil_mean_motion_rates` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Al-masir al-mustawi in units of 1/100 degree per year, as 36000 / period. The fixed stars (1 daraja per 100 years, period 36000 years) move 1. Saturn (30 yr) moves 1200, Jupiter (12 yr) 3000, Mars (2 yr) 18000, and Sun/Venus/Mercury (1 yr) 36000. Every period divides a full circle exactly, and the speeds are strictly ordered.

```lean
def fullCircleCenti : Nat := 36000

def rateCenti (periodYears : Nat) : Nat := fullCircleCenti / periodYears

theorem rate_mul_period (p r : Nat) (h : p * r = 36000) :
    p * r = fullCircleCenti := by
  unfold fullCircleCenti
  exact h

theorem tashil_mean_motion_rates :
    rateCenti 36000 = 1 ∧ rateCenti 30 = 1200 ∧ rateCenti 12 = 3000 ∧
    rateCenti 2 = 18000 ∧ rateCenti 1 = 36000 ∧
    36000 * 1 = fullCircleCenti ∧ 30 * 1200 = fullCircleCenti ∧
    12 * 3000 = fullCircleCenti ∧ 2 * 18000 = fullCircleCenti ∧
    1 < 1200 ∧ 1200 < 3000 ∧ 3000 < 18000 ∧ 18000 < 36000 := by
  decide
```
  Strategy: All quantities are small Nat literals. Nat division and multiplication reduce in the kernel, so a single `decide` closes the conjunction. The helper rate_mul_period records the exactness relation p*r = 36000 in parameterized form. There is no native_decide and no axioms.

### qanun-0386: al-Biruni, *al-Qanun al-Mas'udi*

- **Fidelity:** partially_faithful. The claim quote is verbatim and correctly read: 'wa-l-sayf ithnatayn wa-tis'in yawman wa-nisf yawm' gives summer = 92 1/2 days. The companion spring figure 'arba'a wa-tis'in yawman wa-nisf' (94 1/2) is also correct. The OCR has 'wa-tasf' for 'wa-nisf'. These are Hipparchus' durations as used by Ptolemy (Almagest III.4).

The stage-1 own-terms statement inverts the argument. It says al-Biruni 'reports Ptolemy's finding that the sun's apogee moves'. The passage says the opposite: because Ptolemy's apogee agreed with Hipparchus' value, Ptolemy concluded that the solar awj does not move ('ikhtisas awj al-shams bi-'adam al-haraka'). Al-Biruni rejects such taqlid as not acceptable in this craft and proposes to re-test it with his own mean motions and equinoctial ascensions. The chapter title is 'al-bab al-sabi' fi anna awj al-shams mutaharrik'.

The statement 'sum exceeds half the year, so the centre lies in arc ABG' belongs to the preceding chapter's computation with al-Biruni's own data (first half of the chunk), not to Ptolemy's figures. That half contains sexagesimal data the extraction ignored:
- mean motion in the corrected spring = 93;8,7,33 and in the corrected summer = 91;10,10,22;
- excess over a half revolution = 4;18,17,55 (twice arc AH);
- first side = sine of half the excess = 2;15,12,44;
- second side = sine of arc DB, OCR-damaged ('،،،،مه،كد', plausibly 1;1,45,24);
- distance between centres = 2;28,38,33;
- greatest equation = 2;21,59,21;
- angle about 65 degrees.
All of these use the radius-60 convention (jayb).
- **Own terms (Stage A):** Ptolemy found the duration of al-rabi' to be 94 1/2 days and of al-sayf 92 1/2 days, as Hipparchus had. Because the awj he derived agreed with that of Hipparchus, he held the awj of the sun to be immobile. Al-Biruni (Qanun VI.7) refuses taqlid and re-derives the awj with his own data.

On the falak al-shams ABGD, eccentric (kharij al-markaz) to the centre of the world T, the mean motion in the corrected spring is 93;8,7,33 degrees and in the corrected summer 91;10,10,22 degrees. Their sum exceeds half the dawr by 4;18,17,55. This shows the centre lies in segment ABG; the excess of spring over summer places it in ADB.

The first side HZ equals the jayb of half the excess (2;15,12,44, radius 60). The second side ZT equals the jayb of the remaining arc DB. The line on which both sides are 'qawi' (the hypotenuse), ma bayn al-markazayn, is 2;28,38,33. This is the jayb of the greatest equation (al-ta'dil al-a'zam), whose arc is 2;21,59,21. The diameter through both centres ends at the awj and the hadid, and the direction of the awj follows from the nisba of the jayb of the angles in triangle HTZ (about 65 degrees).
- **Historical context:** This is Hipparchus' seasonal method for the solar eccentric, transmitted through Almagest III.4 (e = 2;30 of 60, awj at Gemini 5;30, held fixed). Ninth-century observers (the Mumtahan astronomers, Thabit ibn Qurra, al-Battani) had already found an awj different from Ptolemy's. Al-Biruni here argues, with re-measured seasons and his own obliquity, that the solar apogee is movable (al-awj mutaharrik).
- **Modern exact operator (Stage B):** Solar eccentric of radius R = 60 with uniform angular motion. Let alpha and beta be the mean-motion arcs swept in spring and summer.

The eccentricity vector components are:
- e_x = R sin((alpha + beta - 180)/2), from the chord symmetry about the equinoctial line;
- e_y = R sin((alpha - beta)/2), since arc DB = alpha - 90 - (alpha + beta - 180)/2.

Then e = sqrt(e_x^2 + e_y^2), the greatest equation is q_max = arcsin(e/R), and the apogee direction satisfies tan(theta) = e_x/e_y, measured from the equinoctial axis.

With al-Biruni's values:
- (alpha + beta) - 180 = 4;18,17,55 exactly;
- alpha - beta = 1;57,57,11 exactly;
- e_x ~ 2;15,12;
- e_y ~ 1;1,45;
- e ~ 2;28,38;
- q_max ~ 2;21,59;
- theta ~ 65 degrees.

The quoted claim itself is just a rational datum: 92 + 1/2 = 185/2. With Hipparchus' figures, spring + summer = 187 days > 365 1/4 / 2 = 182 5/8 days, an excess of 35/8 days.
- **Novelty:** N0. The quoted datum (summer = 92 1/2 days) is the standard Hipparchan/Ptolemaic season length, and the operator is the textbook seasonal determination of the solar eccentric. The formalization is a faithful, sourced check, not a new result.

Al-Biruni's own sexagesimal mean-motion data are a distinctive datum that could justify an N1 object, but only after the damaged digits are verified against a critical edition. The exact identity 93;8,7,33 + 91;10,10,22 = 180 + 4;18,17,55 is recorded below as a candidate.
- **Exact-Q script spec:** Use Fraction and int only; report results by printing each check as PASS/FAIL (no bare asserts).

(1) Quoted claim: summer = Fraction(92) + Fraction(1,2); check summer == Fraction(185,2).

(2) Hipparchan seasons: spring = Fraction(189,2); year = Fraction(1461,4). Check:
- spring > summer;
- spring + summer - year/2 == Fraction(35,8).

(3) Al-Biruni's data: define sx(d,m,s,t) = Fraction(d) + Fraction(m,60) + Fraction(s,3600) + Fraction(t,216000). Check:
- sx(93,8,7,33) + sx(91,10,10,22) - 180 == sx(4,18,17,55);
- sx(93,8,7,33) - sx(91,10,10,22) == sx(1,57,57,11).

(4) Optional rigorous enclosure:
- bound pi between Fraction(333,106) and Fraction(355,113);
- bound sin x between Taylor partial sums x - x^3/6 and x - x^3/6 + x^5/120 for rational x (in radians);
- check 60·sin(sx(2,9,8,57)+Fraction(1,7200) degrees) lies within 1e-3 of 2;15,12,44;
- check 60·sin(sx(0,58,58,35)+Fraction(1,7200) degrees) is about 1;1,45.

(5) Report the Pythagorean residual (2;15,12,44)^2 + (1;1,45,24)^2 - (2;28,38,33)^2 in units of 60^-6. It is about 2.1e7, so the hypotenuse would be about 0;0,0,20 larger; flag this as unresolved given the damaged reading of the second side.
- **Exact-Q diagnosis:** The local verdict TRUE is correct but tautological: 92+1/2 == 92.5 only re-encodes the reading.

Digit grounding is NONE because the numerals are spelled out in words (ithnatayn wa-tis'in ... wa-nisf), not written as abjad or Indian digits; this is not an error. The quote is verbatim.

The substantive checkable content is the abjad sexagesimal data in the first half of the chunk, which the extraction missed. The identity 93;8,7,33 + 91;10,10,22 = 180;0,0,0 + 4;18,17,55 holds exactly in units of 60^-3: 20117253 + 19692622 = 38880000 + 929875. The second side's digits are OCR-damaged and should not be asserted.
- Bridge `astra:findings_astra_b51_funi_floors_vault_dec12 (Exact vault envelope)`: **FALSE_FRIEND**. Shared words only ('measured', 'exceeds', 'point'); structural vault envelopes have nothing to do with a solar eccentric or season lengths.
- Bridge `astra:findings_astra_b40_krawczyk_optifab_dec12 (Exact mirror assemblies and two-reflection paths)`: **FALSE_FRIEND**. 'spring' here means the season al-rabi', not an elastic element or a reflection path; there is no common operator.
- Bridge `astra:findings_astra_w13q_photovoltaic_shockley_queisser_pn_certs_dec12`: **FALSE_FRIEND**. 'half' and 'point' are lexical coincidences; p-n junction certificates share no operator with seasonal arcs.
- Bridge `repo:Foundation-0/point-charges`: **FALSE_FRIEND**. 'point' (nuqta of the ecliptic) versus electrostatic point charges; there is no transferable statement.
- Bridge `track:track-s21h-point-charges-lean-compiler`: **FALSE_FRIEND**. This is a Lean certificate compiler track for point-charges; it shares only the word 'point'.
- Bridge `astra:findings_astra_b38_tangential_fibral_rigidity_dec12`: **FALSE_FRIEND**. 'orbit' (an extraction word, not in the passage) versus Bloch stability of a CFRP bridge; there is no common operator.
- Lean blueprint `qanun_vi7_seasons` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Hipparchan/Ptolemaic season lengths quoted by al-Biruni (Qanun VI.7): summer = 92 1/2 days (185 half-days), spring = 94 1/2 days exceeds summer, and spring + summer exceeds half of 365 1/4 days by exactly 35/8 days (cross-multiplied in eighths of a day).

```lean
/-- Season lengths in half-days; year in quarter-days (so half-year in eighths of a day is the same integer). -/
def springHalfDays : Nat := 2 * 94 + 1
def summerHalfDays : Nat := 2 * 92 + 1
def yearQuarterDays : Nat := 4 * 365 + 1

theorem qanun_vi7_seasons :
    summerHalfDays = 185 ∧ springHalfDays > summerHalfDays ∧
    4 * (springHalfDays + summerHalfDays) = yearQuarterDays + 35 := by
  decide
```
  Strategy: Small closed Nat arithmetic (1496 = 1461 + 35, 189 > 185) decided by the kernel via `decide`; no axioms.
- Lean blueprint `qanun_vi6_mean_motion_excess` → `Foundation-0/bayt-al-hikma`. Local check: **PASS_NO_AXIOMS**. Al-Biruni's corrected mean motions: spring 93;8,7,33 plus summer 91;10,10,22 equals a half revolution plus the excess 4;18,17,55 (twice arc AH), and spring minus summer equals 1;57,57,11 (twice arc DB), all in units of 60^-3 degree.

```lean
/-- Sexagesimal degrees d;m,s,t encoded as an integer in units of 60^-3. -/
def sx3 (d m s t : Nat) : Nat := d * 216000 + m * 3600 + s * 60 + t

theorem qanun_vi6_mean_motion_excess :
    sx3 93 8 7 33 + sx3 91 10 10 22 = sx3 180 0 0 0 + sx3 4 18 17 55 ∧
    sx3 93 8 7 33 = sx3 91 10 10 22 + sx3 1 57 57 11 := by
  decide
```
  Strategy: Unfold the linear encoding to concrete naturals (20117253 + 19692622 = 38880000 + 929875; 20117253 = 19692622 + 424631) and close with kernel `decide` on Nat equality (GMP-accelerated); axiom-free.

## Top 5 pure-Init Lean 4 targets (frontier cross-ranking)

1. **biruni_degree_56_2_3_miles** (qanun-0202 → `Foundation-0/bayt-al-hikma`, N1). Verbatim primary-source datum (al-Qanun al-Mas'udi): the Ma'munic degree of 56 2/3 mil with the stated unit chain (1 mil = 4000 dhira', 1 dhira' = 24 isba'). Locally verified exactly. Own terms: miqdar al-daraja min al-dhi bi-l-kull on the earth is 56 2/3 mil, so 360 degrees give 20400 mil. Operator: circumference = 360 x degree length, here an exact integer unit chain: 20400 mil, 1,958,400,000 isba'. One degree is 5,440,000 isba', whose numerator 16,320,000 is stored over 3. No modern km conversion is imported. N1 because a machine-checked Ma'munic unit chain is a new verified object, although the value itself is well documented.

```lean
namespace BaytAlHikma.Biruni

/-- isba' (fingers) per dhira' (cubit), as stated -/
def fingersPerCubit : Nat := 24
/-- dhira' per mil, as stated -/
def cubitsPerMile : Nat := 4000
/-- one degree of a great circle = 56 2/3 mil, stored in thirds of a mil -/
def degreeThirds : Nat := 56 * 3 + 2
/-- circumference in thirds of a mil for a degree length d (in thirds) -/
def circumThirds (d : Nat) : Nat := 360 * d

theorem biruni_degree_56_2_3_miles :
    degreeThirds = 170 ∧
    circumThirds degreeThirds = 20400 * 3 ∧
    degreeThirds * cubitsPerMile * fingersPerCubit = 5440000 * 3 ∧
    20400 * cubitsPerMile * fingersPerCubit = 1958400000 := by decide

end BaytAlHikma.Biruni

```

2. **battani_year_shorter** (gas6-0018 → `Foundation-0/bayt-al-hikma`, N1). The comparison is verbatim and exactly true. Al-Battani's sana shamsiyya of 365 d 5 h 46 min 24 s is 365;14,26 days. Ptolemy's (Hipparchan) year of 365 d 5 h 55 min 12 s is 365;14,48 days. FIDELITY CORRECTION: the first-pass bare_operator gives the difference as 9 min 12 s, which is an extraction error. The true difference is 0;0,22 day = 528 s = 8 min 48 s, and the theorem certifies this. Caveat: the source is Sezgin's secondary account, but both values match the Zij and the Almagest. N1 because it adds an exact certificate tying the sexagesimal-day form to the h:m:s form for a distinctive Islamic parameter.

```lean
namespace BaytAlHikma.Battani

/-- day-fraction 0;m,s of a day in units of 0;0,1 day (= 24 seconds) -/
def frac (m s : Nat) : Nat := m * 60 + s
def toSeconds (u : Nat) : Nat := u * 24
def hms (h m s : Nat) : Nat := h * 3600 + m * 60 + s

theorem battani_year_shorter :
    toSeconds (frac 14 26) = hms 5 46 24 ∧
    toSeconds (frac 14 48) = hms 5 55 12 ∧
    frac 14 26 < frac 14 48 ∧
    frac 14 48 - frac 14 26 = 22 ∧
    hms 5 55 12 - hms 5 46 24 = hms 0 8 48 := by decide

end BaytAlHikma.Battani

```

3. **tashil_obliquity_23_51_vs_23_33** (pal-tashil-0002 → `Foundation-0/bayt-al-hikma`, N1). Verbatim parameter from Thabit's Tashil al-Majisti: Ptolemy's mayl kulli of 23;51 against the re-measured 23;33 of the Ma'mun-era observers. The difference of 0;18 is an exact sexagesimal datum documenting the Abbasid revision of a Ptolemaic constant. Caveat: Ptolemy's full value is 23;51,20, which the passage rounds to minutes. The 23;33 is taken from the dossier's bare_operator; its verbatim presence should be confirmed against the Arabic. If it is absent, keep only the 23;51 conjunct. N1 for the Ma'munic datum.

```lean
namespace BaytAlHikma.Thabit

/-- degrees;minutes of arc as an integer count of arc-minutes -/
def arcmin (d m : Nat) : Nat := d * 60 + m

theorem tashil_obliquity_23_51_vs_23_33 :
    arcmin 23 51 = 1431 ∧
    arcmin 23 33 = 1413 ∧
    arcmin 23 33 < arcmin 23 51 ∧
    arcmin 23 51 - arcmin 23 33 = 18 := by decide

end BaytAlHikma.Thabit

```

4. **jupiter_eccentricity_60_to_2_45** (pal-iqtisas-0008 → `Foundation-0/bayt-al-hikma`, N0). Faithful and verbatim for Jupiter (Hal aflak al-Mushtari). Nisf qutr al-kharij al-markaz relates to the bu'd bayna al-markazayn as 60 : (2 + 1/2 + 1/4) = 60 : 2;45, i.e. 240 : 11. The inclination is 1;30 against a right angle of 90, i.e. 1/60. Both match Ptolemy's Jupiter parameters (e = 2;45, i = 1;30). The theorem certifies the conversion from unit fractions to sexagesimal and the ratios exactly. N0: standard, well-tabulated Ptolemaic parameters.

```lean
namespace BaytAlHikma.Iqtisas

/-- nisba a:b = c:d by cross-multiplication -/
abbrev ratEq (a b c d : Nat) : Prop := a * d = c * b

theorem jupiter_eccentricity_60_to_2_45 :
    2 * 4 + 2 + 1 = 11 ∧
    2 * 60 + 45 = 165 ∧
    ratEq 165 60 11 4 ∧
    60 * 4 = 240 ∧
    1 * 60 + 30 = 90 ∧
    ratEq 90 60 3 2 ∧
    ratEq 90 (60 * 90) 1 60 := by decide

end BaytAlHikma.Iqtisas

```

5. **triple_is_octave_with_fifth** (nicomachus-0004 → `Foundation-0/bayt-al-hikma`, N0). Verbatim and exact (Thabit's translation of Nicomachus). The nisba thalathat ad'af (3:1) is composed of al-dhi bi-l-kull (2:1) and al-dhi bi-l-khams (3:2). Al-dhi bi-l-arba' (4:3) composed with the fifth gives the octave. Operator: composition of intervals is multiplication of ratios. The Pythagorean comma is deliberately not included because the passage does not state it. N0: entirely standard, valuable only as a sourced, faithful formalization.

```lean
namespace BaytAlHikma.Nicomachus

/-- nisba a:b = c:d by cross-multiplication -/
abbrev ratEq (a b c d : Nat) : Prop := a * d = c * b
/-- composition (ta'lif) of two ratios multiplies their terms -/
def comp (p q : Nat × Nat) : Nat × Nat := (p.1 * q.1, p.2 * q.2)

theorem triple_is_octave_with_fifth :
    ratEq (comp (2, 1) (3, 2)).1 (comp (2, 1) (3, 2)).2 3 1 ∧
    ratEq (comp (4, 3) (3, 2)).1 (comp (4, 3) (3, 2)).2 2 1 := by decide

end BaytAlHikma.Nicomachus

```

Pruned / false friends: Scope note: no Arabic passage text was supplied in this batch, so fidelity rests on the VERBATIM flags and on internal consistency. No interposition matches were listed. Pre-emptively, lexical hits on 'balance'/'mizan' for hind-0067 or 'mirror'/'lattice' would be FALSE_FRIEND; no TRUE_EXACT_OPERATOR_TRANSFER is claimed. Pruned as vacuous: battani-0045 (60 = 60), hind-0178 (262 = 262; the Indian orbit-measure model is not encoded by the check), pal-tashil-0000 (15 = 360/24; true but trivial). Pruned as having no claim: mafatih-0062. Its string-division reading (stop at 1/4 for the fourth, 1/3 for the fifth, 1/9 for the tone) is plausible, but nothing was verified. Pruned as misfiled: hind-0067 (mithqal = 5 5/7 masha = 40/7) is metrology, not statics; the 'statics_lever_balance' family is a false friend. Pruned as unfaithful or secondary: gas6-0013, where 111.815 km is Sezgin's modern conversion and the 402534 is OCR damage. 360 x 111.815 = 40253.4 exactly, but this is a modern km figure, not a historical claim. Pruned with corrections: battani-0079, where the first-pass says 'approx' but 5 1/6 = 5;10 exactly. Its 'Earth radius 1 part' framing is muddled, and the value differs from Ptolemy's lunar 5;15, so the passage needs re-reading. Held back: pal-iqtisas-0004 (60 : 6;20 = 180 : 19 is exact). However, 6;20 matches no standard Ptolemaic epicycle radius, so the planet must be identified first; a 6;30 versus 6;20 scribal variant is possible. Runner-up: qanun-0386, where spring 94 1/2 + summer 92 1/2 = 187 > 365 1/4 / 2 = 182 5/8 is Hipparchus's solar-apogee datum. It is N0, and only the summer value is verbatim-checked.

Programme notes: All five files are pure Init with no imports, proved only by `decide` on small closed Nat goals. Every theorem uses `decide` on a closed decidable Nat goal, so `#print axioms` is expected to report no axioms; run the CI check to confirm. omega and simp were deliberately avoided because they may pull in propext, and Nat.mul_assoc-based parametric lemmas were avoided for the same reason. Exact-Q script spec, Fraction and int only: assert by explicit comparison and raise on failure. The checks are: Fraction(170,3)*360 == 20400; Fraction(866-0,1)*24 == 20784 and 888*24 - 866*24 == 528; 23*60+51 - (23*60+33) == 18; Fraction(11,4) == Fraction(165,60); Fraction(2)*Fraction(3,2) == 3 and Fraction(4,3)*Fraction(3,2) == 2. Diagnostics: gas6-0018 has the first-pass difference wrong (9:12 instead of the correct 8:48). battani-0079 has a spurious tolerance on an exact equality. gas6-0013 rests on modern-unit OCR. Suggested next pass: confirm 23;33 verbatim in pal-tashil-0002, identify the planet in pal-iqtisas-0004, and add qanun-0386 as a seasonal-arc certificate toward a Hipparchan eccentricity derivation. That derivation needs jayb (sine) enclosures and belongs in a later file.

## Stage 4: local Lean 4 v4.36.0 check ($0)

A static gate runs before compilation. It rejects any `import`, `sorry`, `axiom`, `native_decide`, `#eval`, `IO`, `unsafe`, and any macro or elaborator code. Each file that passes is compiled with the v4.36.0 toolchain, and `#print axioms <main theorem>` is appended to it. PASS_NO_AXIOMS means the file compiled and Lean reported "does not depend on any axioms".

| chunk | theorem | repo | status | s | file |
|---|---|---|---|---|---|
| nicomachus-0004 | `BaytAlHikma.Nicomachus.consonance_compounds` | Foundation-0/bayt-al-hikma | NO_MAIN_THEOREM | - | `lean_blueprints/nicomachus_0004_0.lean` |
| nicomachus-0004 | `BaytAlHikma.Nicomachus.superparticular_telescope` | Foundation-0/bayt-al-hikma | NO_MAIN_THEOREM | - | `lean_blueprints/nicomachus_0004_1.lean` |
| battani-0079 | `battani_lunar_limits` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/battani_0079_0.lean` |
| battani-0079 | `battani_minute_per_degree` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/battani_0079_1.lean` |
| battani-0079 | `battani_root_quadrature` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/battani_0079_2.lean` |
| gas6-0013 | `mamun_degree_circumference` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/gas6_0013_0.lean` |
| gas6-0013 | `mamun_vs_modern_error` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/gas6_0013_1.lean` |
| gas6-0018 | `battani_year_lt_ptolemy_year` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/gas6_0018_0.lean` |
| gas6-0018 | `year_lengths_sexagesimal` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/gas6_0018_1.lean` |
| gas6-0018 | `battani_closer_to_modern` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/gas6_0018_2.lean` |
| pal-iqtisas-0004 | `iqtisas_lunar_radius_ratio` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_iqtisas_0004_0.lean` |
| pal-iqtisas-0004 | `iqtisas_mean_motion_brackets` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_iqtisas_0004_1.lean` |
| pal-iqtisas-0004 | `iqtisas_epicycle_rescaling_bracket` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_iqtisas_0004_2.lean` |
| qanun-0202 | `mamun_degree_circumference` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/qanun_0202_0.lean` |
| qanun-0202 | `biruni_dip_near_mamun` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/qanun_0202_1.lean` |
| qanun-0202 | `dip_radius_relation` | aska-physical | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/qanun_0202_2.lean` |
| mafatih-0062 | `khwarizmi_ud_324` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/mafatih_0062_0.lean` |
| mafatih-0062 | `mafatih_tanini_genus` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/mafatih_0062_1.lean` |
| battani-0045 | `battani_solar_epicycle_radius` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/battani_0045_0.lean` |
| battani-0045 | `epicycle_eccentric_equivalence` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/battani_0045_1.lean` |
| battani-0045 | `battani_tan30_bounds` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/battani_0045_2.lean` |
| hind-0067 | `biruni_mithqal_eq_five_five_sevenths_masha` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0067_0.lean` |
| hind-0067 | `biruni_dirshakam_mithqal_ratio` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0067_1.lean` |
| hind-0067 | `biruni_indian_weight_chains` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0067_2.lean` |
| hind-0178 | `balabhadra_moon_orbit` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0178_0.lean` |
| hind-0178 | `pulisa_radius_rounds_to_3438` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0178_1.lean` |
| hind-0178 | `equal_speed_ratio_saturn_moon` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/hind_0178_2.lean` |
| pal-iqtisas-0008 | `iqtisas_jupiter_parameters` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_iqtisas_0008_0.lean` |
| pal-iqtisas-0008 | `iqtisas_jupiter_period` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_iqtisas_0008_1.lean` |
| pal-tashil-0000 | `thabit_equinoctial_hour` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/pal_tashil_0000_0.lean` |
| pal-tashil-0000 | `thabit_temporal_hours` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/pal_tashil_0000_1.lean` |
| pal-tashil-0002 | `thabit_obliquity_revision` | Foundation-0/bayt-al-hikma | COMPILES_WITH_AXIOMS | 0 | `lean_blueprints/pal_tashil_0002_0.lean` |
| pal-tashil-0002 | `tashil_mean_motion_rates` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/pal_tashil_0002_1.lean` |
| qanun-0386 | `qanun_vi7_seasons` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/qanun_0386_0.lean` |
| qanun-0386 | `qanun_vi6_mean_motion_excess` | Foundation-0/bayt-al-hikma | PASS_NO_AXIOMS | 0 | `lean_blueprints/qanun_0386_1.lean` |

## Spend ledger

| stage | model | batch | ok/total | input | cache write | cache read | output | USD |
|---|---|---|---|---|---|---|---|---|
| stage1 | claude-haiku-5-5 | `msgbatch_01V7hUPbhuHvQjPzby2Q9S8w` | 240/240 | 436722 | 4894 | 1169666 | 199852 | 0.077953 |
| stage3 | claude-opus-5-5 | `msgbatch_01Tk6E5C3YSevxhveWb35oBR` | 15/15 | 50997 | 5822 | 40911 | 142817 | 1.548810 |

Total: 1.626763 USD, using exact Fraction accounting with the 50% batch discount applied (cache write at 1.25x, cache read at the per-model multiplier). Cap: 10.00 USD.

## Caveats

- A TRUE exact-Q verdict verifies the arithmetic of the claim as encoded. Agreement with the source is shown by the verbatim-quote and digit-grounding columns, and was audited by Stage 3 for the frontier set only.
- Interposition is lexical. A bridge is real only if Stage 3 rules TRUE_EXACT_OPERATOR_TRANSFER.
- The Lean blueprints are frontier-model proposals. Only those marked PASS_NO_AXIOMS were machine-checked here, and none has been merged into a repository.
