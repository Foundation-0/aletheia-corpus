# Bayt al-Hikma Mass Historical Mathematics Archaeology -- Pilot 1 Report

Generated 2026-12-16 05:17 UTC by `bayt_batch_archaeology.py` (API Instrument #2). Non-chat, Message Batches only. H4 scope: historical mathematics, astronomy, optics.

## Summary

- Models (live discovery): fast tier `claude-haiku-5-5`, frontier `claude-opus-5-5`; Batches endpoint verified.
- Chunks scanned: 120 from 26 sources; parsed 120.
- Concrete operators extracted: 100; survivors (priority >= 3): 68; interposed: 25; frontier-audited: 10.
- Exact-Q verdicts over all parsed chunks: {"FALSE": 2, "NO_CLAIM": 86, "PARSE_ERROR": 1, "TRUE": 28, "UNDECIDED": 3}. TRUE on concrete operators: 28.
- Bridge verdicts (frontier, strict Law 5): TRUE 1, FALSE_FRIEND 65, UNDETERMINED 16.
- Negative controls (catalog records) correctly rejected: yes (2).
- Spend: 0.884001 USD of 10.00 cap; net prompt-cache savings 0.045999 USD. Batches: `msgbatch_01TVLCPCzbaUxjCg7D5mRDnR`, `msgbatch_01K7qvwvvWpD1kn9gLEucCQ4`.

## Operator families (concrete operators)

| family | n |
|---|---|
| spherical_trigonometry | 26 |
| astronomical_parameter | 23 |
| chord_sine_table | 14 |
| plane_geometry | 10 |
| number_theory_combinatorics | 8 |
| optics_reflection_refraction | 7 |
| conic_sections | 4 |
| algebraic_equation | 2 |
| mechanics_statics | 2 |
| none | 2 |
| root_extraction | 1 |
| sexagesimal_arithmetic | 1 |

## Sources

| source | kind | author / work | chunks | concrete ops |
|---|---|---|---|---|
| qanun | primary | al-Biruni -- al-Qanun al-Mas'udi | 9 | 8 |
| gas6 | secondary_scholarship | Fuat Sezgin (GAS VI, astronomy) -- Geschichte des arabischen Schrifttums VI | 8 | 1 |
| battani | primary | al-Battani -- al-Zij al-Sabi' | 8 | 8 |
| astrolabe | primary | al-Biruni -- Isti'ab al-wujuh al-mumkina fi san'at al-asturlab | 5 | 5 |
| durar | primary | al-Biruni -- al-Durar fi sath al-ukar | 2 | 2 |
| pal-tastih | primary | Ptolemy (Arabic tr.) -- Kitab Tastih basit al-kura | 4 | 4 |
| pal-iqtisas | primary | Ptolemy (Arabic tr.) -- Kitab al-Iqtisas | 3 | 3 |
| pal-tashil | primary | Thabit ibn Qurra -- Tashil al-Majisti | 2 | 1 |
| pal-maslama1 | primary | Maslama al-Majriti -- Ta'aliq 'ala Tastih basit al-kura | 1 | 1 |
| pal-maslama2 | primary | Maslama al-Majriti -- Fasl laysa min al-kitab | 1 | 1 |
| pal-majisti | primary | Ptolemy (tr. Ishaq/Thabit) -- al-Majisti | 4 | 4 |
| pal-tahrir | primary | Nasir al-Din al-Tusi -- Tahrir al-Majisti | 4 | 4 |
| pal-thabit-idah | primary | Thabit ibn Qurra -- Fi Idah al-wajh alladhi dhakara Batlamyus | 2 | 2 |
| pal-khazin | primary | Abu Ja'far al-Khazin -- Sharh al-Majisti | 2 | 2 |
| pal-shukuk | primary | Ibn al-Haytham -- Hall shukuk fi Kitab al-Majisti | 4 | 4 |
| mafatih | primary | Abu 'Abdallah al-Khwarizmi al-Katib -- Mafatih al-'ulum | 4 | 2 |
| zilal | primary | al-Biruni -- Ifrad al-maqal fi amr al-zilal | 8 | 7 |
| awtar | primary | al-Biruni -- Istikhraj al-awtar fi al-da'ira | 8 | 8 |
| gas5 | secondary_scholarship | Fuat Sezgin (GAS V, mathematics) -- Geschichte des arabischen Schrifttums V | 15 | 12 |
| hind | primary | al-Biruni -- Tahqiq ma li-l-Hind | 4 | 4 |
| nicomachus | primary | Nicomachus (tr. Thabit ibn Qurra) -- al-Madkhal ila 'ilm al-'adad | 5 | 5 |
| conics | primary | Apollonius (Arabic, Thabit ibn Qurra) -- Kitab al-Makhrutat | 3 | 2 |
| manazir | primary | Ibn al-Haytham -- Kitab al-Manazir | 10 | 8 |
| shifa | primary | Ibn Sina -- al-Shifa': al-Tabi'iyyat | 2 | 2 |
| bl-math | catalog_control | British Library QDL (mathematics manuscripts catalog) -- catalog records (negative control) | 1 | 0 |
| bl-optics | catalog_control | British Library QDL (optics/mechanics manuscripts catalog) -- catalog records (negative control) | 1 | 0 |

## Exact-Q verified claims (TRUE)

Arithmetic truth of the claim as encoded from the passage, by `fractions.Fraction` (exact) or rigorous rational interval enclosure (pi, roots, sines). This verifies the arithmetic, not the transcription; fidelity to the passage is audited in Stage 3 for the frontier set only.

| chunk | family | claim | check | method |
|---|---|---|---|---|
| qanun-0188 | astronomical_parameter | Adding a quarter of twelve to twelve gives fifteen: 'زيد على اثنى عشر ربعها صار خمسة عشر'. | `12+12/4 == 15` | exact_Q |
| battani-0047 | astronomical_parameter | The distance between the two centers (خط ه ط الذي بين المركزين) is stated as جزءان واربع دقائق ونصف وربع دقيقة | `2+19/240 approx 2+4/60+(1/2+1/4)/60` (tol 1/480) | rigorous_Q_interval |
| battani-0061 | astronomical_parameter | The cube of five and a half (the sun-to-earth diameter ratio) is stated as one hundred sixty-six and a quarter | `(5+1/2)^3 == 166+1/4+1/8` | exact_Q |
| astrolabe-0006 | astronomical_parameter | Night arc equals 360 degrees minus day arc, and the day arc is 180 degrees minus twice the day equation (or pl | `(360-(180-2*0))+(180-2*0) == 360` | exact_Q |
| astrolabe-0007 | astronomical_parameter | Fifteen degrees make one equal hour and each degree of the arc corresponds to four minutes, so 60 divided by 1 | `60/15 == 4` | exact_Q |
| astrolabe-0014 | astronomical_parameter | For equal hours, each hour is fifteen parts (15 degrees): فلكل ساعة خمسة عشر جزءا | `15 == 15` | exact_Q |
| durar-0001 | plane_geometry | The maximal declination is given as twenty-three degrees, one third, and one quarter: 23 + 1/3 + 1/4. | `23+1/3+1/4 == 283/12` | exact_Q |
| pal-tastih-0010 | spherical_trigonometry | Ascension of each of the two signs is 27 zaman 50 minutes; subtracting 8 zaman 38 minutes gives 19 zaman 12 mi | `27+50/60-(8+38/60) == 19+12/60` | exact_Q |
| pal-iqtisas-0009 | astronomical_parameter | The ratio of the eccentric radius to the distance between its centre and the centre of the zodiac is as 60 to  | `3;25 == 3+1/3+1/12` | exact_Q |
| pal-iqtisas-0015 | astronomical_parameter | Moon's diameter, taken as a chord, is one and a third times the Moon's diameter value 48, giving 64 (the passa | `4/3*48 == 64` | exact_Q |
| pal-tashil-0004 | astronomical_parameter | The Sun's body is about 166 times the Earth's (نحو من ١٦٦ مرة مثل الأرض). | `166 approx 166` (tol 1/2) | rigorous_Q_interval |
| pal-maslama2-0000 | spherical_trigonometry | Taking 30 degrees of the equator arc from the intersection point gives an arc corresponding to Aries (the 30-d | `30 == 30` | exact_Q |
| pal-majisti-0010 | chord_sine_table | Side of the pentagon, which subtends 72 parts of 360 in a circle of diameter 120, equals 70 parts 32 minutes 3 | `60*crd_deg(72) approx 70;32,3` (tol 1/7200) | rigorous_Q_interval |
| pal-shukuk-0005 | chord_sine_table | The passage states that the arcs increased by three degrees are the doubles of the arcs increased by one and a | `2*1.5 == 3` | exact_Q |
| pal-shukuk-0011 | sexagesimal_arithmetic | Ptolemy's first ratio is stated as 3144 to 327.5, said to equal 60 to 6 and a quarter; the second ratio is 312 | `3144/327.5 == 60/6.25` | exact_Q |
| mafatih-0048 | number_theory_combinatorics | Each two consecutive triangular numbers taken together give a square: the passage's example 1 and 3 (triangula | `1+3 == 2^2` | exact_Q |
| zilal-0031 | astronomical_parameter | The passage states that for a gnomon in sexagesimal parts (radius 60) the squared-gnomon value is three thousa | `60^2 == 3600` | exact_Q |
| zilal-0058 | astronomical_parameter | Khwarizmi's whole sine taken as 1 1/2 parts, so the scale is four and four-fifths times; the quotient is divid | `1/(24/5) == 5/24` | exact_Q |
| zilal-0059 | astronomical_parameter | The rule multiplies the shadow by one hundred and nineteen and divides the product by sixteen, and separately  | `119/16 approx 7.4375` (tol 0) | rigorous_Q_interval |
| gas5-0179 | algebraic_equation | In the example x^2+10x=39 the large square has area 64, so the positive root is x = 8 - 5 = 3. | `8-5 == 3` | exact_Q |
| gas5-0198 | chord_sine_table | Division of the circle into 360 parts (قسمت فيه الدائرة إلى ٣٦٠ جزءاً) attributed to Aristaeus' book as transl | `360 == 360` | exact_Q |
| gas5-0278 | number_theory_combinatorics | Sezgin reports Ikhwan al-Safa's example: 220 is an abundant number and 284 a deficient number, the sum of the  | `1+2+4+5+10+11+20+22+44+55+110 == 284` | exact_Q |
| hind-0059 | number_theory_combinatorics | The passage states: multiply two by two and subtract one from the product (2*2-1 = 3 in the sixth-row example) | `2*2-1 == 3` | exact_Q |
| hind-0071 | root_extraction | The ratio of the circumference to the diameter is stated as one to three and seventeen parts of a hundred and  | `3+17/120 < 22/7` | exact_Q |
| nicomachus-0007 | number_theory_combinatorics | The sum of the terms from 1 up to 128 (the doubling terms below 256) equals 256 minus 1, i.e. the sum of all d | `1+2+4+8+16+32+64+128 == 256-1` | exact_Q |
| nicomachus-0036 | number_theory_combinatorics | The first actual (fi'l) triangular figure is 3, the number of sides of the first plane figure is three, and tr | `1+2 == 3` | exact_Q |
| nicomachus-0043 | number_theory_combinatorics | The passage states that the square 16, multiplied by its side 4, yields 64 (4 times 4 times 4 equals 64). | `4*4*4 == 64` | exact_Q |
| nicomachus-0055 | number_theory_combinatorics | Between the squares 4 and 9 the middle term 6 is the geometric mean, so 6^2 equals 4 times 9. | `6^2 == 4*9` | exact_Q |

### Claims not verified (FALSE / UNDECIDED / PARSE_ERROR)

| chunk | verdict | check |
|---|---|---|
| astrolabe-0029 | UNDECIDED | `sin_deg(90-30) == cos_deg(30)`  |
| durar-0004 | FALSE | `66+1/4+1/6 approx 66;15,0`  |
| pal-tahrir-0016 | UNDECIDED | `tan_deg(30)*cot_deg(30) == 1`  |
| mafatih-0052 | UNDECIDED | `sin_deg(30) == crd_deg(60)/2`  |
| zilal-0019 | FALSE | `60*sin_deg(1/20) approx 3/60`  |
| gas5-0287 | PARSE_ERROR | `2*r*h == a*b` unknown name r |

## Stage 2 -- interposition (top 25 survivors)

Local, $0. `OPERATOR_TEXT` = the matched primitive occurs in the label-stripped operator text; `VOCABULARY_ONLY` = it matched only the title/author name (false-friend risk). RAG matches naming ML/RL/quantization/inference/hardware tracks are quarantined under H4 and never sent to the API.

| chunk | target pillars (level) | allowed archive matches | H4-quarantined |
|---|---|---|---|
| gas5-0278 | historical_heritage(OPERATOR_TEXT); pure_math_formal(OPERATOR_TEXT) | heritage:03_mathematics/fuat_sezgin_gas_mathematics/full_texts, heritage:06_encyclopedias_institutions/ikhwan_al_safa_wa_khullan_al_wafa_4th_century_h/rasail_ikhwan_al_safa, heritage:catalogs_and_indexes/fuat_sezgin_gas_science_master, heritage:05_natural_history/fuat_sezgin_gas_geography/full_texts, heritage:01_medicine/fuat_sezgin_gas_medicine/full_texts, tradition:T1_islamicate_golden_age, heritage:02_astronomy/fuat_sezgin_gas_astronomy/full_texts, heritage:04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/full_texts | 0 |
| mafatih-0048 | - | heritage:03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum, heritage:06_encyclopedias_institutions/abu_abd_allah_al_katib_al_khwarizmi_d387h/mafatih_al_ulum, heritage:06_encyclopedias_institutions/abu_abdallah_al_jahshiyari_d331h/kitab_al_wuzara_wa_al_kuttab, heritage:02_astronomy/abu_abdallah_al_battani_244_317h/al_zij_al_sabi, heritage:05_natural_history/abu_al_hasan_al_masudi_283_346h/akhbar_al_zaman, heritage:05_natural_history/abu_al_hasan_al_masudi_283_346h/muruj_al_dhahab, tradition:T1_islamicate_golden_age, heritage:06_encyclopedias_institutions/abu_nasr_al_farabi_260_339h/ihsa_al_ulum | 0 |
| nicomachus-0007 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, tradition:T1_islamicate_golden_age, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, heritage:02_astronomy/abu_al_saqr_abd_al_aziz_al_qabisi_d356h/al_madkhal_ila_sinaat_ahkam_al_nujum, repo:Foundation-0/bayt-al-hikma | 0 |
| nicomachus-0036 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, heritage:03_mathematics/abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/rasail_abi_nasr_mansur_ibn_iraq_ila_al_biruni, repo:Foundation-0/bayt-al-hikma, heritage:03_mathematics/ibn_al_haim_al_ishbili_753_815h/nuzhat_al_nuzzar_fi_ilm_al_ghubar | 0 |
| nicomachus-0043 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, repo:Foundation-0/bayt-al-hikma, heritage:03_mathematics/abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/rasail_abi_nasr_mansur_ibn_iraq_ila_al_biruni | 0 |
| nicomachus-0055 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, repo:Foundation-0/bayt-al-hikma, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, heritage:02_astronomy/abu_al_saqr_abd_al_aziz_al_qabisi_d356h/al_madkhal_ila_sinaat_ahkam_al_nujum, tradition:T1_islamicate_golden_age | 0 |
| astrolabe-0007 | - | heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah_an_al_qurun_al_khaliyah, track:track-s90-heritage-exact-operators-lean4, track:track-s138-heritage-fractals-interposition | 0 |
| battani-0047 | - | heritage:02_astronomy/abu_abdallah_al_battani_244_317h/al_zij_al_sabi, heritage:02_astronomy/ulugh_beg_mirza_796_853h/al_zij_al_sultani, heritage:02_astronomy/muhammad_ibn_musa_al_khwarizmi_164_232h/al_zij_al_sindhind, tradition:T1_islamicate_golden_age, heritage:02_astronomy/ala_al_din_ibn_al_shatir_704_777h/al_zij_al_jadid_wa_tashih_al_usul, track:track-s138-heritage-fractals-interposition, track:track-s89-islamic-heritage-corpus-atlas | 0 |
| battani-0061 | - | heritage:02_astronomy/abu_abdallah_al_battani_244_317h/al_zij_al_sabi, heritage:02_astronomy/ulugh_beg_mirza_796_853h/al_zij_al_sultani, tradition:T1_islamicate_golden_age, heritage:02_astronomy/muhammad_ibn_musa_al_khwarizmi_164_232h/al_zij_al_sindhind, repo:Foundation-0/incentre-lattices, track:track-s89-islamic-heritage-corpus-atlas, track:track-s90-heritage-exact-operators-lean4 | 0 |
| gas5-0179 | - | heritage:03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/al_jabr_wa_al_muqabala, heritage:03_mathematics/abu_bakr_al_karaji_d410h/al_fakhri_fi_al_jabr_wa_al_muqabala, heritage:03_mathematics/ghiyath_al_din_omar_khayyam_439_515h/al_jabr_wa_al_muqabala, heritage:catalogs_and_indexes/fuat_sezgin_gas_science_master, tradition:T1_islamicate_golden_age, heritage:05_natural_history/fuat_sezgin_gas_geography/full_texts, heritage:01_medicine/fuat_sezgin_gas_medicine/full_texts, heritage:02_astronomy/fuat_sezgin_gas_astronomy/full_texts | 0 |
| hind-0059 | - | heritage:05_natural_history/abu_al_rayhan_al_biruni_362_440h/tahqiq_ma_li_al_hind, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_tafhim_li_awail_al_tanjim, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/kitab_al_tafhim_li_awail_sinaat_al_tanjim, tradition:T1_islamicate_golden_age, heritage:03_mathematics/kushyar_ibn_labban_al_jili_d420h/usul_hisab_al_hind, heritage:03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/kitab_al_jam_wa_al_tafriq_hisab_al_hind, heritage:03_mathematics/abu_al_wafa_al_buzjani_328_388h/ma_yahtaju_ilayhi_al_sani_min_amal_al_handasa | 0 |
| hind-0071 | - | heritage:05_natural_history/abu_al_rayhan_al_biruni_362_440h/tahqiq_ma_li_al_hind, heritage:03_mathematics/abu_yusuf_yaqub_ibn_ishaq_al_kindi_d256h/risalah_fi_istikhraj_al_muamma, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_tafhim_li_awail_al_tanjim, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/kitab_al_tafhim_li_awail_sinaat_al_tanjim, heritage:03_mathematics/kushyar_ibn_labban_al_jili_d420h/usul_hisab_al_hind, heritage:03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/kitab_al_jam_wa_al_tafriq_hisab_al_hind, repo:Foundation-0/bayt-al-hikma | 0 |
| pal-iqtisas-0009 | - | heritage:05_natural_history/ibn_rustah_wa_al_yaqubi_3rd_century_h/kitab_al_alaq_al_nafisah_wa_kitab_al_buldan, heritage:01_medicine/abu_al_qasim_al_zahrawi_325_404h/kitab_al_tasrif, tradition:T1_islamicate_golden_age, repo:Foundation-0/bayt-al-hikma, track:track-s90-heritage-exact-operators-lean4 | 0 |
| pal-iqtisas-0015 | - | heritage:05_natural_history/ibn_rustah_wa_al_yaqubi_3rd_century_h/kitab_al_alaq_al_nafisah_wa_kitab_al_buldan, heritage:01_medicine/abu_al_qasim_al_zahrawi_325_404h/kitab_al_tasrif, tradition:T1_islamicate_golden_age, heritage:05_natural_history/abu_ishaq_al_istakhri_d346h/kitab_masalik_al_mamalik, heritage:05_natural_history/abu_uthman_al_jahiz_160_255h/kitab_al_hayawan, heritage:05_natural_history/ibn_khordadbeh_d300h/kitab_al_masalik_wa_al_mamalik, heritage:05_natural_history/abu_zakariya_ibn_al_awwam_al_ishbili_d580h/kitab_al_filahah, heritage:05_natural_history/ibn_al_faqih_al_hamadhani_3rd_century_h/kitab_al_buldan | 0 |
| pal-majisti-0010 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, tradition:T1_islamicate_golden_age, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, repo:Foundation-0/bayt-al-hikma | 0 |
| pal-shukuk-0005 | - | heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus, heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus_wa_al_rasail, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/maqalah_fi_surat_al_kusuf, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir, tradition:T1_islamicate_golden_age, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir_optics, heritage:01_medicine/abu_al_walid_ibn_rushd_wa_ibn_zuhr/kitab_al_kulliyyat_fi_al_tibb_wa_al_taysir, heritage:01_medicine/ali_ibn_ridwan_al_misri_d453h/al_kitab_al_nafi_fi_kayfiyyat_talim_sinaat_al_tibb | 0 |
| pal-shukuk-0011 | - | heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus, heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus_wa_al_rasail, heritage:06_encyclopedias_institutions/abu_al_qasim_said_ibn_ahmad_al_andalusi_d462h/kitab_tabaqat_al_umam, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/maqalah_fi_surat_al_kusuf, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir, tradition:T1_islamicate_golden_age, heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir_optics, heritage:01_medicine/abu_al_walid_ibn_rushd_wa_ibn_zuhr/kitab_al_kulliyyat_fi_al_tibb_wa_al_taysir | 0 |
| qanun-0188 | - | heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/kitab_al_qanun_al_masudi, heritage:01_medicine/ala_al_din_ibn_al_nafis_607_687h/sharh_tashrih_al_qanun, heritage:01_medicine/abu_ali_ibn_sina_370_428h/al_qanun_fi_al_tibb, tradition:T1_islamicate_golden_age | 0 |
| zilal-0031 | - | heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab, repo:Foundation-0/bayt-al-hikma | 0 |
| zilal-0058 | - | heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal, heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah, repo:Foundation-0/bayt-al-hikma | 0 |
| zilal-0059 | - | heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal, heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydana | 0 |
| nicomachus-0013 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, heritage:03_mathematics/abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/rasail_abi_nasr_mansur_ibn_iraq_ila_al_biruni, repo:Foundation-0/bayt-al-hikma, heritage:03_mathematics/ibn_al_haim_al_ishbili_753_815h/nuzhat_al_nuzzar_fi_ilm_al_ghubar | 0 |
| pal-majisti-0014 | - | heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius, heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus, heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius, repo:Foundation-0/bayt-al-hikma | 0 |
| pal-tastih-0003 | - | heritage:05_natural_history/ibn_rustah_wa_al_yaqubi_3rd_century_h/kitab_al_alaq_al_nafisah_wa_kitab_al_buldan, heritage:05_natural_history/abu_ishaq_al_istakhri_d346h/kitab_masalik_al_mamalik, heritage:05_natural_history/abu_uthman_al_jahiz_160_255h/kitab_al_hayawan, heritage:05_natural_history/ibn_khordadbeh_d300h/kitab_al_masalik_wa_al_mamalik, tradition:T1_islamicate_golden_age, heritage:01_medicine/abu_al_qasim_al_zahrawi_325_404h/kitab_al_tasrif, heritage:01_medicine/abu_bakr_al_razi_251_313h/kitab_al_mansuri, heritage:05_natural_history/abu_abd_allah_ibn_bassal_al_tulaytuli_d477h/kitab_al_filahah | 0 |
| astrolabe-0006 | - | heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb, heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah, tradition:T1_islamicate_golden_age, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah_an_al_qurun_al_khaliyah, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah, heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi, heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydana | 0 |

## Stage 3 -- frontier audit

### gas5-0278 -- Fuat Sezgin (GAS V, mathematics), Geschichte des arabischen Schrifttums V

- Fidelity: **partially_faithful** -- The mathematical core is faithful. Sezgin's text, summarising the Rasa'il Ikhwan al-Safa', covers six points. (1) Fractions: 12 has a half, third, quarter, sixth and half-sixth, and 28 is cited likewise. (2) The perfect number ('adad tamm) is defined in footnote 2 as a number equal to the sum of its parts, with 6=1+2+3, 28 (the sum is OCR-garbled as '1 + + + + +14', i.e. 1+2+4+7+14), 496 and 8128. The Ikhwan add that there is exactly one perfect number in each order: units, tens, hundreds, thousands. (3) Amicable numbers (al-a'dad al-mutahabba) are defined in footnote 3: 220 is za'id (abundant) and 284 naqis (deficient), and each one's sum of parts equals the other. The main text adds that the Ikhwan knew 220/284 as Thabit ibn Qurra did but did not describe his generating rule; the extraction omits this. (4) The definition of shay' is treated as evidence for its use as the algebraic unknown. The scholar is Ruska (Julius Ruska), not 'Rosca'; the OCR also has 'Canton' for Cantor and 'Hermalink' for Hermelink. (5) The sixth epistle is devoted entirely to geometric and arithmetic ratios (nisab). (6) Magic squares are treated in the SECOND epistle, with squares of 9, 16, 25, 36, 64 and 100(?) cells; the OCR reads 'mi'a wa-thamaniya' and drops the 49 and 81 cases. Two errors in the extraction: it attributes the topics to 'Epistle 1 and Epistle 6', but 'م١' is volume 1 of the Rasa'il and magic squares belong to Epistle 2; and it misspells Ruska. The checked claim, s(220)=284, is in the passage and is correct.
- Own terms: Per the Ikhwan al-Safa' (as reported by Sezgin): (i) The 'adad tamm is every number whose ajza' (aliquot parts), when summed, make a jumla equal to it: 6 (1+2+3), 28, 496, 8128. There is one in each martaba: 6 in the ahad (units), 28 in the 'asharat (tens), 496 in the mi'at (hundreds), 8128 in the uluf (thousands). (ii) Two numbers are mutahabban when one is za'id and the other naqis, the ajza' of the za'id sum to the jumla of the naqis, and the ajza' of the naqis sum to the jumla of the za'id. Thus the ajza' of 220 sum to 284, and the ajza' of 284 sum to 220 (mi'atayn wa-'ishrun). (iii) An 'adad maksur has many maratib because every sahih has one or more juz': 12 has nisf, thuluth, rub', suds and nisf suds.
- Bare operator: Let s(n) = sum of the d with d | n and 1 <= d < n (the aliquot sum).
(a) s(220) = 1+2+4+5+10+11+20+22+44+55+110 = 284 and s(284) = 1+2+4+71+142 = 220. Hence 220 is abundant (s(220) > 220), 284 is deficient (s(284) < 284), and (220, 284) is an amicable pair.
(b) s(n) = n for n = 6, 28, 496, 8128.
(c) For each k in {0,1,2,3}, {n : 10^k <= n < 10^(k+1), s(n) = n} is a singleton, namely 6, 28, 496 and 8128 respectively. This is true only for these four orders: there is no perfect number with 5, 6 or 7 digits, and the next is 33550336.
(d) 2, 3, 4, 6 and 12 all divide 12, so 1/2, 1/3, 1/4, 1/6 and 1/12 of 12 are integers.
- Exact-Q script spec: Use int arithmetic, with fractions.Fraction only for item (d); no floats; report each check as a result string rather than a bare assert.
1. Define s(n) = sum(d for d in range(1, n) if n % d == 0).
2. Check A: s(220) == 284. Check B: s(284) == 220. Check C: s(220) > 220. Check D: s(284) < 284.
3. Check E: [n for n in range(1, 10000) if s(n) == n] == [6, 28, 496, 8128]. This verifies both the four perfect numbers and the one-per-order claim for orders 10^0 through 10^3.
4. Check F: for q in (2, 3, 4, 6, 12), Fraction(12, q).denominator == 1.
5. Output 'TRUE' iff all of A-F hold, otherwise 'FALSE' with the failing label.
Expected verdict: TRUE. The divisor list of 220 sums to exactly 284, with zero-width enclosure.
- Exact-Q diagnosis: The local verifier returned TRUE (284 == 284 exactly), and that is correct; no transcription, rounding or radius issue arises because this is pure integer arithmetic. Two points remain: the OCR corruption of '28 = 1+2+4+7+14' in footnote 2 does not affect any claim, and the one-perfect-number-per-order assertion holds for units through thousands but fails as a general law, since ten-thousands to millions contain none.
- Bridge `historical_heritage / classical_exact_operators (OPERATOR_TEXT)`: **UNDETERMINED** -- This is a generic category label for classical exact operators. It gives no indication that an aliquot-sum or amicable-pair statement exists on the archive side to transport.
- Bridge `pure_math_formal / spectral_inertia_duality (OPERATOR_TEXT)`: **FALSE_FRIEND** -- Spectral inertia (signature or eigenvalue counts of forms or matrices) has nothing to do with the divisor-sum function s(n). Any shared vocabary such as 'duality' with amicable reciprocity is purely lexical.
- Bridge `heritage:03_mathematics/fuat_sezgin_gas_mathematics/full_texts`: **FALSE_FRIEND** -- This node is the bibliographic source of the chunk itself. It is a provenance match, not an independent mathematical pillar carrying the same operator.
- Bridge `heritage:06_encyclopedias_institutions/ikhwan_al_safa.../rasail_ikhwan_al_safa`: **UNDETERMINED** -- This is the primary source of the very statements (Rasa'il vol. 1, pp. 65-66), so the operator may well appear there verbatim. The title alone, however, does not confirm the node contains the arithmetic text.
- Bridge `heritage:catalogs_and_indexes/fuat_sezgin_gas_science_master`: **FALSE_FRIEND** -- This is a catalogue or index node that shares only the author name.
- Bridge `heritage:05_natural_history/fuat_sezgin_gas_geography/full_texts`: **FALSE_FRIEND** -- This is the geography volume and shares only the author name.
- Bridge `heritage:01_medicine/fuat_sezgin_gas_medicine/full_texts`: **FALSE_FRIEND** -- This is the medicine volume and shares only the author name.
- Bridge `tradition:T1_islamicate_golden_age`: **FALSE_FRIEND** -- This is a broad tradition umbrella listing names such as al-Kashi and al-Biruni. It does not specify an aliquot-sum operator.
- Bridge `heritage:02_astronomy/fuat_sezgin_gas_astronomy/full_texts`: **FALSE_FRIEND** -- This is the astronomy volume and shares only the author name.
- Bridge `heritage:04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/full_texts`: **FALSE_FRIEND** -- This is the alchemy volume and shares only the author name.
- Lean target `ikhwan_amicable_220_284` (Init-only feasible: True):

```lean
def aliquotAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => aliquotAux n k + (if n % (k+1) = 0 then k+1 else 0)

def aliquot (n : Nat) : Nat := aliquotAux n (n - 1)

theorem ikhwan_amicable_220_284 : aliquot 220 = 284 ∧ aliquot 284 = 220 := by decide
```
  Strategy: Structural recursion over candidate divisors below n, with closed-term evaluation by `decide` (Nat.decEq plus kernel GMP-accelerated Nat.mod and Nat.add). This needs no axioms. If recursion depth complains, use `by rfl` on each conjunct or raise maxRecDepth.
- Lean target `ikhwan_zaid_naqis` (Init-only feasible: True):

```lean
theorem ikhwan_zaid_naqis : 220 < aliquot 220 ∧ aliquot 284 < 284 := by decide
```
  Strategy: Reuses `aliquot`; `decide` evaluates Nat.decLt on closed terms. This captures 220 as za'id and 284 as naqis.
- Lean target `ikhwan_perfect_small` (Init-only feasible: True):

```lean
theorem ikhwan_perfect_small : aliquot 6 = 6 ∧ aliquot 28 = 28 ∧ aliquot 496 = 496 := by decide
```
  Strategy: Closed evaluation by `decide`; the largest recursion depth is 495.

### mafatih-0048 -- Abu 'Abdallah al-Khwarizmi al-Katib, Mafatih al-'ulum

- Fidelity: **partially_faithful** -- The passage is a catalogue of figurate numbers and it is legible despite OCR noise. The first-pass extraction has five problems.
(1) It assigns the 'skipping' generator wrongly. The text says squares (murabba'a, 1,4,9) come both from adding triangles to one another (each two consecutive triangles make one square) and from summing the natural odd numbers (al-afrad al-tabi'iyya, al-mutakhattiya ithnayn ithnayn). Pentagonals (mukhammasa, 1,5,12) come from numbers skipping three by three (1,4,7,...), and hexagonals from numbers skipping four by four. The general rule is that the step is the number of sides minus two ('bi-nuqsan ithnayn min dil'ihi'). The extraction gives pentagonals the odd-number generator, which is wrong.
(2) The bare operator wrongly says squares are cumulative sums of triangles. They are sums of two consecutive triangles, or sums of odds.
(3) Several items are missing:
- pyramidal (makhruta / mudhannaba) numbers: triangular-based 1,4,10,20 and square-based 1,5,14,30, each formed by accumulating plane numbers;
- truncated (mahdhufa, not 'muhadhdhafa') pyramids, which begin from a term other than one;
- equal-sided parallel solids n*P_k(n): triangular 1,6,18,40 with the stated multipliers 2x3, 3x6, 4x10; square = cubic 1,8,27,64; pentagonal 1,10,36,48;
- the hawhawi / ghayri distinction (thickness equal to the side, or not);
- circular numbers (25 and 36 end in their root) and spherical numbers (125 and 216).
(4) The pentagonal-solid fourth term is '48' (thamaniya wa-arba'un). The correct value is 4*P5(4) = 4*22 = 88, so this is a scribal or OCR error for thamaniya wa-thamanun.
(5) The chosen claim 1+3=4 is located in the text and is true, but it is trivial. The general identity T(n-1)+T(n)=n^2 is the real content.
- Own terms: The a'dad tabi'iyya are 1,2,3,... without end. The a'dad musattaha are of several kinds.
- Muthallatha (1,3,6,10) arise from the majmu' of the natural numbers.
- Murabba'a (1,4,9) arise from joining the muthallathat to one another: every two consecutive muthallathat together make one murabba'. They also arise from the majmu' of the afrad, which skip two by two.
- Mukhammasa (1,5,12) arise from numbers skipping three by three.
- Musaddasa arise from numbers skipping four by four, and so on. The skip of each is its dil' less two.
The a'dad mujassama makhruta (mudhannaba) arise from heaping plane numbers upon one another:
- muthallathat al-qawa'id: 1,4,10,20;
- murabba'at al-qawa'id: 1,5,14,30.
The mahdhufa are those whose beginning is other than one. The mujassama mutawaziya equal in sides are of several kinds:
- muthallatha: 1,6,18,40 (6 = 2x3, 18 = 3x6, 40 = 4x10);
- murabba'a, which is the muka'aba: 1,8,27,64;
- mukhammasa: 1,10,36,[88; text 48].
A solid whose thickness (samk) equals its dil' is hawhawi; otherwise it is ghayri. A da'iri number begins and ends in the same thing: 25 = 5x5 ends in 5, and 36 ends in 6. A kuri number has the same beginning, middle and end: 125 = 5x5x5.
- Bare operator: Let P_k(n) = sum_{i=0}^{n-1} (1+(k-2)i) = n + (k-2)n(n-1)/2 be the k-gonal numbers. The passage claims the following.
(a) T(n) = P_3(n) = sum_{i=1}^n i.
(b) T(n-1) + T(n) = n^2.
(c) sum_{i=0}^{n-1} (2i+1) = n^2.
(d) Pyramidal numbers Pyr_k(n) = sum_{j=1}^n P_k(j); Pyr_3 gives 1,4,10,20 and Pyr_4 gives 1,5,14,30.
(e) Prism numbers n*P_k(n); k=3 gives 1,6,18,40, k=4 gives n^3 = 1,8,27,64, and k=5 gives 1,10,36,88.
(f) n^2 ≡ n (mod 10) and n^3 ≡ n (mod 10) for n = 5, 6. These are the 'circular' and 'spherical' numbers.
- Exact-Q script spec: Use int only (Fraction is unnecessary). Define P(k,n) = sum(1+(k-2)*i for i in range(n)). Collect boolean results into a list and report each check, with no bare asserts.
(1) [P(3,n) for n in 1..4] == [1,3,6,10].
(2) [P(4,n) for n in 1..3] == [1,4,9].
(3) [P(5,n) for n in 1..3] == [1,5,12].
(4) For n in 1..50: P(3,n-1)+P(3,n) == n*n.
(5) For n in 1..50: sum(2*i+1 for i in range(n)) == n*n.
(6) The cumulative sums of P(3,.) and P(4,.) for j=1..4 equal [1,4,10,20] and [1,5,14,30].
(7) [n*P(3,n)] == [1,6,18,40] and [n*P(4,n)] == [1,8,27,64] == [n**3].
(8) [n*P(5,n) for n in 1..4] is compared with the text's [1,10,36,48].
(9) 25%10 == 5, 36%10 == 6, 125%10 == 5, 216%10 == 6, and (125//10)%10 == 2, which shows the 'middle' is the factor 25 rather than a digit.
Expected verdict: all checks TRUE except (8), which returns [1,10,36,88] against the text's 48. Report that FALSE as a text defect, not a mathematical one.
- Exact-Q diagnosis: The local verdict TRUE for 1+3 = 2^2 is correct but covers only the trivial instance. No rounding or radius-60 issue arises, since this is pure integer arithmetic. The only genuine discrepancy is the fourth pentagonal-solid term. The text has thamaniya wa-arba'un (48), but the rule the passage states for the triangular case (term n = n x plane number n) gives 4x22 = 88. This is a scribal or OCR slip of arba'un for thamanun.
- Bridge `heritage:03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum`: **UNDETERMINED** -- This is a bibliographic self-match to the same work. The title carries no operator content, so we cannot tell whether that node formalizes the figurate-number identities.
- Bridge `heritage:06_encyclopedias_institutions/abu_abd_allah_al_katib_al_khwarizmi_d387h/mafatih_al_ulum`: **UNDETERMINED** -- This is the same work filed under encyclopedias. The title is too thin to judge whether it carries the polygonal or pyramidal operator.
- Bridge `heritage:06_encyclopedias_institutions/abu_abdallah_al_jahshiyari_d331h/kitab_al_wuzara_wa_al_kuttab`: **FALSE_FRIEND** -- It is a history of viziers and secretaries. The match rests only on the name fragment Abu Abdallah and the word katib; there is no figurate-number operator.
- Bridge `heritage:02_astronomy/abu_abdallah_al_battani_244_317h/al_zij_al_sabi`: **FALSE_FRIEND** -- It is an astronomical zij built on trigonometric tables. The match is a name overlap only; there is no polygonal-number summation.
- Bridge `heritage:05_natural_history/abu_al_hasan_al_masudi_283_346h/akhbar_al_zaman`: **FALSE_FRIEND** -- It is historical and geographical narrative with no shared operator.
- Bridge `heritage:05_natural_history/abu_al_hasan_al_masudi_283_346h/muruj_al_dhahab`: **FALSE_FRIEND** -- It is historical and geographical narrative with no shared operator.
- Bridge `tradition:T1_islamicate_golden_age`: **FALSE_FRIEND** -- It is a generic tradition umbrella. No specific statement on figurate numbers can be transported verbatim.
- Bridge `heritage:06_encyclopedias_institutions/abu_nasr_al_farabi_260_339h/ihsa_al_ulum`: **FALSE_FRIEND** -- It is a classification of sciences, linked only by the shared encyclopedic genre; it contains no polygonal-number identities.
- Lean target `oddSum_eq_sq` (Init-only feasible: True):

```lean
def oddSum : Nat → Nat
  | 0 => 0
  | n+1 => oddSum n + (2*n+1)

theorem oddSum_eq_sq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [oddSum, ih, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
```
  Strategy: Use structural induction. In the step, unfold oddSum and rewrite with the IH. Distribute (n+1)*(n+1) with core Nat lemmas. omega then closes the goal, treating n*n as an atom. Only core lemmas are used, so no axioms beyond the core arithmetic rewrites.
- Lean target `tri_consecutive_sq` (Init-only feasible: True):

```lean
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem tri_consecutive_sq (n : Nat) : tri n + tri (n+1) = (n+1) * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tri] at *; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *; omega
```
  Strategy: Use induction on n. After unfolding tri, the goal is linear in the atoms tri n and n*n given the IH, so omega closes it after distributing products.
- Lean target `figurate_tables` (Init-only feasible: True):

```lean
def poly (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => poly k n + 1 + (k-2)*n

def pyr (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pyr k n + poly k (n+1)

theorem figurate_tables :
  (List.range 4).map (fun n => poly 3 (n+1)) = [1,3,6,10] ∧
  (List.range 3).map (fun n => poly 4 (n+1)) = [1,4,9] ∧
  (List.range 3).map (fun n => poly 5 (n+1)) = [1,5,12] ∧
  (List.range 4).map (fun n => pyr 3 (n+1)) = [1,4,10,20] ∧
  (List.range 4).map (fun n => pyr 4 (n+1)) = [1,5,14,30] ∧
  (List.range 4).map (fun n => (n+1) * poly 3 (n+1)) = [1,6,18,40] ∧
  (List.range 4).map (fun n => (n+1) * poly 4 (n+1)) = [1,8,27,64] := by decide
```
  Strategy: These are closed computations on small Nat lists, so decide or rfl evaluates them by kernel reduction with no axioms.

### nicomachus-0007 -- Nicomachus (tr. Thabit ibn Qurra), al-Madkhal ila 'ilm al-'adad

- Fidelity: **faithful** -- The checked claim is in the passage. It says the terms summed are 'equal to the number that follows them less one' (مساوية للعدد الذى يتلوها غير واحد). The worked example is 256: the sum of all doubles below it down to 1 equals 256 less one. Small cases are also given: 1 = 2-1, 1+2 = 4-1, 1+2+4 = 8-1. The text then adds that any such consecutive sum is odd, because what falls one short of an even number is odd. Three corrections to the first pass: (a) the 128 example (قكح = 100+20+8) is not used for the sum. It illustrates takafu', the reciprocity of homonymous parts. With 8 terms (zawj) there are two middles, ح = 8 and يو = 16: 1/8 of 128 is 16 and 1/16 of 128 is 8. Likewise لب = 32 pairs with د = 4, سد = 64 with ب = 2, and 1 with 128. 'فكح ن' is OCR noise for قكح. With 7 terms (fard, largest سد = 64), the single middle 8 is its own partner, since 1/8 of 64 is 8. (b) The truncated closing sentence states a third operator. When the count of terms of the azwaj al-azwaj is even, the product of the two extremes equals the product of the two means. The odd case breaks off and is not reconstructed here beyond noting it is cut. (c) The perfect number ('adad tamm) is only named as the motivation; no perfect number is computed in this chunk. OCR is noisy (e.g. الاطاف for الاطراف) but readable.
- Own terms: In the series of azwaj al-azwaj starting from the wahid (1, 2, 4, ..., each the double of the previous), the hudud (terms) stand in takafu' (reciprocity) about the middle. The juz' of the greatest term named by a given term (its 'part from it') is the term standing at the same distance from the other end. If the count of hudud is zawj (even) there are two awsat (means), e.g. ح and يو for قكح. If it is fard (odd) there is one middle, which is its own counterpart, e.g. ح for سد. The hudud, when gathered (ijtama'at) from the wahid upward, are equal to the hadd that follows them less one (ghayr wahid). For example, everything below 256 down to 1 makes 256 less one. Every such gathering is therefore fard. This knowledge is needed for the generation of the 'adad tamm'. Further, if the count of hudud is zawj, the product of the two tarafan (extremes) equals the product of the two awsatan.
- Bare operator: Let n ≥ 1 and let T = {2^0, 2^1, ..., 2^n}. (1) Geometric sum: for every m ≥ 0, sum_{k=0}^{m-1} 2^k = 2^m − 1; hence for m ≥ 1 the sum is odd. The instance m = 8 gives 1+2+4+...+128 = 255 = 256 − 1. (2) Reciprocity of parts: for 0 ≤ k ≤ n, 2^n / 2^k = 2^(n−k), i.e. 2^k · 2^(n−k) = 2^n. So the map k ↦ n−k pairs each term with its homonymous part; when n is even (odd number of terms) the fixed point is k = n/2. (3) Extremes and means: 2^0 · 2^n = 2^i · 2^(n−i) for all i ≤ n. In particular, for n = 7: 1·128 = 8·16; for n = 6: 1·64 = 8·8.
- Exact-Q script spec: Use Python with fractions.Fraction and int only, and report via a verdict list rather than asserts. (A) S = sum(Fraction(2)**k for k in range(8)); check S == Fraction(256) - 1; expected 255 == 255, verdict TRUE. (B) For m in 1..16, check sum(2**k for k in range(m)) == 2**m - 1 and that the sum % 2 == 1; expected all TRUE. This covers the text's 1 = 2-1, 3 = 4-1, 7 = 8-1. (C) Reciprocity: for N in (128, 64) and each term t = 2**k dividing N, check Fraction(N, t) == 2**(log2(N) - k), using integer exponents only. The expected pairs are (16,8), (32,4), (64,2), (128,1) for N = 128, and (8,8), (16,4), (32,2), (64,1) for N = 64. (D) Extremes and means: check 1*128 == 8*16 == 4*32 == 2*64, and 1*64 == 8*8. Collect the boolean results in a list and print 'TRUE' iff all hold. Expected overall verdict: TRUE.
- Exact-Q diagnosis: The local verifier returned TRUE (255 = 255, zero-width enclosure), which is correct; no diagnosis is needed. The only caveat is extraction-level: the verified instance is the sum below 256 (the text's own example). The 128 / eight-term example in the passage concerns reciprocity of parts, not the sum.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus`: **UNDETERMINED** -- This is the archive node for the very same work (Thabit's translation of Nicomachus' Introduction). It plausibly contains the same operator, but the title alone shows no stated operator to transport verbatim, so the match is identity of source rather than a demonstrated operator transfer.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra`: **FALSE_FRIEND** -- The only link is the shared translator's name. A generic collection of epistles shows no geometric-sum or reciprocal-part operator. (Thabit's amicable-number rule uses 2^n but is a different operator.)
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius`: **FALSE_FRIEND** -- This is spherical geometry (Theodosius' Spherics) and shares only the translator.
- Bridge `heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun`: **FALSE_FRIEND** -- This is a treatise on the steelyard (lever and balance mechanics) and shares no doubling-sum operator; the only link is the author name.
- Bridge `tradition:T1_islamicate_golden_age`: **FALSE_FRIEND** -- This is an umbrella tradition node and names no specific operator; a shared era is not a shared operator.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius`: **FALSE_FRIEND** -- This is Apollonius' Conics (conic-section geometry) and is unrelated to sums of powers of two.
- Bridge `heritage:02_astronomy/abu_al_saqr_abd_al_aziz_al_qabisi_d356h/al_madkhal_ila_sinaat_ahkam_al_nujum`: **FALSE_FRIEND** -- The match rests only on the shared word 'madkhal' (introduction). The target is an astrological introduction with no arithmetic progression operator.
- Bridge `repo:Foundation-0/bayt-al-hikma`: **FALSE_FRIEND** -- This is the destination repository itself, not a mathematical statement; there is no operator on the other side to transport.
- Lean target `nicomachus_doubles_below_256` (Init-only feasible: True):

```lean
theorem nicomachus_doubles_below_256 : 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 = 256 - 1 := by decide
```
  Strategy: Closed Nat arithmetic, decided by kernel evaluation via decide (rfl also works).
- Lean target `nicomachus_geomSum_eq_pow_sub_one` (Init-only feasible: True):

```lean
def geomSum : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum n + 2 ^ n

theorem nicomachus_geomSum_eq_pow_sub_one (n : Nat) : geomSum n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show geomSum n + 2 ^ n + 1 = 2 ^ (n + 1)
    rw [Nat.pow_succ]
    omega
```
  Strategy: Structural induction on n. The step unfolds geomSum and rewrites 2^(n+1) = 2^n * 2 with Nat.pow_succ. omega then closes the goal using ih, treating 2^n as an atom (linear: g + x + 1 = x*2 given g + 1 = x). This gives the text's 'equal to the following term less one' for every n.
- Lean target `nicomachus_geomSum_odd` (Init-only feasible: True):

```lean
theorem nicomachus_geomSum_odd (n : Nat) : geomSum (n + 1) % 2 = 1 := by
  have h := nicomachus_geomSum_eq_pow_sub_one (n + 1)
  rw [Nat.pow_succ] at h
  omega
```
  Strategy: From geomSum (n+1) + 1 = 2^n * 2, omega derives that the sum is odd, with 2^n as an atom. This matches the text's 'what falls short of an even number by one is always odd'.

### nicomachus-0036 -- Nicomachus (tr. Thabit ibn Qurra), al-Madkhal ila 'ilm al-'adad

- Fidelity: **partially_faithful** -- The passage is Nicomachus, Introduction II.6-8, in Thabit's version. The stage-1 extraction gets several things right: linear numbers start from 2 and increase by a difference of one; plane numbers are named from 3 (muthallath, murabba', mukhammas, musaddas, musabba'...); solid numbers take depth; the unit is a triangle only in potentiality (bi-l-quwwa), and 3 is the first triangle in act (bi-l-fi'l). It has three faults. (1) The passage never states that a triangular number is 1+2+...+n. It says the triangular number resolves into the unit (yanhallu ila al-wahid), that its units laid out in a plane triangle give equal sides, and that the sides of these triangles grow as the numbers grow (adla' hadhihi al-muthallathat tatazayyadu ka-tazayyud al-a'dad). The additive gnomon construction comes later in Nicomachus and is only implicit here. (2) The extraction misses the passage's only explicit numerical datum, the abjad list 'a j w y yh ka kh lw' = 1, 3, 6, 10, 15, 21, 28, 36. 'kh' must be read as kaf-ha = 28. The later 'y'' is a corrupt figure label (it illustrates a non-equilateral layout), not a number in the series. (3) The extraction misses the geometric claim: lines drawn from the vertices to the centre (wasat) cut a rectilinear figure into as many triangles as it has sides, while the triangle returns to its like. Hence the triangle is the 'unsur (element) and 'imad (foundation) of figures. The phrase 'sums of successive integers' in the extraction is an interpretation, not the text. The extraction's check 1+2 == 3 is true but trivial; the list is the substantive checkable content.
- Own terms: The nuqta has no bu'd; the khatt is one bu'd, the basit two, the mujassam three. Each is the ibtida' (beginning) of the next without being of its kind. In the same way, al-wahid is the ibtida' of the a'dad khatuttiyya (2, 3, 4, ..., advancing by one). The khatuttiyya are the ibtida' of the a'dad musattaha, and the musattaha of the mujassama. The plane numbers are named from three onward: muthallath, murabba', mukhammas, musaddas, musabba', without end. Among rectilinear figures the muthallath is the 'unsur: lines from the angles to the centre resolve an n-sided figure into n triangles, whereas the triangle returns to its like. The 'adad muthallath resolves into al-wahid. Its ahad, set out in a triangular surface, have equal sides, and the instances are a j w y yh ka kh lw (1, 3, 6, 10, 15, 21, 28, 36). Al-wahid is a muthallath bi-l-quwwa only; the first muthallath bi-l-fi'l is al-thalatha. The adla' of these triangles increase as the numbers increase.
- Bare operator: Define T(0)=0 and T(n+1)=T(n)+(n+1). The cited sequence is (T(1),...,T(8)) = (1,3,6,10,15,21,28,36). The side of the k-th figure is k, which is consistent with T(n)-T(n-1)=n and 2T(n)=n(n+1). The first triangular number with side at least 2 is T(2)=3. Geometric companion (not arithmetised): joining the centre to the n vertices of a convex n-gon yields exactly n triangles.
- Exact-Q script spec: Inputs: abjad = {'a':1,'j':3,'w':6,'y':10,'yh':15,'ka':21,'kh':28,'lw':36}, taking the passage list in order. Steps: (1) compute T recursively with int: T=[0]; for n in 1..8 append T[-1]+n. (2) ok1 = [1,3,6,10,15,21,28,36] == T[1:9]. (3) ok2 = all(T[n]-T[n-1]==n for n in 1..8), the side grows by one. (4) ok3 = all(Fraction(T[n]) == Fraction(n*(n+1),2) for n in 0..8). (5) ok4 = (T[2]==3 and T[1]==1), meaning 1 is potential and 3 the first actual. Verdict = 'TRUE' if ok1 and ok2 and ok3 and ok4 else 'FALSE'. Print each flag, with no bare asserts. Expected: TRUE.
- Exact-Q diagnosis: The local verdict TRUE is correct but tests only 1+2=3. That fact is implied rather than stated: the text gives 3 as the first actual triangle and lists 1, 3, 6, but never writes 1+2=3. The substantive claim is the abjad list, which matches n(n+1)/2 exactly for n=1..8 once 'kh' is read as 28. The token 'y'' is a corrupted figure label in a noisy OCR line, not a term of the series, and must not be included. No radius or rounding issues arise; this is pure integer arithmetic.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus`: **UNDETERMINED** -- This is the catalogue node of the very same work, so it is a provenance or self-match, not an operator bridge. The title does not show whether the node carries a formalised triangular-number operator that could be transported verbatim.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/rasail_thabit_ibn_qurra`: **FALSE_FRIEND** -- The only link is the shared translator name. Thabit's epistles (amicable numbers, geometry) do not share the polygonal-number operator on the evidence given.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/kitab_al_ukar_theodosius`: **FALSE_FRIEND** -- This is spherical geometry (Theodosius' Sphaerica), not figurate numbers; the shared author name is not a bridge.
- Bridge `heritage:04_optics_mechanics_chemistry/thabit_ibn_qurra_al_harrani_221_288h/kitab_fi_al_qarastun`: **FALSE_FRIEND** -- This is the steelyard balance in mechanics; there is no shared operator.
- Bridge `heritage:03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius`: **FALSE_FRIEND** -- This is Apollonian conics; there is no triangular-number operator.
- Bridge `heritage:03_mathematics/abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/rasail_abi_nasr_mansur_ibn_iraq_ila_al_biruni`: **FALSE_FRIEND** -- These letters concern spherical trigonometry and astronomy, unrelated to figurate numbers.
- Bridge `repo:Foundation-0/bayt-al-hikma`: **FALSE_FRIEND** -- This is the container repository, not a mathematical statement; nothing can be transported.
- Bridge `heritage:03_mathematics/ibn_al_haim_al_ishbili_753_815h/nuzhat_al_nuzzar_fi_ilm_al_ghubar`: **UNDETERMINED** -- Ghubar arithmetic compendia sometimes treat summation of the naturals (jam' al-a'dad al-mutawaliya), which would be the same operator. The title alone does not confirm it.
- Lean target `Nicomachus.tri_list_abjad` (Init-only feasible: True):

```lean
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem Nicomachus.tri_list_abjad : (List.range 8).map (fun n => tri (n+1)) = [1,3,6,10,15,21,28,36] := by decide
```
  Strategy: The statement is a closed computation on small Nat values, so `decide` (or `rfl`) should close it. `#print axioms` is expected to report none, with `rfl` as the axiom-free fallback if `decide` pulls in `propext`.
- Lean target `Nicomachus.tri_first_actual` (Init-only feasible: True):

```lean
theorem Nicomachus.tri_first_actual : tri 1 = 1 ∧ tri 2 = 3 := by decide
```
  Strategy: Kernel evaluation via `decide`, with `⟨rfl, rfl⟩` as an alternative. It encodes the unit as the potential triangle and 3 as the first actual one.
- Lean target `Nicomachus.tri_side_growth` (Init-only feasible: True):

```lean
theorem Nicomachus.tri_side_growth (n : Nat) : tri (n+1) = tri n + (n+1) := rfl
```
  Strategy: This holds definitionally by the equation compiler's structural recursion, so `rfl` closes it.

### gas5-0179 -- Fuat Sezgin (GAS V, mathematics), Geschichte des arabischen Schrifttums V

- Fidelity: **partially_faithful** -- The core claim is faithful. The passage is Sezgin (GAS V, Arabic translation) describing al-Khwarizmi's geometric justification of x^2+10x=39. In the first construction, four rectangles of total area 10x are built on the sides of the square x^2, and four corner squares of total area 4(5/2)^2=25 complete the figure. The OCR has dropped the width 10/4 but kept '٤(…)٢=٢٥'. The large square has area x^2+10x+25=39+25=64 (OCR '٢٩' stands for 39), side 8, and x=8-5=3. In the second construction, two rectangles of area 5x are drawn on adjacent sides and a corner square of side 10/2=5 (area 25) is added, giving 64 and side 8 again. The passage then says that for x^2+21=10x al-Khwarizmi found two positive roots, with a comparison to Indian knowledge. Corrections: (a) the passage does not state the roots 3 and 7 of x^2+21=10x, and the closed formula it announces is lost in the OCR. The phrase 'whose two positive roots are obtained geometrically' overstates what is printed. (b) The terms 'ghayr mu'addala', mal, jidhr and 'adad do not occur in this passage. It uses symbols س, ب, ح and explicitly notes (fn. 1) that al-Khwarizmi wrote in words; these labels are imported. (c) This is secondary scholarship, not al-Khwarizmi's own text. The local check 8-5=3 is trivially true and does not test the operator.
- Own terms: Al-Khwarizmi's words are not quoted in this passage; Sezgin paraphrases them in symbols (س for the unknown). Restated in al-Khwarizmi's own idiom: a mal and ten of its jidhr equal thirty-nine dirhams. Halve the roots to get five, multiply it by itself to get twenty-five, and add it to thirty-nine to get sixty-four. Take its jidhr, eight, and subtract half the roots, five, leaving three: the jidhr of the mal, so the mal is nine. Geometrically, a square (murabba') of side the jidhr is bordered by rectangles (sutuh) of total area ten jidhr. These are completed either by four corner squares of side two-and-a-half or by one corner square of side five, totalling twenty-five, into a great square of area sixty-four and side eight.
- Bare operator: Completing the square. For b,c>0, x^2+bx=c is equivalent to (x+b/2)^2=c+(b/2)^2, whose positive root is x=sqrt(c+b^2/4)-b/2. The first construction uses 4(b/4)^2=(b/2)^2. Instance b=10, c=39: (b/2)^2=25, 39+25=64=8^2, x=8-5=3. Check: 3^2+10*3=39. The passage only asserts that x^2+21=10x has two positive roots; reconstructed, they are 5±sqrt(25-21), i.e. 3 and 7.
- Exact-Q script spec: Use only Fraction and int. Inputs: b=Fraction(10), c=Fraction(39). Steps: (1) w=b/4; corners=4*w*w; the result must equal Fraction(25), and so must (b/2)**2 (the two constructions agree). (2) big=c+corners; the result must equal Fraction(64). (3) Exact square root: s=Fraction(8); check s*s==big and s>0. (4) x=s-b/2; the result must equal Fraction(3). (5) Back-substitute: x*x+b*x==c. (6) Optional reconstruction, not stated in the passage: for x^2+21=10x with h=Fraction(5), d=h*h-21=4, r=2 (r*r==d), the roots are h-r=3 and h+r=7, and each satisfies x*x+21==10*x. Record each check as a boolean in a results dict and print 'TRUE' iff all are True, else 'FALSE' with the failing key; no bare asserts. Expected verdict: TRUE.
- Exact-Q diagnosis: The local verifier returned TRUE, which is correct but weak: it checked only the final subtraction 8-5=3. The strengthened script verifies the whole chain 4(10/4)^2=(10/2)^2=25, 39+25=64=8^2, and 3^2+10*3=39. OCR artefacts to normalise when reading the passage: '٢٩' should be 39; '٢٥٠' should be +25; '٦٤٧ - ٨' should be sqrt64=8; '٨-٥-٣' should be 8-5=3; '٢٥٣٩' should be 25+39. There is no radius-60 or rounding issue.
- Bridge `heritage:03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/al_jabr_wa_al_muqabala`: **TRUE_EXACT_OPERATOR_TRANSFER** -- This is not merely a shared name. The node is the primary work whose canonical worked example (a mal plus ten roots equals 39, completed to 64, root 3) is exactly what Sezgin paraphrases. The same completing-the-square operator and the same numbers can be transported verbatim.
- Bridge `heritage:03_mathematics/abu_bakr_al_karaji_d410h/al_fakhri_fi_al_jabr_wa_al_muqabala`: **UNDETERMINED** -- Al-Fakhri does treat the canonical quadratic types, but the title alone does not establish that the same geometric completion of x^2+10x=39 appears there. The match is driven by the shared phrase 'al-jabr wa al-muqabala'.
- Bridge `heritage:03_mathematics/ghiyath_al_din_omar_khayyam_439_515h/al_jabr_wa_al_muqabala`: **FALSE_FRIEND** -- Khayyam's distinctive operator is solving cubics by intersecting conics. Overlap is only the generic title and genre, with no verbatim-transportable statement about this square completion.
- Bridge `heritage:catalogs_and_indexes/fuat_sezgin_gas_science_master`: **FALSE_FRIEND** -- This is a bibliographic catalogue matched on the author name Sezgin and contains no mathematical operator.
- Bridge `tradition:T1_islamicate_golden_age`: **FALSE_FRIEND** -- This is an umbrella tradition node. No specific operator is identified that could be transported verbatim.
- Bridge `heritage:05_natural_history/fuat_sezgin_gas_geography/full_texts`: **FALSE_FRIEND** -- The match is on the shared author name only; geography volumes contain no quadratic completion.
- Bridge `heritage:01_medicine/fuat_sezgin_gas_medicine/full_texts`: **FALSE_FRIEND** -- The match is on the shared author name only; this is a medical corpus.
- Bridge `heritage:02_astronomy/fuat_sezgin_gas_astronomy/full_texts`: **FALSE_FRIEND** -- The match is on the shared author name only; there is no algebraic completion-of-square operator.
- Lean target `khwarizmi_root_three` (Init-only feasible: True):

```lean
theorem khwarizmi_root_three : 3 * 3 + 10 * 3 = (39 : Nat) := by decide
```
  Strategy: Closed Nat arithmetic evaluated by decide (rfl also works).
- Lean target `khwarizmi_great_square` (Init-only feasible: True):

```lean
theorem khwarizmi_great_square : 4 * (5 * 5) = 4 * 25 ∧ 39 + 25 = (64 : Nat) ∧ 8 * 8 = (64 : Nat) ∧ 8 - 5 = (3 : Nat) := by decide
```
  Strategy: Decide on closed Nat facts. The four corner squares of side 5/2 are encoded scaled by 4: 4*(5/2)^2*4 = 4*(5*5)/4 = 25.
- Lean target `complete_square_ten` (Init-only feasible: True):

```lean
theorem complete_square_ten (x : Nat) : (x + 5) * (x + 5) = x * x + 10 * x + 25 := by simp only [Nat.add_mul, Nat.mul_add]; omega
```
  Strategy: Distribute with Nat.add_mul and Nat.mul_add. omega then closes the linear goal, treating x*x as an atom and normalising x*5 and 5*x to linear terms.

### hind-0071 -- al-Biruni, Tahqiq ma li-l-Hind

- Fidelity: **partially_faithful** -- The core claim is in the passage and was extracted correctly. Biruni reports Aryabhata's first statement as a ratio 'ka-wahid ila thalatha wa sab'at 'ashar juz' min mi'a wa 'ishrin', i.e. 1 : 3 17/120. He says this is less than the seventh, so 3+17/120 < 22/7.

Corrections:
(1) Orientation is reversed. The text reads 'nisbat kull qutr ila dawrihi', i.e. diameter : circumference = 1 : sqrt(10) and 1 : 3 17/120. Stage A wrongly gives dawr : qutr.
(2) Brahmagupta's rule is stated in the passage: square the diameter, multiply by ten, take the root; the circumference is then a surd (asamm). Biruni adds that the result 'comes out larger than what is required' (arjah min al-wajib). The extraction omits this, and it is a checkable claim: sqrt(10) > 22/7.
(3) The Archimedes bounds read in the text 'between ten parts of seventy and eleven of seventy'. This is corrupt. The real bounds are 10/71 < frac < 10/70. The extraction's 'parts of seventy' and 'daqa'iq-style fractions' are not supported by the text.
(4) The size of the deficit is garbled. The text says '[less] by a part of seventeen parts of a seventh'. The exact deficit is 1/840, which is 1/120 of a seventh, not 1/17 of a seventh (1/119).
(5) Unrecovered material:
- Aryabhata's second value ('3 and more than a quarter') and his numbers are blanked in the OCR.
- Pulisa's value 3 + 'qa'z' (abjad: q=100, ayn=70, z=7, so 177) has a lost denominator. It is very likely 1250, giving 3 177/1250.
- Ya'qub ibn Tariq's yojana figures are lost.
(6) Housekeeping: the passage is duplicated by OCR, and its tail begins an unrelated chapter on writing.

The 3 17/120 value coincides with Ptolemy's 3;8,30.
- Own terms: Brahmagupta approximates the circle as follows. Because jidhr al-'ashara is about thalatha wa sub' (3 and a seventh), he takes nisbat al-qutr ila al-dawr as nisbat al-wahid ila jidhr al-'ashara. So the qutr is multiplied by its like (mithlihi), the result by ten, and the jidhr of the total is the dawr. That dawr is asamm (a surd) like jidhr al-'ashara, and it comes out greater than what is due.

Arshimidis confined the excess over three between ten parts of seventy (a seventh) and ten of seventy-one (text corrupt).

Aryabhata's first statement requires the nisba to be as one to three and sab'at 'ashar juz' min mi'a wa 'ishrin. This is less than the sub'.

Pulisa uses one to three and qa'z (177) parts of [1250]. This is also less than the sub', and by more than Aryabhata's value falls short.
- Bare operator: Let r = 3 + 17/120 = 377/120. Then r < 22/7, and 22/7 - r = 1/840 = (1/120)(1/7).

The ordering of the values discussed is 223/71 < 3927/1250 < 377/120 < 22/7 < sqrt(10). In integer form:
- (377/120)^2 < 10, since 142129 < 144000;
- (22/7)^2 < 10, since 484 < 490.
So Brahmagupta's sqrt(10) exceeds the Archimedean upper bound 22/7, which confirms 'arjah min al-wajib'.
- Exact-Q script spec: Use Fraction and int only. On any failure, raise SystemExit with a message (no bare asserts).

Inputs:
- r = Fraction(3) + Fraction(17,120)
- s = Fraction(22,7)
- a = Fraction(3) + Fraction(10,71)
- p = Fraction(3) + Fraction(177,1250)

Steps:
1. Check r < s.
2. Check d = s - r == Fraction(1,840) and d == Fraction(1,7) * Fraction(1,120).
3. Record the literal reading Fraction(1,7) * Fraction(1,17) = Fraction(1,119) != d. Report this as TEXTUAL_MISMATCH, not as a failure.
4. Check a < p < r < s.
5. Check s*s < 10 and r*r < 10, which certifies sqrt(10) > 22/7 > r without any roots.
6. Check s - p > s - r, i.e. Pulisa's value falls shorter of the seventh.

Expected output: main claim TRUE (377/120 < 22/7, deficit 1/840); ordering TRUE; sqrt(10) > 22/7 TRUE; '1/17 of a seventh' wording FALSE as literally read.
- Exact-Q diagnosis: The local verdict TRUE (377/120 < 22/7) is correct and exact: 377*7 = 2639 < 2640 = 22*120. No radius-60 issue arises, because these are pure ratios.

The remaining discrepancies are textual, not arithmetic:
- The stated deficit 'one part of seventeen parts of a seventh' (1/119) does not equal the true deficit 1/840 (1/120 of a seventh). This is likely a scribal or OCR slip, with seventeen substituted for 'mi'a wa 'ishrin'.
- The Archimedes 'eleven of seventy' is corrupt for '[ten] of seventy-one'.
- Pulisa's abjad denominator is lost.
- Bridge `heritage:05_natural_history/abu_al_rayhan_al_biruni_362_440h/tahqiq_ma_li_al_hind`: **FALSE_FRIEND** -- This is the same work and author, but as a bibliographic catalogue node. No pi-ratio or root operator is attested on the archive side, so this is provenance, not operator transfer.
- Bridge `heritage:03_mathematics/abu_yusuf_yaqub_ibn_ishaq_al_kindi_d256h/risalah_fi_istikhraj_al_muamma`: **FALSE_FRIEND** -- This is cryptanalysis (frequency analysis). The only link is the lexical 'Ya'qub'; there is no circle-ratio operator.
- Bridge `heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_tafhim_li_awail_al_tanjim`: **FALSE_FRIEND** -- Shared author only. The node title asserts no 377/120 or sqrt(10) comparison.
- Bridge `tradition:T1_islamicate_golden_age`: **UNDETERMINED** -- An umbrella 'exact operators' node. It may contain pi bounds (e.g. al-Kashi), but the title is too thin to identify the operator.
- Bridge `heritage:03_mathematics/al_biruni_kitab_al_tafhim_li_awail_sinaat_al_tanjim`: **FALSE_FRIEND** -- Duplicate catalogue entry of al-Tafhim. Shared author name, no stated operator.
- Bridge `heritage:03_mathematics/kushyar_ibn_labban_al_jili_d420h/usul_hisab_al_hind`: **FALSE_FRIEND** -- This is Hindu reckoning, including generic square-root extraction. The shared word 'Hind' and generic roots are not the operator 'compare 377/120 with 22/7' or 'sqrt(10) as pi'.
- Bridge `heritage:03_mathematics/muhammad_ibn_musa_al_khwarizmi_164_232h/kitab_al_jam_wa_al_tafriq_hisab_al_hind`: **FALSE_FRIEND** -- Decimal place-value arithmetic. The link is the lexical 'Hind'; there is no circle-ratio statement to transport.
- Bridge `repo:Foundation-0/bayt-al-hikma`: **UNDETERMINED** -- Repository root; it is the destination for the Lean targets, not an operator. The title is insufficient to judge.
- Lean target `hind0071_aryabhata_lt_seventh` (Init-only feasible: True):

```lean
theorem hind0071_aryabhata_lt_seventh : 377 * 7 < 22 * 120 := by decide
```
  Strategy: Nat decide; encodes 377/120 < 22/7 by cross-multiplication.
- Lean target `hind0071_deficit_one_over_840` (Init-only feasible: True):

```lean
theorem hind0071_deficit_one_over_840 : 22 * 120 - 377 * 7 = 1 ∧ 7 * 120 = 840 := by decide
```
  Strategy: Nat decide; shows 22/7 - 377/120 = 1/840 = (1/7)(1/120).
- Lean target `hind0071_literal_seventeenth_reading_false` (Init-only feasible: True):

```lean
theorem hind0071_literal_seventeenth_reading_false : 7 * 17 ≠ 7 * 120 := by decide
```
  Strategy: Nat decide; shows 1/119 is not 1/840, refuting the literal wording.

### pal-iqtisas-0015 -- Ptolemy (Arabic tr.), Kitab al-Iqtisas

- Fidelity: **partially_faithful** -- The checked claim is in the passage: 'qutr al-qamar arba'a wa-sittin li-annaha marra wa-thulth mithl al-thamaniya wa-l-arba'in', i.e. 4/3*48 = 64. The stage-1 reading of the operator is muddled. 48 is not the Moon's diameter and nothing is 'asserted to be a chord 4/3 of its diameter'. The passage has two steps. (1) Counterfactual: if every body subtended the Sun's apparent angle at its mean distance, diameters would be proportional to mean distances. This gives the scale Sun 1210, Moon 48, Mercury 115, Venus 622 1/2, Mars 5040, Jupiter 11504, Saturn 17026, first-magnitude stars 19865 (if contiguous with Saturn's greatest distance) or a round 20000. (2) Actual apparent diameters are fixed fractions of the Sun's: Venus 1/10 (after Hipparchus), Jupiter 1/12 (nisf sudus), Mercury 1/15, Saturn 1/18, Mars and first-magnitude stars 1/20, Moon at mean distance 1 1/3. Multiplying the equal-angle diameters by these angular ratios gives true diameters: Moon 64, Mercury 8, Venus 62, Mars 252, Jupiter 959, Saturn 946, stars 1000 (or not less). Finally the Almagest value, Sun = 5 1/2 Earth diameters (= 1210/220), converts all to Earth diameters. Further corrections: watar here is the verb 'to subtend' (tuwattir zawiya), not a chord-length operator. The stage-1 'Jupiter 1/12 with the Sun's value 1210 scale' conflates the angular fraction with the linear scale. Venus's Earth-diameter value as written (1/4+1/20 = 3/10) does not match 62/220 = 31/110 ≈ 0.2818 as closely as the other entries; 1/4+1/30 = 17/60 would fit better, so a possible scribal variant is flagged. The archive notes 'hizan' at the Saturn line is a typo for juz'an.
- Own terms: For each kawkab at its bu'd awsat, the angle (zawiya) that its qutr subtends (yuwattir) is a known juz' of the angle subtended by qutr al-shams. Sun = 1. Moon = marra wa-thulth. Venus = 'ushr. Jupiter = nisf sudus. Mercury = juz' min khamsata 'ashar. Saturn = juz' min thamaniyata 'ashar. Mars and the fixed stars of the first magnitude = juz' min 'ishrin. If all diameters subtended one and the same angle, the nisab of the aqtar would equal the nisab of the ab'ad wusta. This holds because circumferences, and their radii (which are these distances), are in the ratio of similar arcs (qisiy mutashabiha). On the scale where qutr al-shams = 1210, the equal-angle diameters are 48, 115, 622 1/2, 5040, 11504, 17026, and 19865 or 20000. Each is multiplied by its angular fraction. Hence qutr al-qamar = 48 * (1 + 1/3) = 64, and similarly Mercury ≈ 8, Venus ≈ 62, Mars = 252, Jupiter ≈ 959, Saturn ≈ 946, stars = 1000 (or not less). Since qutr al-shams = 5 1/2 aqtar al-ard, i.e. 1/220 of 1210, dividing by 220 gives the Earth-diameter values: Moon 1/4+1/24, Mercury 1/27, Venus 1/4+1/20, Sun 5 1/2, Mars 1 1/7, Jupiter 4+1/3+1/40, Saturn 4+1/4+1/20, stars 4+1/2+1/20 (or not less).
- Bare operator: Small-angle similarity: linear diameter D_i = k * r_i * a_i, where r_i is the mean distance and a_i the apparent angular diameter. Normalise so that the equal-angle diameter d_i = 1210 * r_i / r_sun (numerically r_i in Earth radii, with r_sun = 1210). Then D_i = d_i * (a_i / a_sun), with a_i/a_sun in {4/3, 1/15, 1/10, 1/20, 1/12, 1/18, 1/20}. Results are rounded to the nearest integer. Earth-diameter units are E_i = D_i / 220, since 1210/220 = 11/2. Exact claim: (4/3)*48 = 64.
- Exact-Q script spec: Use Fraction only. Define d = {Moon:48, Mercury:115, Venus:Fraction(1245,2), Mars:5040, Jupiter:11504, Saturn:17026, Stars:20000}. Define f = {Moon:Fraction(4,3), Mercury:Fraction(1,15), Venus:Fraction(1,10), Mars:Fraction(1,20), Jupiter:Fraction(1,12), Saturn:Fraction(1,18), Stars:Fraction(1,20)}. Define stated = {64, 8, 62, 252, 959, 946, 1000}. For each body compute D = d*f and err = abs(D - stated). Record EXACT if err == 0, ROUNDED if 2*err <= 1, else FAIL. Expected: Moon 64 EXACT; Mars 252 EXACT; Stars 1000 EXACT; Mercury 23/3 ROUNDED (err 1/3); Venus 249/4 ROUNDED (err 1/4); Jupiter 2876/3 ROUNDED (err 1/3); Saturn 8513/9 ROUNDED (err 1/9). Then check Fraction(1210,220) == Fraction(11,2) (EXACT). Compare stated/220 with the text's unit fractions: Moon 16/55 vs 7/24 (err 1/1320); Mercury 2/55 vs 1/27 (err 1/1485); Venus 31/110 vs 3/10 (err 1/55, flag); Mars 63/55 vs 8/7 (err 1/385); Jupiter 959/220 vs 523/120 (err 1/1320); Saturn 43/10 vs 43/10 EXACT; Stars 50/11 vs 91/20 (err 1/220). Report the verdict for each line by printing; do not use bare asserts. Headline verdict: TRUE (4/3*48 == 64 exactly).
- Exact-Q diagnosis: Local verdict TRUE is correct: (4/3)*48 = 64 exactly in Q. No radius-60 or rounding issue affects the headline claim. Among the secondary values, the passage itself marks Mercury, Venus, Jupiter and Saturn as bi-l-taqrib, and all are within 1/2 of the exact product. The Earth-diameter fractions are unit-fraction approximations to D_i/220. The Venus value 1/4+1/20 deviates more (1/55) than the others, which suggests a scribal or tradition variant (e.g. 1/4+1/30) rather than an extraction error.
- Bridge `heritage:05_natural_history/ibn_rustah_wa_al_yaqubi_3rd_century_h/kitab_al_alaq_al_nafisah_wa_kitab_al_buldan`: **FALSE_FRIEND** -- Geography/topography compilation; no operator for scaling diameters by apparent angle and mean distance.
- Bridge `heritage:01_medicine/abu_al_qasim_al_zahrawi_325_404h/kitab_al_tasrif`: **FALSE_FRIEND** -- Surgical/medical encyclopedia; no shared mathematical operator.
- Bridge `tradition:T1_islamicate_golden_age`: **UNDETERMINED** -- Generic umbrella node; the title names no specific operator, so a verbatim transfer of the D = d*(a/a_sun) proportion cannot be assessed.
- Bridge `heritage:05_natural_history/abu_ishaq_al_istakhri_d346h/kitab_masalik_al_mamalik`: **FALSE_FRIEND** -- Routes-and-realms geography; only lexical overlap (kitab).
- Bridge `heritage:05_natural_history/abu_uthman_al_jahiz_160_255h/kitab_al_hayawan`: **FALSE_FRIEND** -- Zoological/literary work; no astronomical proportion operator.
- Bridge `heritage:05_natural_history/ibn_khordadbeh_d300h/kitab_al_masalik_wa_al_mamalik`: **FALSE_FRIEND** -- Itinerary geography; no matching operator.
- Bridge `heritage:05_natural_history/abu_zakariya_ibn_al_awwam_al_ishbili_d580h/kitab_al_filahah`: **FALSE_FRIEND** -- Agronomy treatise; no matching operator.
- Bridge `heritage:05_natural_history/ibn_al_faqih_al_hamadhani_3rd_century_h/kitab_al_buldan`: **FALSE_FRIEND** -- Descriptive geography; no matching operator.
- Lean target `iqtisas_moon_diameter` (Init-only feasible: True):

```lean
theorem iqtisas_moon_diameter : 4 * 48 = 3 * 64 := by decide
```
  Strategy: Cross-multiplied form of (4/3)*48 = 64; closed Nat literal equation decided by kernel evaluation (rfl also works).
- Lean target `iqtisas_exact_twentieths` (Init-only feasible: True):

```lean
theorem iqtisas_exact_twentieths : 5040 = 20 * 252 ∧ 20000 = 20 * 1000 := by decide
```
  Strategy: Mars and first-magnitude stars: 1/20 of the equal-angle diameter is exact; conjunction of Nat equalities by decide.
- Lean target `iqtisas_rounded_diameters` (Init-only feasible: True):

```lean
theorem iqtisas_rounded_diameters : 2 * (15 * 8 - 115) ≤ 15 ∧ 2 * (1245 - 20 * 62) ≤ 20 ∧ 2 * (12 * 959 - 11504) ≤ 12 ∧ 2 * (18 * 946 - 17026) ≤ 18 := by decide
```
  Strategy: Each conjunct says |d_i/n_i - D_i| ≤ 1/2, cleared of denominators (Venus doubled: 622 1/2 = 1245/2). All Nat subtractions are non-negative; decide evaluates Nat.ble on literals.

### pal-shukuk-0005 -- Ibn al-Haytham, Hall shukuk fi Kitab al-Majisti

- Fidelity: **faithful** -- The extraction is substantively faithful. The fourth doubt (Almagest I.10) is in the passage: if the chord of an arc is found, the chord of its half is found, and so is the chord of its double. Arcs increasing by 3 degrees are the doubles of arcs increasing by 1 1/2 degrees, and the half-degree chord is the only remaining requirement. The fifth doubt (I.11) is purely observational and the extraction correctly says it has no computation. The Arabic has OCR corruption: 'ثلاث' should be 'ثلث' (thulth), 'نقص' is spurious, and 'ونصف فتزيّد' is corrupted; this is consistent with 'noisy_ocr'. Corrections: (a) the transliteration 'did'f' should be di'f (pl. ad'af); 'sumut ra's' should be samt al-ra's; the passage names daraja, daqiqa and thaniya. (b) Ptolemy's own phrase 'rakkabna ma'a al-awtar al-ma'luma watar juz' wa-nisf' refers to composing arcs by sum and difference with the 1 1/2-degree chord. Ibn al-Haytham glosses it only through the half/double rule, and the extraction should keep these two apart. (c) 'Arcs which when doubled have a third' means arcs alpha with 2*alpha a multiple of 3 degrees, i.e. alpha in (3/2)Z. (d) The chosen exact check 2*1.5=3 is in the text but trivial; it does not exercise the chord operator.
- Own terms: Ibn al-Haytham, Hall shukuk, doubt 4: idha wujida watar qaws fa-qad wujida watar nisfiha, wa-lazima min dhalika annahu idha wujida watar qaws fa-qad wujida watar di'fiha. Al-qisiyy al-mutazayyida bi-thalathat ajza' thalathat ajza' hiya ad'af al-qisiyy al-mutazayyida bi-juz' wa-nisf juz'. So once the awtar of the arcs at steps of juz' wa-nisf are had, those at steps of three ajza' follow. Since the gharad is the awtar at steps of nisf juz', nothing remains but to find watar nisf juz'. Ptolemy's 'al-qisiyy allati idha ud'ifat kana laha thulth' are the arcs whose double has a third, i.e. is a whole multiple of three ajza'. Doubt 5: repeated noon observations (rasd) of the sun on dairat nisf al-nahar at the two inqilabayn. Its nearest and farthest distances from samt al-ra's return each year to the same daraja, daqiqa and thaniya; no computation is asserted.
- Bare operator: Let Crd_R(theta) = 2R sin(theta/2), with R = 60 in Ptolemy. (1) Doubling: Crd(2theta) = Crd(theta) * sqrt(4R^2 - Crd(theta)^2) / R. (2) Halving: Crd(theta/2)^2 = 2R^2 - R * sqrt(4R^2 - Crd(theta)^2). (3) Grid statement: the map alpha -> 2*alpha sends (3/2)Z (degrees) onto 3Z. In half-degree units, doubling sends 3Z onto 6Z, and the arcs 'which when doubled have a third' are exactly {alpha : 2*alpha in 3Z} = (3/2)Z. (4) Adding the single chord Crd(1/2 degree) to (3/2)Z under arc sum and difference generates (1/2)Z, since gcd(3,1) = 1 in half-degree units; this is the gharad.
- Exact-Q script spec: Use Fraction and int only. Each check appends a (name, bool) pair; the script prints TRUE iff all pass, with no bare asserts. (1) Fraction(2)*Fraction(3,2) == Fraction(3). (2) For k in range(0,121), i.e. arcs up to 180 degrees: s = Fraction(3,2)*k; check 2*s == 3*k and (2*s).denominator == 1 and int(2*s) % 3 == 0. (3) Surjectivity: for every m in range(0,361,3), check that Fraction(m,2) lies in the (3/2)-grid, i.e. (Fraction(m,2)/Fraction(3,2)).denominator == 1. (4) Half-degree generation: in half-degree units, 1 = 1*1 - 0*3 trivially, so every n in range(0,721) equals 3*q + r with r in {0,1,2}, reachable by adding r half-degree steps; check via divmod. (5) Operator check on a Pythagorean chord with R = 60, D = 2R = 120: c = 72, d = 96. Check c*c + d*d == D*D. Doubled chord c2 = Fraction(c*d, 60) == Fraction(576,5); check c2**2 + Fraction(168,5)**2 == D*D. Half chord: h2 = 2*60*60 - 60*d == 1440, and D*D - h2 == 12960. Check that doubling the half recovers c: integer sqrt of 1440*12960 is 4320, verify 4320*4320 == 1440*12960, then Fraction(4320,60) == 72. Expected verdict: TRUE on all checks.
- Exact-Q diagnosis: The local verdict is TRUE and correct, but the claim tested, 2*1.5 = 3, is a tautology. It does not exercise the chord half/double operator the passage invokes. The literal '1.5' should be encoded as Fraction(3,2). There is no transcription, rounding or radius-60 issue for the stated claim. The substantive content is the half/double chord identities at R = 60; it is now checked exactly on the rational Pythagorean instance c = 72, d = 96 (Crd(2theta) = 576/5, Crd(theta/2)^2 = 1440). The fifth doubt carries no checkable numerical claim.
- Bridge `heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus`: **UNDETERMINED** -- This is the same work as the passage, but the node title is only a catalogue entry. Nothing shows that the node formalizes the chord half/double operator or the (3/2)Z -> 3Z grid statement, so no verbatim transport can be confirmed.
- Bridge `heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus_wa_al_rasail`: **UNDETERMINED** -- Same author and same work plus epistles, but the title alone gives no operator content. Operator identity cannot be verified.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/maqalah_fi_surat_al_kusuf`: **FALSE_FRIEND** -- Only the author is shared. The eclipse-image (camera obscura) optics treatise has no chord-doubling or chord-table operator.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir`: **FALSE_FRIEND** -- Only the author is shared. The Optics deals with vision and reflection geometry, not the Almagest chord half/double rule.
- Bridge `tradition:T1_islamicate_golden_age`: **UNDETERMINED** -- This is a generic tradition bucket ('Exact Operators') whose title is truncated. It names no specific operator, so a chord-table identity cannot be matched.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir_optics`: **FALSE_FRIEND** -- This is a duplicate Optics node; only the author is shared and there is no chord operator.
- Bridge `heritage:01_medicine/abu_al_walid_ibn_rushd_wa_ibn_zuhr/kitab_al_kulliyyat_fi_al_tibb_wa_al_taysir`: **FALSE_FRIEND** -- This is a medical compendium; the match is a lexical or period coincidence with no mathematical operator.
- Bridge `heritage:01_medicine/ali_ibn_ridwan_al_misri_d453h/al_kitab_al_nafi_fi_kayfiyyat_talim_sinaat_al_tibb`: **FALSE_FRIEND** -- This is medical pedagogy by an Egyptian contemporary; there is no shared operator.
- Lean target `shukuk4_double_of_three_halves` (Init-only feasible: True):

```lean
theorem shukuk4_double_of_three_halves : 2 * 3 = 3 * 2 := by decide
```
  Strategy: Encodes 2 * (3/2) = 3/1 by integer cross-multiplication (2*3*1 = 3*2); closed by decide.
- Lean target `shukuk4_double_grid` (Init-only feasible: True):

```lean
theorem shukuk4_double_grid (k : Nat) : 2 * (3 * k) = 6 * k := (Nat.mul_assoc 2 3 k).symm
```
  Strategy: In half-degree units, doubling arc 3k (=k*1.5 deg) gives 6k (=k*3 deg). The proof term is Nat.mul_assoc reversed, with 2*3 reducing definitionally to 6. Core Nat lemma only; no propext or Classical.
- Lean target `shukuk4_double_grid_mod3_bounded` (Init-only feasible: True):

```lean
theorem shukuk4_double_grid_mod3_bounded : ∀ k, k < 121 → (2 * (3 * k)) % 6 = 0 := by decide
```
  Strategy: This is a bounded universal over Nat, decided via core's Nat.decidableBallLT instance: arcs at 1.5-degree steps up to 180 degrees double to 3-degree multiples (6 half-degree units).

### pal-shukuk-0011 -- Ibn al-Haytham, Hall shukuk fi Kitab al-Majisti

- Fidelity: **partially_faithful** -- The two numerical ratio claims (Mas'ala 5) are transcribed correctly from the passage: 3144 : 327½ said to equal 60 : 6¼, and 3122½ : 247½ said to equal 60 : 4;46. Corrections: (1) Ibn al-Haytham does not 'correct' Ptolemy's ratios. He defends them, saying there is no error by Ptolemy, and that any fault is a copyist's error (ghalat fi al-naskh) in his copy or its exemplar. (2) The extraction's exact_check covers only the first ratio and silently treats the second as equally exact. It is not: 3122½ : 247½ = 60 : 4;45,20,53..., which rounds to 4;45, not 4;46. (3) No chord (watar) occurs. Mas'ala 6 concerns perpendicular arcs (qaws qa'ima) on the ecliptic versus the moon's inclined circle at the eclipse limits (hudud al-kusuf). It also mentions a ratio 1 : 11½ whose location Ibn al-Haytham says he cannot identify; there is no checkable number there. (4) 'falak al-khari al-markaz' should read kharij al-markaz. (5) Mas'ala 7 (two retrogradations = two subtractive equations, ta'dil naqis) is qualitative: the epicycle retrogradation is visible because its subtractive equation exceeds the eccentric's forward transport. It contains no exact numerical claim. Text quality: noisy OCR, but the numerals are clear.
- Own terms: Mas'ala 5. (a) The nisba of 3144 to 327 and a half (nisf) is the nisba of 60 to 6 and a quarter (rub'). The two nisbas are sahiha and mutanasiba. (b) The nisba of 3122 and a half to 247 and a half is the nisba of 60 to 4 ajza' and 46 daqa'iq. These two nisbas are also said to be sahiha mutanasiba.
- Bare operator: Proportion test a:b = c:d, i.e. a·d = b·c over Q. (a) a=6288/2, b=655/2, c=60, d=25/4: a·d = b·c = 19650, so the identity holds exactly; both ratios equal 48/5. (b) a=6245/2, b=495/2, c=60, d=286/60: a·d = 446517.5/30 ≈ 14883.9 but b·c = 14850, so the claim is false as an exact identity. The exact fourth term is 60·495/6245 = 5940/1249 = 4;45,20,53,... It lies strictly between 4;45 and 4;46, below the midpoint, so correct rounding to minutes gives 4;45. The stated 4;46 is off by about 0;0,39.
- Exact-Q script spec: Use Fraction only. (1) a1=Fraction(3144), b1=Fraction(655,2), d1=Fraction(25,4). Check a1*d1 == b1*60 and that both a1/b1 and 60/d1 equal Fraction(48,5). Expected: TRUE. (2) a2=Fraction(6245,2), b2=Fraction(495,2), d2=4+Fraction(46,60). Compute x=60*b2/a2, which gives 5940/1249. Report eq = (a2*d2 == b2*60); expected False. Report Fraction(285,60) < x < Fraction(286,60); expected True. Report x < Fraction(571,120), i.e. x rounds to 4;45; expected True. Report diff = d2 - x = 1/1499 in degrees, about 0;0,39. Expand x sexagesimally by repeated integer division: 4;45,20,53,... Print each verdict as a string, with no assert statements. Final verdict: claim (a) exact-TRUE; claim (b) FALSE-exact, approximate to within one minute but misrounded.
- Exact-Q diagnosis: The local TRUE verdict concerns only the first ratio and is correct: 3144/327½ = 60/6¼ = 48/5. The second ratio was never checked, and it is not exact: the true value is 60:4;45,21 versus the stated 4;46. This is a sexagesimal rounding or transmission issue, not a radius-60 issue, since both sides are already normalised to 60. Possible readings: a copyist's figure (Ibn al-Haytham himself blames copyists), Ptolemy's or Hipparchus's own computational rounding, or a variant reading of 247½. In any case the passage's assertion 'sahihatan mutanasibatan' is only approximately true for (b).
- Bridge `heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus`: **FALSE_FRIEND** -- Same author, but a different work: al-Shukuk is Ibn al-Haytham's critique of Ptolemy, not this Hall shukuk on the Majisti. The title carries no proportion-check operator that could be transported.
- Bridge `heritage:02_astronomy/al_hasan_ibn_al_haytham_354_430h/al_shukuk_ala_batlamyus_wa_al_rasail`: **FALSE_FRIEND** -- The overlap is only author name and the word shukuk. No shared exact operator is identifiable.
- Bridge `heritage:06_encyclopedias_institutions/abu_al_qasim_said_ibn_ahmad_al_andalusi_d462h/kitab_tabaqat_al_umam`: **FALSE_FRIEND** -- A biographical-doxographical work with no ratio or sexagesimal operator.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/maqalah_fi_surat_al_kusuf`: **FALSE_FRIEND** -- It shares the word kusuf, but that work treats the optical image of an eclipse through an aperture. It does not treat eclipse limits or ratio checks.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir`: **FALSE_FRIEND** -- Optics; the only overlap is the author's name.
- Bridge `tradition:T1_islamicate_golden_age`: **FALSE_FRIEND** -- A generic umbrella node. A shared tradition label is not a shared operator.
- Bridge `heritage:04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/kitab_al_manazir_optics`: **FALSE_FRIEND** -- A duplicate optics node; the only overlap is the author's name.
- Bridge `heritage:01_medicine/abu_al_walid_ibn_rushd_wa_ibn_zuhr/kitab_al_kulliyyat_fi_al_tibb_wa_al_taysir`: **FALSE_FRIEND** -- Medicine; there is no mathematical overlap.
- Lean target `shukuk_ratio1_exact` (Init-only feasible: True):

```lean
theorem shukuk_ratio1_exact : (3144 * 2) * 25 = (60 * 4) * 655 := by decide
```
  Strategy: Encode 3144/(655/2) = 60/(25/4) by cross-multiplication over Nat; both sides equal 157200. Proved by decide (kernel Nat literals), so no axioms are used.
- Lean target `shukuk_ratio1_is_6_15` (Init-only feasible: True):

```lean
theorem shukuk_ratio1_is_6_15 : 60 * 655 * 4 = 25 * 2 * 3144 := by decide
```
  Strategy: The fourth term 60·(655/2)/3144 = 25/4 = 6;15, by cross-multiplication; both sides equal 157200. Proved by decide.
- Lean target `shukuk_ratio2_not_exact` (Init-only feasible: True):

```lean
theorem shukuk_ratio2_not_exact : 6245 * 286 ≠ 3600 * 495 := by decide
```
  Strategy: 6245/495 = 3600/286 would mean 3122½:247½ = 60:4;46. The two sides are 1786070 and 1782000, so the equation fails. Proved by decide on Nat.

### zilal-0059 -- al-Biruni, Ifrad al-maqal fi amr al-zilal

- Fidelity: **partially_faithful** -- Two errors in the first pass. (1) The multiplier 119 does not appear in the passage. The OCR reads 'فى مائة وتسعة وصمسين', i.e. mi'a wa tis'a wa [kh]amsin = 159. The divisor 'على وستة عشر' has a dangling 'و', so a number word may be missing and the divisor (16?) is itself uncertain. The second Indian rule (multiply by 10, divide by 3, giving the ta'dil nahar of al-Jawza') is correctly reported. (2) The proportion is mis-stated. Corrected, it reads: jayb ta'dil al-nahar of the degree is to jayb its matali' fi al-falak al-mustaqim as zill al-istiwa' of the town is to the zill al-istiwa' at a latitude equal to tamam al-mayl al-a'zam. The Arabic 'الى تمام الميل الأعظم ... فى العرض الذى يساوى الميل الأعظم' has dropped the words 'ظل' and 'تمام'. Only this reading is geometrically correct. The first pass also omits the passage's main checkable content: the 'bi-l-tahqiq' (properly computed) table for latitude 24 degrees, which is legible. Its readings are: zill al-istiwa' = 5;21 digits (OCR 'كا و', missing the 'ه'); separate ta'dil of al-Hamal 5;10, of al-Thawr 4;15 ('د يه'), of al-Jawza' 1;47 ('امد'); cumulative values 9;25 and 11;12 ('ط كح' and 'يا يب'); matali' 22;40, 25;39 and 30;29. The Indian-rule values (matali' 22;34, 25;33, 30;26) are partly legible. The local verdict TRUE for 119/16 = 7.4375 is tautological: it checks a constant the passage does not contain, so it carries no evidential weight.
- Own terms: The equation of daylight is derived from shadows. For any degree of the ecliptic, the nisba of jayb ta'dil nahar al-daraja to jayb its matali' in the right sphere (al-falak al-mustaqim) equals the nisba of zill al-istiwa' in the town to zill al-istiwa' at the latitude equal to tamam al-mayl al-a'zam. The proof runs by al-musawat (equality of ratios) through two steps on the quadrant of falak al-buruj. First, jayb ta'dil of the degree : jayb ta'dil of the solstice (al-munqalib) = zill mayl al-daraja : zill al-mayl al-a'zam. Second, that zill ratio equals jayb al-matali' : jayb al-rub' (the sine of a quadrant). Biruni then computes exact values bi-l-tahqiq for latitude 24 juz', where zill al-istiwa' = 5;21 asabi'. The ta'dil nahar values are al-Hamal 5;10, al-Thawr 4;15 (cumulative 9;25) and al-Jawza' 1;47 (cumulative 11;12). The matali' are 22;40, 25;39 and 30;29. He then reports Brahmagupta's Khandakhadyaka (Zij al-Arkand) as approximate rules (bi-l-taqrib, since shadows are proportional to the jayb of arcs, not to the arcs themselves). The first rule multiplies the zill al-istiwa' by 159 and divides by 16(?) to give ta'dil nahar al-Hamal. The second multiplies the zill by 10 and divides by 3 to give that of al-Jawza'. These rules yield matali' of about 22;34, 25;33 and 30;26.
- Bare operator: Notation: φ is the latitude, ε the obliquity, λ the ecliptic longitude, α(λ) its right ascension, δ(λ) its declination, and Δ(λ) the ascensional difference. From sin Δ = tan φ tan δ and tan δ = tan ε sin α it follows that sin Δ(λ) / sin α(λ) = tan φ / tan(90°−ε) = tan φ·tan ε. Equivalently, sin Δ(λ) = sin Δ(90°)·sin α(λ). Numerical content (sexagesimal, degrees) for φ = 24°: the oblique ascension is OA_k = RA_k − Δ_k, with RA = 27;50, 29;54, 32;16 and Δ = 5;10, 4;15, 1;47. This gives OA = 22;40, 25;39, 30;29, and ΣΔ = 11;12 = 90 − ΣOA. The Indian rules are linear maps of the gnomon-12 shadow s, giving Δ_Aries ≈ c·s and Δ_Gemini ≈ (10/3)·s (in vinadi-type units). The constant c reads 159/16 ≈ 10 in the OCR.
- Exact-Q script spec: Use Fraction and int only; report every check through an explicit if/print verdict, never a bare assert.

Define sex(d, m) = Fraction(d) + Fraction(m, 60).

(a) Biruni's exact table:
- RA = [sex(27,50), sex(29,54), sex(32,16)]; D = [sex(5,10), sex(4,15), sex(1,47)].
- Check RA[k] − D[k] == [sex(22,40), sex(25,39), sex(30,29)][k] for each k.
- Check D[0]+D[1] == sex(9,25) and sum(D) == sex(11,12).
- Check sum(RA) == 90 and sum(OA) + sum(D) == 90.
- Expected verdict: TRUE (in arc-minutes: 1670−310=1360, 1794−255=1539, 1936−107=1829, 310+255+107=672, 1360+1539+1829=4728, 4728+672=5400).

(b) Indian-rule table:
- OA' = [sex(22,34), sex(25,33), sex(30,26)].
- D' = RA − OA' gives 5;16, 4;21, 1;50, with ΣD' = 11;27 = 90 − ΣOA' (1354+1533+1826 = 4713).
- Expected verdict: TRUE as internal arithmetic. Flag it as OCR-dependent.

(c) Shadow rounding:
- Enclose tan 24° by rational Taylor bounds on sin and cos with a rational π enclosure.
- Check that 12·tan24° lies in [sex(5,20)+1/120, sex(5,21)+1/120), i.e. that it rounds to 5;21. Expected TRUE (12 tan 24° = 5.3428...).

(d) Constant check:
- Compare 159/16 with 10. The difference is 1/16, so it is not exact; report the verdict as 'approximation constant, divisor uncertain'.
- Do not test 119/16, which is absent from the passage.
- Exact-Q diagnosis: The local TRUE is vacuous. It compared 119/16 with its own decimal expansion. The constant 119 is an extraction error: the OCR 'مائة وتسعة وصمسين' gives 159 (صمسين = خمسين). The divisor 'على وستة عشر' shows a lacuna, so the Indian factor cannot be fixed from this OCR alone. The meaningful exact claims in the passage are the sexagesimal table at φ = 24°. Its arithmetic closes exactly: RA − Δ = OA for each sign, and ΣΔ + ΣOA = 90°. This holds once the OCR corruptions are corrected, including 'بج' → 5;10 and 'ط كح' → 9;25. The 'بج' → 5;10 restoration is itself inferred from the table's internal consistency.
- Bridge `heritage:03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal`: **UNDETERMINED** -- This is a catalogue node for the very work this passage comes from: a self-match, not an operator transfer. The title states no operator, so transportability cannot be judged.
- Bridge `heritage:02_astronomy/abu_al_rayhan_al_biruni_wa_muasiruh/al_rasail_al_mutafarriqah_fi_al_haiah`: **FALSE_FRIEND** -- The only shared element is the author's name. No ascensional-difference or shadow operator is identified.
- Bridge `heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydanah_fi_al_tibb`: **FALSE_FRIEND** -- Pharmacology; it shares only the author name.
- Bridge `heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/istiab_al_wujuh_fi_sanat_al_asturlab`: **FALSE_FRIEND** -- Astrolabe construction is a different operator (stereographic projection), and the match rests on the author name alone.
- Bridge `tradition:T1_islamicate_golden_age`: **UNDETERMINED** -- This is a generic tradition umbrella. The title is too thin to identify any specific operator.
- Bridge `heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_athar_al_baqiyah`: **FALSE_FRIEND** -- Chronology and calendars; the match rests on the author name only.
- Bridge `heritage:02_astronomy/abu_al_rayhan_al_biruni_362_440h/al_qanun_al_masudi`: **FALSE_FRIEND** -- The Qanun does treat ascensional difference, but the node title names no operator. The lexical match rests only on the author name, so verbatim transport is not established.
- Bridge `heritage:01_medicine/abu_al_rayhan_al_biruni_362_440h/kitab_al_saydana`: **FALSE_FRIEND** -- Pharmacology; it shares only the author name.
- Lean target `biruni_zilal_lat24_oblique_ascensions` (Init-only feasible: True):

```lean
theorem biruni_zilal_lat24_oblique_ascensions : (27*60+50) - (5*60+10) = 22*60+40 ∧ (29*60+54) - (4*60+15) = 25*60+39 ∧ (32*60+16) - (1*60+47) = 30*60+29 := by decide
```
  Strategy: Closed Nat arithmetic in arc-minutes; decide (or rfl on each conjunct).
- Lean target `biruni_zilal_lat24_quadrant_closure` (Init-only feasible: True):

```lean
theorem biruni_zilal_lat24_quadrant_closure : (5*60+10) + (4*60+15) = 9*60+25 ∧ (5*60+10) + (4*60+15) + (1*60+47) = 11*60+12 ∧ (22*60+40) + (25*60+39) + (30*60+29) + (11*60+12) = 90*60 := by decide
```
  Strategy: Closed Nat arithmetic; decide.
- Lean target `biruni_zilal_indian_rule_closure` (Init-only feasible: True):

```lean
theorem biruni_zilal_indian_rule_closure : (22*60+34) + (25*60+33) + (30*60+26) + (11*60+27) = 90*60 ∧ (27*60+50) - (22*60+34) = 5*60+16 ∧ 159*1 ≠ 10*16 ∧ 160 - 159 = 1 := by decide
```
  Strategy: Closed Nat arithmetic; decide. It records that 159/16 differs from 10 by exactly 1/16, via cross-multiplication.

## Top 3 pure-Init Lean 4 targets (frontier cross-ranking)

1. **ikhwan_amicable_220_284** (gas5-0278) -- This is the most historically distinctive claim: the amicable pair runs through Thabit ibn Qurra's rule and the Ikhwan al-Safa'. It is locally verified and fully exact. The definition is reusable, and the same properDivSum can also prove the perfect numbers 6, 28 and 496 by decide. Both directions plus the abundant/deficient classification are checked, not just one sum.

```lean
def properDivSum (n : Nat) : Nat := ((List.range n).filter (fun d => decide (0 < d) && n % d == 0)).foldl (· + ·) 0

set_option maxRecDepth 20000 in
theorem ikhwan_amicable_220_284 : properDivSum 220 = 284 ∧ properDivSum 284 = 220 ∧ 220 < properDivSum 220 ∧ properDivSum 284 < 284 := by decide

-- explicit fallback matching the reported list of ajza' of 220 and 284
theorem ikhwan_parts_220 : 1+2+4+5+10+11+20+22+44+55+110 = 284 ∧ 1+2+4+71+142 = 220 := by decide
```
   Strategy: Kernel evaluation of a closed Nat computation by `decide`. Raise maxRecDepth if the kernel needs it. Do not use native_decide, because it adds the Lean.ofReduceBool axiom. The explicit-sum fallback is a trivial `decide`. Both proofs should leave `#print axioms` empty. Own terms: majmu' ajza' (the sum of the aliquot parts) of 220 is 284, so 220 is za'id (abundant). The ajza' of 284 sum to 220, so 284 is naqis (deficient). Together they are the mutahabban (amicable) pair. Bare operator: s(n) = σ(n) − n, with s(220) = 284 and s(284) = 220. Fidelity: the extraction's labels are correct, since 284 > 220 and 220 < 284. This is secondary scholarship (Sezgin) reporting the Ikhwan al-Safa', so cite it as a report. Exact-Q spec: sum the divisors of 220 and of 284 by int trial division and compare with ==. Expected verdict: TRUE for both directions.

2. **biruni_ptolemaic_pi_lt_22_7** (hind-0071) -- This is a distinctive al-Biruni comparison of the Ptolemaic and Archimedean values. It is exact and tiny to prove, and the 1/840 gap makes it a good audit witness. It ranks below the amicable pair because it is a single numeric inequality with no reusable definition.

```lean
theorem biruni_ptolemaic_pi_lt_22_7 : (3*120+17)*7 < 22*120 ∧ 22*120 - (3*120+17)*7 = 1 ∧ (3*3600+8*60+30)*120 = (3*120+17)*3600 := by decide
```
   Strategy: Cross-multiply the rationals and close with `decide` on Nat literals; no axioms are needed. 3 + 17/120 = 377/120, and 377·7 = 2639 < 2640 = 22·120, so the gap is exactly 1/840. The third conjunct identifies 377/120 with the sexagesimal 3;8,30 (Ptolemy's value) via 11310·120 = 377·3600. Own terms: nisbat al-muhit ila al-qutr is as 3 and 17 parts of 120, which is less than 3 and a seventh. Exact-Q spec: Fraction(3)+Fraction(17,120) < Fraction(22,7). Expected verdict: TRUE, with difference Fraction(1,840). Do not claim any bound on π itself, since that needs an enclosure outside pure Init. The sqrt(10) part of the passage is not formalised.

3. **nicomachus_doublings_sum** (nicomachus-0007) -- This lifts a locally verified instance to a genuine general theorem with an axiom-free inductive proof. It is the lemma underlying Euclid's and Thabit's perfect- and amicable-number rules, so it pairs naturally with rank 1. It is less distinctive than an Arabic-specific claim because it is Greek in origin, transmitted through Thabit's translation.

```lean
def dblSum : Nat → Nat
  | 0 => 0
  | n+1 => dblSum n + 2^n

theorem nicomachus_doublings_sum (n : Nat) : dblSum n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show dblSum k + 2^k + 1 = 2^(k+1)
    rw [Nat.add_right_comm, ih, Nat.pow_succ, Nat.mul_two]

theorem nicomachus_256 : dblSum 8 + 1 = 256 ∧ 1+2+4+8+16+32+64+128 = 256 - 1 := by decide
```
   Strategy: The general theorem is proved by structural induction with explicit rewrites. In the step case the goal unfolds to dblSum k + 2^k + 1. Nat.add_right_comm turns this into dblSum k + 1 + 2^k. The induction hypothesis then gives 2^k + 2^k, which matches 2^k·2 = 2^k + 2^k by Nat.pow_succ and Nat.mul_two. Avoid simp and omega, which may introduce propext. The textual instance (doublings up to 256) is closed by `decide`. Own terms: the sum of the ad'af (doublings) from the unit up to what precedes 256 is 256 less one. Bare operator: Σ_{i<n} 2^i = 2^n − 1, stated additively to avoid Nat truncated subtraction. Exact-Q spec: int sum of 2**i for i in range(8) == 255. Expected verdict: TRUE.

Programme notes: 1. Fidelity: the Arabic passages were not included in this ranking batch, so each extraction's fidelity is accepted provisionally from the audited first pass. Re-read the source passages before merging. gas5-0278 is secondary scholarship and should be cited as Sezgin's report of the Ikhwan al-Safa'.

2. Bridge verdicts: no interposition matches were supplied for these hits. Record none, and do not infer bridges from shared vocabulary.

3. Runner-up mafatih-0048 (al-Khwarizmi al-Katib): it generalises cleanly to 2·T(n) = n(n+1), giving the identity T(n) + T(n+1) = (n+1)². Prove it with an inductive tri : Nat → Nat and explicit rewrites. It is a good fourth target.

4. pal-shukuk-0011 is worth a dedicated audit. The first ratio is exact (3144·6.25 = 19650 = 60·327.5). The second is not: 60·247.5/3122.5 = 5940/1249 = 4;45,21…, not 4;46. The stated value is therefore rounded, which is plausibly the content of Ibn al-Haytham's doubt. The local TRUE checked only the first ratio. Re-run it with Fractions, using 6245/2 for 3122.5, 495/2 for 247.5 and 286/60 for 4;46. The expected verdict for the second ratio is FALSE (inexact), and a Lean witness would be 60·495·60 ≠ 286·6245.

5. Excluded hits:
- pal-shukuk-0005 (2·1.5 = 3) and nicomachus-0036 (1 + 2 = 3) are trivial arithmetic.
- zilal-0059 has no checkable claim. 119/16 = 7.4375 is mere evaluation, and the procedure's intended comparison is missing from the extraction.
- gas5-0179 is better formalised from the primary al-Khwarizmi text. The statement x = 3 → x² + 10x = 39 is decide-trivial; uniqueness of the positive root over Nat is the more meaningful target.
- pal-iqtisas-0015 (4/3·48 = 64) is exact but low-distinctiveness.

6. All proposed proofs avoid native_decide, simp and omega so that `#print axioms` stays empty.

Lean statements above are proposals from the frontier model; they have not been compiled in this pilot.

## Spend ledger

| stage | model | batch | ok/total | input | cache write | cache read | output | USD |
|---|---|---|---|---|---|---|---|---|
| stage1 | claude-haiku-5-5 | `msgbatch_01TVLCPCzbaUxjCg7D5mRDnR` | 120/120 | 222099 | 3119 | 371161 | 102637 | 0.038815 |
| stage3 | claude-opus-5-5 | `msgbatch_01K7qvwvvWpD1kn9gLEucCQ4` | 11/11 | 39799 | 3196 | 16281 | 75597 | 0.845186 |

Total 0.884001 USD (exact Fraction accounting, batch 50% applied; cache write 1.25x, read per-model multiplier). Cap 10.00 USD.

## Caveats

- al-Kashi, al-Karaji, al-Buzjani, Ibn 'Iraq, al-Kindi and Khayyam have no primary full text in this corpus (their folders hold catalogs/PDF pointers only); they are reached only through Sezgin's GAS V/VI secondary passages.
- Several primary texts are OCR (al-Qanun al-Mas'udi especially); chunks were gated by an Arabic-word ratio >= 0.55.
- Exact-Q verifies the arithmetic of the claim as the fast-tier model encoded it; a TRUE does not by itself prove the passage states it. Stage 3 audits fidelity for the frontier set only.
- Interposition is a lexical gate; bridge truth is decided only by the Stage 3 Law-5 audit.
