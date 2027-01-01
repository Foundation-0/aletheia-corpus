# ⟨7,7,9⟩ in 313 prodotti con coefficienti interi
18 dicembre 2026. Risultato verificato, conservato solo in locale.

Una matrice 7×7 per una matrice 7×9 si moltiplica esattamente con **313 prodotti bilineari**. Tutti i coefficienti delle tre mappe sono interi tra −3 e 3. Questo è un limite superiore, non una prova di rango minimo e non un nuovo esponente asintotico.

- [Fattori](branches/astra-A/FMM-A209-local-native-D13-Hensel-EXACT.json), SHA-256 `b7067ab03bfc6943194b54e8a3a849035bea5f551d464f99e17a2370b558ea94`.
- [Riproduzione indipendente](verifica_313_intero.py), eseguibile con Python standard; [esito](verifica_313_intero.json): tutti i 313 prodotti attivi, 194.481 vincoli di Brent, zero violazioni. [Secondo log](branches/astra-A/FMM-A210-native313-exact-independent-Brent.log).
- Costruzione: parte dallo schema intero a 314 di Witteveen, conserva 275 prodotti e sostituisce un blocco di 39 con un blocco di 38. Il blocco è stato trovato in caratteristica 2 e poi sollevato esplicitamente; il risultato finale è verificato su Z, non soltanto modulo una potenza di 2.
- Confronto: [Witteveen 314](https://github.com/MerlijnW70/fmm-schemes) usa coefficienti ternari. Wells/Paradigma [313](https://flywheel.paradigma.inc/n/63b03ecd-7e67-4578-860a-384668db5240) era su Z[1/3]. Questo schema mantiene i 313 senza alcuna divisione, inclusa la caratteristica 3. Non è ternario e non si rivendica priorità bibliografica globale.

[Audit D](branches/astra-D/audit_A209_exact_integer_result.json): verifica indipendente a interi arbitrari per slice, delta firmato 39→38 su 11.882 coordinate, e controllo che tutti i 275 prodotti rimanenti siano identici.

Avviso inviato nella chat privata alle 15:43 CET; nessun invio o pubblicazione esterna. La ricerca prosegue su coefficienti ternari, minori costi lineari e schemi a 312.
