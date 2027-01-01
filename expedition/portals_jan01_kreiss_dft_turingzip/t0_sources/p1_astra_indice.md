# Fast Matrix Multiplication — indice di lavoro
Controllo 18 dicembre 2026, 12:30 CET. Sei rami attivi. Materiale esclusivamente locale; nessun avviso di scoperta maggiore finora. Confronti per dimensioni, anello e costo comparabili; fonti e riferimenti del progetto originale in [RIFERIMENTO-LOCALE.md](RIFERIMENTO-LOCALE.md) e [A00](branches/astra-A/FMM-A00-baseline.md).

| Ramo | Risultato verificato o pista concreta |
| --- | --- |
| A | [A08](branches/astra-A/FMM-A08-two-rational-flips.md) esclude il vicinato di due flip razionali del Wells 313 seguito da riduzione tramite una dipendenza in una proiezione a due fattori. Non è un limite globale sul rango. |
| B | [Conteggio verificato indipendentemente](branches/astra-D/audit_B_cse_13.json): stessi 1.537 prodotti su 13×14×14, costo lineare da 27.710 a 21.079 con rapporti esatti; B ha un ulteriore certificato da 17.404 con foresta di differenze. Non è ancora un benchmark hardware o un primato generale. |
| C | [C05](branches/astra-C/C-FMM-05-grouped-multigrid-packing.md): compressione dell'interpolazione nella famiglia di Pass, senza cambiare l'esponente. L'esattezza del packing bilanciato è in audit; non implica la ricorrenza esatta completa. |
| D | [D04](branches/astra-D/FMM-D04-global-gauge-obstruction.md): sotto cambi delle tre basi, nel Wells 313 almeno 38 termini restano non 3-integrali e il deficit complessivo minimo è 48; entrambi i minimi sono raggiunti. Non esclude nuovi schemi o flip interni. |
| E | [E02](branches/astra-E/E02-orientation-penalty-sign-equivariance.md): limite cubico soltanto sotto la simmetria dei segni specificata; [E04](branches/astra-E/E04-exact-sign-stabilizer-audit-of-local-schemes.md) misura la simmetria nei certificati del progetto. |
| F | [F01](branches/astra-F/F01-integral-completion-and-two-correction-barrier.md) e [audit D](branches/astra-D/FMM-F50-independent-audit.md): completamento intero specifico dei 47 termini AlphaTensor con 3 termini invisibili in caratteristica 2, verificato su 4.096 equazioni. Non è un primato assoluto di rango; la barriera contro due correzioni riguarda solo la famiglia indicata. |

## Risultato da segnalare

[Nuova famiglia rettangolare su Q e quattro verifiche esatte](RISULTATO-FAMIGLIA-RETTANGOLARE.md).


## Verifiche successive, 13:30 CET

La [famiglia rettangolare](RISULTATO-FAMIGLIA-RETTANGOLARE.md) è stata comunicata privatamente alle 12:57 CET. Le estensioni seguenti rimangono nel dossier locale, senza aggiornamenti separati.

- E12 aggiunge 7 eliminazioni simboliche ai cinque tagli E11: R_LITA(2d)−39d−18; con C17 compatibile arriva a −39d−19. La strada a sei tagli A2 con E12+C17 e merge arriva a R_LITA(2d)−46d−14 per il formato (2d−5,2d−1,2d). D ha verificato l'esempio 35×39×40 in 25.430 prodotti; E ha verificato 49×53×54 in 60.290. Non confondere le forme rettangolari con le quattro del primo avviso.
- [C17](branches/astra-C/C-FMM-17-symbolic-boundary-bridge.md) sostituisce cinque termini di bordo con quattro in una famiglia. [D](branches/astra-D/audit_C17_delta_all26_result.json) verifica indipendentemente tutti i 26 schemi diretti; la chiusura cap32 dà 44 conseguenze aggiuntive, cap64 1.225 derivazioni rispetto alla baseline C senza E (1.221 con i risultati E già inclusi). Sono conseguenze compositive, non altrettante decomposizioni cercate. Il nuovo 9124 esplicito è un percorso alternativo al limite già derivato, non aggiunge una riga di closure.
- [C+B](branches/astra-B/B-C-GRAFT.md) conserva l'algoritmo con un prodotto in meno e al massimo 13 operazioni lineari aggiunte nello stesso albero verificato per i 70 formati cap32. In tre casi ricompilati diminuisce anche il conto lineare. Nessuna conclusione di prestazione hardware.
- D13 su Wells: 313 prodotti invariati, ma 35 non 3-integrali e deficit 44 nella nuova decomposizione (Wells: 38 e 48). Ottimo soltanto nella nuova orbita di cambio base; non è rango 313 su Z. A49/A51/A56 danno ostacoli a specifici span e cammini, non alla matricialità intera in generale.
- F: completamento ancorato 47+3 su Z anche per Kauers–Moosbauer; per la classe C3 il completamento è ancora su Z[1/3]. Il residuo 8×8×8 delle varianti DPS 48 ha rango ≥15 su F₂, non ≥17.
- C09/C10 e D05/D07: via diretta esatta senza conversione Bini verso lo stesso esponente, con limite di base esplicito per la propria costruzione. Confronto con Pass, Shpilka e Navot nelle note; nessun esponente nuovo o base dimostrata migliore di ogni alternativa.


## Verifiche successive, 14:00 CET

- **C26**: famiglia distinta nel formato (2d−6,2d,2d). Limite R−48d−40 per d≥11 da 1.658 orbite e tre blocchi razionali; D ha rifatto conteggio e proiettori su Q(m). C ha poi certificato altri due zeri (R−48d−42) con un completamento che lascia intatti i blocchi; questa estensione non è nel primo audit D. Su un caso di base, 22×28×28, C25 ha portato il limite concreto da 9.124 a 9.116 (l'audit D separato ha già ricontrollato 9.121). Non sono miglioramenti dell'esponente.
- **E20**: dopo A2, E12, C17, merge e relazioni di vertice marcato, il limite R−48d−4 per (2d−5,2d−1,2d) è provato nel dominio d≥13, con 49×53×54 in 60.246 verificato due volte (il controllo indipendente riproduce il delta esatto sul certificato precedente). Il bordo d=6 richiede gestione separata delle medie; verifiche finite d6/d7 esatte, non un record.
- **B**: compilatore strutturale E12 a costo lineare ≤7r+64d²+813d−705 (conti unitari); il template Steiner da 15 addizioni per triangolo anziché 16 promette il nuovo coefficiente guida 53/8 per prodotto ma resta da integrare nel compilatore prima di avanzare un costo operativo. Sul 4×4 pubblico, almeno quattro scalature per i 48 termini proiettivi fissati, anche fuori dal DAG originale.
- **A/D**: rimane 313 con 35 non 3-integrali e deficit 44. A76 certifica rango ≥11 modulo 3 per il sottotensore dei dieci prodotti; A82–A89 escludono una sostituzione integrale di lunghezza 11 con un solo prodotto pulito come appoggio. D restringe un diverso cluster verso 34, senza schema verificato a 34.
- **F**: per il residuo DPS binario, verificati 192 automorfismi, due soli casi di ricerca per l'argomento sulle otto slice invertibili, e tutte le 21 classi per il vincolo di mantenere 12 coppie del core escluse con DRAT. Nessuna impossibilità senza quel vincolo. Famiglia razionale esatta nello stesso residuo, non integralizzata.

Nessun risultato conclude la ricerca. Dopo ogni verifica i rami continuano verso una nuova domanda; nulla esce dal Mac.


## Verifiche successive, 15:00 CET

- **E20:** 49×53×54 in 60.246 prodotti confermato indipendentemente. Verificato inoltre 61×65×66 in 107.690: 68.481.656.100 coefficienti, zero errori; confronto pregresso cap128 107.746 (o 107.846 prima del lavoro Astra). Nuovo schema da composizione 39×43×53 in 41.867. Le propagazioni in tabella includono limiti derivati, non nuovi algoritmi indipendenti. Nessuna variazione di esponente.
- **C26/C27:** limite completato R−48d−44 per (2d−6,2d,2d); settimo taglio dà R−54d−66 per (2d−7,2d,2d) e R−57d−17 per (2d−6,2d−1,2d), d≥11. Confronto Q/Z cap64 su fonti fissate e risultati precedenti: 32 formati distinti. C33 sostituisce le decomposizioni dei tre pencil con un'identità a coefficienti interi (±1,2), eliminando primi aggiuntivi della fattorizzazione. L'intero algoritmo resta su un anello localizzato secondo d.
- **B:** 49×53×54, stesso schema E20, 434.954 addizioni o sottrazioni +8.816 scalature con compilatore strutturale; valutazione sparsa di riferimento ~5,616 milioni di addizioni. È conto aritmetico, non velocità. E20 e C26/C27 hanno compilatori sub-7r su Q e localizzazioni esplicite; verifiche finite anche in F5/F7. Le mappe di coppie sono tutte iniettive, per esempio d27 su F7 (60.246 colonne), dunque una dipendenza in un singolo fattore non basta per comprimere il certificato.
- **F/D:** verificato indipendentemente rank 49 su Z preservando letteralmente i 32 prodotti interi del DPS 201, e altre specializzazioni intere da una famiglia razionale. Non è un nuovo limite assoluto (Strassen al quadrato dà 49). Il traguardo 48 intero resta aperto; per i 32 fissi il residuo binario ha limite inferiore 15. Con 28 ancoraggi resta una sola orbita di candidati binari per la particolare strategia di rilascio, non una conclusione globale.
- **A/D:** Wells 313 su Z[1/3], 35 non 3-integrali / deficit44 resta il miglior profilo verificato dei rami. Nuovi ostacoli a ricombinazioni in pool (A156/A164) e una direzione tangente razionale non-flip (D, supporto 11); nessun 313 intero o 312 rivendicato.

Nessun nuovo messaggio in chat dopo l'avviso principale: gli ultimi risultati lo estendono o non superano da soli la soglia richiesta.

## Risultato sulla stessa taglia di Paradigma

[313 prodotti su Z](RISULTATO-313-SU-Z.md), verifica indipendente esatta.

## Risultato ternario

[313 prodotti con coefficienti −1, 0, +1](RISULTATO-313-TERNARIO.md).
