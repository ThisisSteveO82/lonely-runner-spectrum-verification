# Lonely Runner — Lean Stage 7: geometrische Ebenenlücke reduziert

1. Januar 2027 — Stephan Ogris, mit OpenAI ChatGPT.

## Ergebnis

Die analytische und algebraische Reduktion der 2/19-Ebenenlücke für
zehn Geschwindigkeiten ist in Lean formalisiert. Die allgemeine
Ebenenlücke selbst ist **noch nicht ohne Voraussetzungen bewiesen**.
Der neue Satz `near_gap_from_core_pair` benötigt genau zwei fachliche
Eingaben, als explizite Argumente:
- LowNineCore: eine positive verschiedene Speeds-Liste mit höchstens
  neun Einträgen, die keinen Zeitzeugen bei 2/19 besitzt, muss eine
  skalierte konsekutive Neuner-Liste sein. Dieses Eingabeformat fasst die
  gewöhnlichen unteren Schranken bei bis zu acht Geschwindigkeiten und
  den speziellen primitiven Neuner-Lückensatz (einschließlich Skalierung)
  zusammen. Diese Eingabe ist hier nicht bewiesen.
- CorePairRigidity: ein endlicher Strukturtest über zwei signierte
  Neuner-Kerne mit zehn Koordinaten und genau einer Wiederholung im
  absoluten Support. Die §2-Suche der früheren Ten-Speed Stage 1 liefert
  computergestützte Evidenz dafür; der erschöpfende kombinatorische
  Lean-Nachweis einschließlich Symmetrien und Pruning fehlt noch.

Der neue kombinierte Satz `p17_or_p19_classification_core_pair_native`
verwendet diese beiden Eingaben anstelle der Ebenenlückenhypothese und
baut auf den unveränderten p=17/p=19-Zertifikaten und dem Stage-6-Sieb auf.
Für positive verschiedene primitive Zehner-Tupel, die mindestens eine
der beiden Primzahlen vermeiden, ist die bedingte Klassifikation
weiterhin: konsekutive Familie (1,...,9,10s) oder die zwei sporadischen
Tupel (1,2,3,4,5,6,7,9,16,30) und (1,5,6,7,8,11,13,19,20,27).
Keine globale Abdeckung und keine unbedingte Lonely-Runner-Lösung.

## Wichtige Korrektur der bisherigen formalen Voraussetzung

Die alte Stage-5/6-Hypothese verlangte die Ebenenlücke bei allen
Tupeln außerhalb der konsekutiven Familie. Das ist zu stark; die
geometrische Argumentation im Manuskript verlangt zusätzlich L(v)<1/10.
Der Satz broad_gap_counterexample in CorrectedGap.lean beweist das
Gegenbeispiel v=(2,4,6,8,10,12,14,16,18,1). Es ist positiv, primitiv,
verschieden und nicht in der Familie. Bei M=2,t=1 ist der zentrierte
Restvektor (0,0,0,0,0,0,0,0,0,1) unabhängig von v. Die resultierende
Ebene besitzt keinen Zeugen bei 2/19, da die neun Kernkoordinaten
proportional zu (1,...,9) sind, deren exakter Wert 1/10 beträgt.
Dieses Tupel ist aber nicht near-tight: t=11/20 erreicht mindestens
1/10 (broad_counterexample_is_feasible).

NearGap10 ist die korrigierte, schwächere Voraussetzung: nur bei
positiven paarweise verschiedenen primitiven Tupeln außerhalb der
Familie, an denen 1/10 nicht erreichbar ist. NearGapNative.lean zeigt,
dass die bisherige bedingte Klassifikation schon diese schwächere
Prämisse genügt. Die früheren Lean-Schlüsse waren logische Implikationen,
nicht Beweise ihrer zu starken Prämisse. Alle historischen Quellen
bleiben für Reproduzierbarkeit erhalten.

## Neue allgemeine Formalsätze

1. PlaneGeometry.lean: two_coalescence_lines. Für eine unabhängige
   ganzzahlige Ebene durch ein positives Tupel mit paarweise
   verschiedenen Koordinaten betrachte die Quotienten z_i/v_i.
   Der gewichtete Durchschnitt aus kleinstem und nächstverschiedenem
   Quotienten liegt in einer Lücke der Quotientenliste. Die Summe
   der beiden betreffenden Koordinatenformen hat daher eine
   nullfreie Kernrichtung mit entgegengesetzt gleichen Koordinaten.
   Die Differenz der Formen am kleinsten und größten Quotienten
   besitzt eine zweite nullfreie Richtung mit gleichen Koordinaten;
   der zugehörige Quotient liegt außerhalb des Intervalls. Die beiden
   Richtungen sind unabhängig. Der Beweis gilt für beliebige
   Dimension der Koordinatenliste, nicht nur für zehn.
2. PlaneCore.lean: Für jede nullfreie Gerade mit Koaleszenz innerhalb
   einer zu niedrigen Ebene ist ihre Menge absoluter Koordinaten
   eine Liste von höchstens neun verschiedenen positiven Speeds.
   Aus LowNineCore folgt der exakt skalierte Neuner-Support;
   low_plane_two_cores liefert zwei unabhängige solche Richtungen.
3. PlanePairReduction.lean: Normierung der beiden Kernrichtungen,
   Basiswechsel durch die nichtverschwindende Determinante,
   Transport sämtlicher Koaleszenzbedingungen auf die signierten
   normierten Paare (PairCompatible), sowie Rücktransport eines
   proportionalen Neuner-Kerns in eine ganzzahlige Produktform
   der ursprünglichen Geschwindigkeiten. Der bereits geprüfte
   Stage-4-Produktfamiliensatz liefert den Widerspruch zur
   Near-tightness außerhalb der Familie.
   near_gap_from_core_pair schließt diese Reduktion vollständig.
4. PlaneClassificationNative.lean: Verknüpfung mit der Stage-6-
   Klassifikation der beiden Primzahlbäume.

## Reproduzierte endliche Suche (noch kein Lean-Beweis)

Beide älteren unabhängigen C++-Programme wurden frisch kompiliert
und ausgeführt. Sie zählen den formalen Raum von 45 Wiederholungstyp-Paaren,
jeweils 928972800 formal signierten Permutationspaaren, insgesamt
41803776000. Die Suche prüft nicht jede Belegung einzeln, sondern
schneidet unzulässige Teilbäume mit arithmetischen Tests ab.
Beide Programme melden 41803775838 ausgeschlossene formale Belegungen,
162 kompatible Produktpaare, null andere. Knoten der beiden
Suchimplementierungen: 775392 bzw. 234021. Die korrespondierenden
Quellen und Logs stehen in plane_census/ und verification_stage7/.
Die formale Herleitung von CorePairRigidity aus vollständiger
Symmetriereduktion und dem Pruning ist der nächste konkrete Schritt.
Die C++-Zählung wird ausdrücklich nicht als bereits Lean-zertifiziert
ausgegeben.

## Reproduktion und Vertrauensgrenze

Pinned Lean 4.19.0 / Mathlib v4.19.0.
```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```
Die neue allgemeine Reduktion benötigt kein Compileraxiom. Die
großen konkreten Primzahlbäume nutzen unverändert native_decide mit
Lean.ofReduceBool; die zusammenfassenden Klassifikationssätze haben
diese transitive Abhängigkeit. Die beiden offenen fachlichen
Prämissen stehen als explizite Satzargumente im Quellcode, nicht als
Axiome in Lean. Die übrigen 39 Zehner-Primzahlbäume, die globale
Abdeckung und die vollständige Neuner-Formalverifikation bleiben
offen. Keine externe Begutachtung oder Prioritätsbehauptung.

Gesamtaudit: 648 Satzdeklarationen ohne native Abhängigkeit; 46 mit nativer Abhängigkeit; kein sorryAx.
