# Lonely Runner — Lean Stage 6: dyadisches Sieb aus der Ebenenlücke bewiesen

1. Januar 2027 — Stephan Ogris, mit OpenAI ChatGPT.

## Ergebnis

Die in Stage 5 beim 17er-Baum zusätzlich vorausgesetzte Aussage
`DivisibilitySieve10` folgt jetzt in Lean aus der geometrischen unabhängigen
Ebenenlücke 2/19 und der Nichterreichbarkeit der Schwelle 1/10.
Der Satz gilt für jede dyadische Potenz, ohne obere Modulschranke.
Somit gilt für positive paarweise verschiedene primitive zehn Geschwindigkeiten,
die mindestens eine der Primzahlen 17 und 19 vermeiden, unter der
unabhängigen Ebenenlücke außerhalb der Familie:

Nicht-Erreichbarkeit von 1/10 genau dann, wenn das Tupel bis auf Permutation
eine der folgenden Formen hat:
- (1,2,3,4,5,6,7,8,9,10s), s>0 ganzzahlig, L=s/(10s+1);
- (1,2,3,4,5,6,7,9,16,30), L=3/31;
- (1,5,6,7,8,11,13,19,20,27), L=3/31.

Für p=19 allein gilt der stärkere Stage-4-Satz mit nur der ersten sporadischen
Richtung. Die beiden Primzahlbäume und Zertifikate sind unverändert, werden
aber mit einem stärkeren Schluss verknüpft.

## Neuer Beweis (ohne native_decide)

Sei D=2^e und t eine reelle Zeit, zu der alle durch D teilbaren Geschwindigkeiten
mindestens 1/10 von den ganzen Zahlen entfernt sind. Betrachte alle D
Verschiebungen t+j/D, 0≤j<D.

* Eine durch D teilbare Geschwindigkeit bleibt an allen Verschiebungen gut.
* Hat eine nichtteilbare Geschwindigkeit Restordnung zwei, kann man die
  Verschiebungen der schlechten Klasse injektiv in zwei disjunkte Übersetzungen
  abbilden. Die Klasse umfasst höchstens D/2 Elemente.
* Hat sie höhere dyadische Restordnung, sind vier disjunkte Übersetzungen
  möglich. Die Klasse umfasst höchstens D/4 Elemente.

Die beiden Injektionen werden gemeinsam durch bad_shift_card_mul bewiesen.
Die Geschwindigkeit auf einem geeigneten Verschiebungsschritt dreht sich um
o/r, wobei o ungerade und r=2 oder 4 ist; o und r sind teilerfremd. Bei einer
Kollision zweier Übersetzungen läge ein ganzzahliger Ausdruck betragsmäßig
unter r/5≤4/5<1, also müsste er null sein. Teilerfremdheit erzwingt gleiche
Übersetzungsindizes; die Restgleichheit erzwingt gleiche ursprüngliche Indizes.

Für ein Gewicht w = 2·(Anzahl Restordnung 2) + (Anzahl höherer Restordnungen)
umfasst die Vereinigung aller schlechten Verschiebungen höchstens D·w/4
Elemente (präzise ganzzahlig: 4·card ≤ D·w).
Falls w<4, existiert eine Verschiebung, die gut für alle Geschwindigkeiten
ist, also ein Zeuge für Feasible v (1/10).

Primitivität garantiert bei e>0 mindestens eine nicht durch D teilbare
Geschwindigkeit. Gewicht <4 bei zehn Einträgen garantiert mindestens eine
teilbare Geschwindigkeit. Der bereits in Stage 5 bewiesene Satz
divisible_subset_from_gap liefert aus der unabhängigen Ebenenlücke die
benötigte Basiszeit für sämtliche teilbaren Koordinaten. Der Widerspruch
zur Nichterreichbarkeit von 1/10 beweist w≥4 für jedes e>0.
Der ebenfalls bereits bewiesene Transport auf sämtliche erreichten
Restklassen liefert DivisibilitySieve10.

## Neue Dateien und Schlusssätze

- ShiftSieve.lean: Disjunktheit/Injektion, die beiden dyadischen
  Kardinalitätsschranken, die Vereinigungsabschätzung und der Zeitzeuge.
- SieveConsequence.lean: `divisibility_sieve_from_gap`, nur Standardaxiome.
- P17GapNative.lean:
  `p17_classification_gap_native`,
  `p17_exact_spectrum_gap_native`,
  `p17_or_p19_classification_gap_native`.
  Diese Sätze verlangen KEIN hsieve-Argument mehr.

Die alten Stage-5-Sätze mit explizitem hsieve-Argument bleiben aus
Reproduzierbarkeitsgründen erhalten. Die neuen Sätze sind die maßgebliche
stärkere Fassung.

## Offene Voraussetzungen und Vertrauensgrenze

Die unabhängige Ebenenlücke 2/19 ist weiterhin ein **explizites, noch
nicht formal bewiesenes** Argument des Klassifikationssatzes. Der Satz
gilt nur für Tupel, die eine der bereits geprüften Primzahlen vermeiden.
Die übrigen 39 der 41 Zehner-Primzahlbäume und die globale geometrische
Reduktion/Abdeckung sind nicht durch Stage 6 abgeschlossen; ebenso ist
die Neuner-Klassifikation noch nicht vollständig in Lean formalisiert.
Es ist kein unbedingter Beweis der Lonely-Runner-Vermutung.

Der abstrakte neue Siebbeweis benötigt nur die üblichen Lean-Axiome
propext, Classical.choice, Quot.sound. Die konkreten umfangreichen
Baumabdeckungen benutzen wie bisher native_decide (Lean.ofReduceBool).
Sie sind nicht vollständig durch reine Kernelreduktion ausgewertet.
Keine externe Begutachtung oder Prioritätsbehauptung.

## Reproduktion

Lean 4.19.0 / Mathlib v4.19.0.
```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```
Mit `--regenerate` wird zusätzlich der p=17 C++-Generator erneut ausgeführt
und seine Ausgabe bytegenau verglichen. Stage-4/5-Quellen, Daten,
Protokolle und frühere Dokumentation bleiben archiviert. Maßgeblich
sind die Stage-6-Audits in verification_stage6/ und STAGE6_SHA256SUMS.txt.

Gesamtaudit: 637 Satzdeklarationen ohne native Abhängigkeit, 44 mit nativer Abhängigkeit. Kein sorryAx.
