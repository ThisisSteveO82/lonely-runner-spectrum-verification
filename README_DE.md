# Lonely Runner – Lean 4, Stage 2: unendliche Familien und modulare Suche

**28. Dezember 2026 – Stephan Ogris, mit OpenAI ChatGPT.**

Dieser Stand erweitert das vorherige Lean-Stage-1-Prüfarchiv. Es handelt sich weiterhin um eine **partielle Formalisierung**, nicht um einen formal verifizierten globalen Beweis der Neuner-/Zehner-Klassifikation. Alle bisherigen Lean-Quellen sind enthalten. Lean 4.19.0 und Mathlib v4.19.0 bleiben unverändert festgelegt.

## A. Unendliche Familien – vollständig formalisiert

Für jedes natürliche s>0 beweisen die Sätze `family9_value` und `family10_value` in `LonelyRunner/Families.lean`:

- L(1,2,3,4,5,6,7,8,9s) = s/(9s+1).
- L(1,2,3,4,5,6,7,8,9,10s) = s/(10s+1).

Es gibt **keine obere Schranke für s** und keine Annahme aus einer anderen Lonely-Runner-Klassifikation. Der untere Beweis ist der explizite Zeitpunkt s/(ns+1), der obere Beweis verwendet einen festen rationalen Intervallüberzug. Für n=9 werden 20 Basisintervalle und 12 Peak-Halbintervalle geprüft, für n=10 27 Basisintervalle und 8 Peak-Halbintervalle: insgesamt 67 Intervallstücke. Der zusätzliche Läufer wird auf den Peak-Intervallen symbolisch in s behandelt. Periodizität liefert die obere Abschätzung für alle reellen Zeiten. Die Sätze `family_shape` und `family_primitive` beweisen die Formeigenschaften (n verschiedene positive Geschwindigkeiten, additive Tripel, Teilerfremdheit) für die benötigten Parameter.

## B. Modulare Suchbaumregeln – geprüfte Theoreme

- `ModularBase.lean`: exakte Äquivalenz zwischen ganzzahligem Fold-Test und rationalem Zeitzeugen bei reeller Einsamkeitsdefinition, Nichtzeugen-Bedingung, Falten, Permutationsinvarianz, binäre Koordinatenlifts, Vererbung gerader Multiplikatoren.
- `ModularLift.lean`: vollständig ungekürzter unabhängiger Bitgenerator, Korrektheit der beiden Liftwerte, Komplementregel für ungerade Multiplikatoren, Halb-Gitter, Invarianz unter gemeinsamer Einheit und Fold (mit explizitem modularen Inversen), Vererbung gerader Multiplikatoren.
- `RootBase.lean`: exakte Hitting-Set-Charakterisierung am Wurzelmodulus, Ausschluss bei leerer Klausel, Kapazitätsargument für paarweise disjunkte Klauseln, letzter freier Platz, vollständiger erzwungener Fold-Support und Zerlegung in zusätzliche Multiplizitäten.
- `ShortDirection.lean`: analytische Rounding-/Short-Direction-Regel mit expliziter Ebenenlücken-Hypothese. Formal verifiziert sind die Konstanten 153*|w_i| ≤ 2M bei neun und 95*|w_i| ≤ M bei zehn Geschwindigkeiten. Der Widerspruch folgt, **wenn** eine unabhängige Ebene einen Zeitzeugen bei der jeweiligen Ebenenlücke 2/17 bzw. 2/19 besitzt. Der geometrische Beweis dieser Lücke und die primitive Richtungsrekonstruktion sind nicht Teil dieses Moduls.

## C. Ausgeführter Wurzel- und Lift-Pilot

`RootPilot.lean` beweist vollständige Orbitabdeckung, paarweise verschiedene Orbits und Nichtzeugen-Eigenschaft für die drei ausgewählten Wurzelmoduli. Die Sätze `actual_root13`, `actual_root17`, `actual_root19` in `Stage2Integration.lean` verbinden dies mit beliebig großen ganzzahligen Geschwindigkeitstupeln unter den jeweiligen Annahmen der Primzahlvermeidung und Nicht-Erreichbarkeit der Zielschwelle. Die Anzahl ist exakt wie in den älteren C++-Protokollen: 10, 5 und 1.

`FirstLift.lean` prüft unabhängig von der C++-Implementierung die erste binäre Liftstufe der oben angegebenen **geordneten Wurzelrepräsentanten**. Die Tiefensuche zählt alle rohen Bitbelegungen ohne Paritätsfilter, ohne kanonische Orbitreduktion und ohne Kürzung gleicher Elternkoordinaten. `count_child_spec` beweist, dass die rekursive Zählung genau der Anzahl der vom modularen Zeugentest nicht ausgeschlossenen Belegungen entspricht. Die per-Wurzel-Zahlen sind mit kernelgeprüftem `decide` bewiesen.

| Geschwindigkeiten | Wurzelprimzahl | Wurzelorbits | Kindmodulus | Rohe Bitbelegungen | Zeugenlos vor weiteren Filtern |
|---|---:|---:|---:|---:|---:|
| 9 | 13 | 10 | 26 | 5120 | 1434 |
| 10 | 17 | 5 | 34 | 5120 | 2459 |
| 10 | 19 | 1 | 38 | 1024 | 347 |
| Gesamt | | 16 | | 11264 | 4240 |

Die Gesamtzahlen in der letzten Spalte sind die Summen der formal geprüften per-Wurzel-Zahlen; dies sind **keine verschiedenen kanonischen Tupel**. Die Zahlen sind absichtlich nicht mit den früheren, bereits symmetrie- und paritätsreduzierten Restklassenzahlen gleichzusetzen. Der Satz `live_first_lift_complete` deckt die ungekürzten Kinder eines gegebenen geordneten Elternvektors ab. Die vollständige Kopplung aller kanonischen Wurzelorbits an alle späteren Liftstufen (einschließlich der optimierten Symmetrie- und Paritätsabkürzungen) bleibt offen. Der Pilot schließt **keinen vollständigen Primzahlbaum**.

Eine direkte Zählung mit langen Listen führte beim ersten Versuch zu einem Stackoverflow. Die erfolgreich ausgeführte Version verwendet eine rekursive Tiefensuche mit eigenem Korrektheitslemma und benötigt kein `native_decide`.

## D. Stand und offene Arbeit

- Stage 1: Kandidatenlisten (183, 93), die zehn exakten Werte, Normquadrate auf den endlichen Listen und bedingte Primzahlüberdeckung.
- Stage 2: beide unendlichen Familien, modulare Grundregeln, bedingte Short-Direction-Regel, drei vollständige Wurzel-Enumerationen und deren ungekürzte erste Liftstufen.
- Weiter offen: Wurzeldeckung für die restlichen 41 Neuner-Primzahlen bzw. 39 Zehner-Primzahlen, vollständige kanonische Lift- und Richtungsrekonstruktionslogik sowie alle späteren Ebenen der Primzahlbäume, Teilbarkeitssieb für Potenzen von zwei, vorgelagerte Ebenen- und Gitterschranken samt kleineren Runner-Hypothesen. Die globale Klassifikation und globalen scharfen Normschranken sind deshalb noch nicht formal bewiesen.

Die vorhandenen C++-/Python-Archive sind Quellen der ursprünglichen mathematischen Methode und der bereits untersuchten Kandidaten. Der modulare Grundansatz wird in den bisherigen Arbeiten Cinna Davis zugeschrieben. Die hier erzeugten Lean-Nachweise sind eigene Formalisierungen der genannten Regeln; es wird kein Davis-Lean-Code importiert. Keine Aussage über wissenschaftliche Priorität oder Peer Review.

## E. Reproduktion

Siehe `README_STAGE1_DE.md` für Setup und fixierte Mathlib-Abhängigkeiten. In einem frisch entpackten Verzeichnis nach Installation von Elan:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake update
lake exe cache get
bash reproduce.sh
```

Das ZIP enthält keine großen Toolchains oder Mathlib-Caches. Das Skript regeneriert die fünf Zertifikats-/Audit-Generatoren, vergleicht SHA-256-Werte, baut alle Module und prüft die transitive Axiomenliste aller eigenen Theoreme. Die ausgeführten Protokolle stehen in `verification_stage2/`, die Stage-1-Protokolle in `verification/`. Die initiale direkte Listen-Zählung ist nicht Bestandteil der ausgelieferten Lean-Dateien. Die erfolgreichen Skripte und Logs sind maßgeblich; die Taktik-Linter-Hinweise in mehreren Dateien sind keine Beweisfehler.
