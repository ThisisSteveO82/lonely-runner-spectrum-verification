# Lonely Runner – Lean 4, Stage 1 (neun und zehn Geschwindigkeiten)

**28. Dezember 2026 – Stephan Ogris, mit OpenAI ChatGPT.**

Dies ist ein **ausgeführter, partieller formaler Beweis**, keine vollständige Lean-Formalisierung der unbeschränkten Neuner-/Zehner-Klassifikation. Die bisherigen mathematischen und rechnerischen Stage-3/4-Archive werden nicht ersetzt.

## Formal verifiziert

- Lean 4.19.0 (Commit `6caaee842e94`), Mathlib v4.19.0 (Commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`), transitive Paketversionen in `lake-manifest.json`.
- Alle sieben Neuner- und drei Zehner-Sonderfälle: exakter Einsamkeitswert für **jede reelle Laufzeit** (nicht nur für ein endliches Raster), jeweils ein expliziter erreichender rationaler Zeitpunkt.
- 424 geschlossene rationale Intervalle decken [0,1] ab. Ein formaler Periodizitätsschritt erweitert die Abdeckung auf die gesamte reelle Gerade. `lower_cell` prüft die untere Abschätzung für *alle* ganzen Zahlen. Python schlägt die Zertifikate vor, Lean beweist die einzelnen Ungleichungen und ihre logische Verknüpfung.
- Positivität, Verschiedenheit, Länge, Teilerfremdheit, alle zehn Normquadrate und additive Tripel. Maxima auf den sporadischen Listen: 3742 bzw. 1955.
- Alle 183 bzw. 93 aus den bisherigen Archiven übernommenen, verschiedenen Kandidatenrichtungen: exakt die 7 bzw. 3 sporadischen Tupel liegen unter der Zielschwelle. Die 176 bzw. 90 übrigen Tupel besitzen zertifizierte rationale Zeitzeugen mit Einsamkeit mindestens 1/9 bzw. 1/10. Für diese 266 Tupel wird **nicht** der exakte größere Einsamkeitswert behauptet, sondern nur das für die Ausscheidung nötige Minimum.
- Primzahlüberdeckung: 42 und 41 tatsächlich verwendete Primzahlen; Primalität, paarweise Koprimheit (einschließlich 2520), beide exakten ganzzahligen Produktungleichungen, Teilbarkeit durch 2520 bei nicht erreichter Zielschwelle, coprime-product-Argument und die Existenz einer Primzahl, die keine Geschwindigkeit teilt. AM–GM verbindet die euklidischen Normschranken 8 258 695 200 bzw. 913 785 998 mit den Produktgrenzen. **Die Normschranken selbst sind Hypothesen dieser Lean-Sätze.**

## Hauptsätze

| Lean-Theorem | Aussage |
|---|---|
| `LonelyRunner.v9_1_value` bis `v9_7_value` | Exakte reelle Einsamkeitswerte |
| `LonelyRunner.v10_1_value` bis `v10_3_value` | Exakte reelle Einsamkeitswerte |
| `LonelyRunner.sporadic9_max_norm`, `sporadic10_max_norm` | Max. Normquadrate auf den jeweiligen endlichen Listen |
| `LonelyRunner.recovered9_value_classification`, `recovered10_value_classification` | Vollständigkeit **innerhalb** der übernommenen Kandidatenliste |
| `LonelyRunner.nine_prime_avoids_from_loneliness`, `ten_prime_avoids_from_loneliness` | Primzahlüberdeckung unter expliziter Normschranke |

Die Definition `Feasible v r` fordert einen reellen Zeitpunkt t, an dem für jede Geschwindigkeit d und jede ganze Zahl k die Ungleichung r ≤ |d*t-k| gilt. `loneliness v` ist das Supremum der erreichbaren Abstände; `ExactLoneliness` drückt ein tatsächlich erreichtes Maximum aus. Die Formulierung ist der stationäre Läufer plus neun bzw. zehn positive Relativgeschwindigkeiten, also insgesamt zehn bzw. elf Läufer.

## Nicht formalisiert

1. Die globale Vollständigkeit der 42/41 modularen Suchbäume (alle Restklassen, Symmetrie- und Lift-Schritte, Ausschlussregeln und Rückgewinnung der Richtungen).
2. Die Gitter-/Ebenenreduktionen, die die großen Normschranken herleiten, einschließlich der vorgelagerten Acht-Geschwindigkeiten-Lücke und der niedrigdimensionalen Runner-Schranken.
3. Die vollständige Behandlung der unendlichen Familien.
4. Damit auch nicht die globale Klassifikation oder die globalen scharfen Normschranken für beliebig große Geschwindigkeiten.

Die bereits öffentlich dokumentierte Grundmethode von Cinna Davis ist in den vorherigen Stage-3/4-Manuskripten als Quelle angegeben. Für diese erste Lean-Stufe wurde kein Davis-Lean-Code übernommen. Die formale Prüfung trifft keine Aussage über wissenschaftliche Priorität oder Peer Review.

## Reproduktion

Voraussetzungen: offizieller Lean-Toolchain-Manager Elan (https://lean-lang.org/install/), Python 3, Git, Internetzugang bei der erstmaligen Installation von Mathlib und genügend Festplattenplatz (mehrere GB). Mit Elan installiert `lean-toolchain` automatisch die festgelegte Lean-Version. `lake-manifest.json` fixiert die Mathlib-Abhängigkeiten.

Im entpackten Verzeichnis:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake update
lake exe cache get
bash reproduce.sh
```

Das ZIP enthält keine Gigabyte-großen Toolchains, Mathlib-Caches oder kompilierten Bibliotheken. `reproduce.sh` regeneriert die Zertifikate deterministisch, vergleicht ihre SHA-256-Werte mit den mitgelieferten Lean-Dateien, baut alle Module und führt `#print axioms` für alle 431 eigenen Theorem-Deklarationen aus. Der Audit akzeptiert ausschließlich die drei üblichen Lean-Axiome `propext`, `Classical.choice`, `Quot.sound` (oder gar keine). Ein zusätzliches Axiom, `sorryAx` oder ein Axiom aus nativer Evaluation führt zur Ablehnung. Die Build-Ausgabe kann einen harmlosen Taktik-Linter-Hinweis in Basic.lean ausgeben.

Die ausgeführten Protokolle stehen unter `verification/`. Die Herkunft der Eingabedaten ist durch die Hashes in `data/source_archives_sha256.txt` und die archivierten TSV-Tabellen dokumentiert. Die Eingabedaten sind nicht als Vollständigkeitsaxiome in Lean eingeführt worden.
