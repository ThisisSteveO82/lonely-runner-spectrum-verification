# Lonely Runner — Lean Stage 3, erster vollständiger modularer Baum p=19

28. Dezember 2026 — Stephan Ogris, mit OpenAI ChatGPT.

**Stand:** Der konservative modulare Suchbaum für zehn Geschwindigkeiten und p=19 ist bis zum leeren Rest in Lean geschlossen (kompilierte Auswertung). Alle allgemeinen Korrektheitssätze, die erste Liftstufe und der analytische Übergang zur bedingten Komponentenschranke sind separat ohne native Auswertungsaxiom geprüft. Der vollständige numerische Baum nutzt dagegen ausdrücklich `native_decide`, mit Axiom `Lean.ofReduceBool`. Kein Lehrsatz des abgeschlossenen Builds enthält `sorryAx`.

## Was der Gesamtsatz tatsächlich sagt

`P19Native.lean`, Satz `p19_short_native`: Für jedes Tupel v aus zehn natürlichen Geschwindigkeiten mit mindestens einem ungeraden Eintrag, keiner durch 19 teilbaren Geschwindigkeit und ohne erreichbare Einsamkeit ≥1/10 existieren k,t mit 1 ≤ k ≤ 13 und M=19·2^k, so dass
- für jedes d in v gilt 95 fold_M(t d) ≤ M;
- für mindestens ein d ist fold_M(t d)>0.

Dabei ist fold_M(x)=min(x mod M, M−x mod M). Der Zeitmultiplikator t muss nicht klein sein; er darf modulo M reduziert werden. Dieser Satz enthält keine analytische Ebenenlückenannahme. Ein primitiver Vektor hat mindestens einen ungeraden Eintrag (in Lean bewiesen; `p19_primitive_short_native`).

`TreeShortBridge.lean` beweist zusätzlich die Brücke von der kurzen Restklassenrichtung zur tatsächlichen primitiven Richtung: Unter der in `ShortDirection.lean` präzisierten unabhängigen Ebenenlücke 2/19 ist der zentrierte ganzzahlige Restvektor parallel zu v. Mithilfe der Bézout-Identität für den ggT ist der Proportionalitätsfaktor eine von null verschiedene ganze Zahl. Daher 95·v_i ≤ M. `P19Consequence.lean` folgert unter der expliziten Ebenenlückenhypothese formal v_i ≤ 1638 für alle i, da M ≤ 155648. Die geometrische Herleitung der Ebenenlücke bleibt offen; Produkt-Ebenen müssen gesondert behandelt werden.

**Nicht bewiesen:** Die vollständige Klassifikation aller p19-vermeidenden Tupel in sporadische Richtungen und Produktfamilien; die exakte Liste der 25 in der ursprünglichen Rechnung isolierten Nicht-Produktrichtungen wurde noch nicht formal aus sämtlichen kurzen Resten rekonstruiert. Die bedingte Komponentenschranke ist kein unbedingter Satz über alle zehn Geschwindigkeiten; sie gilt insbesondere nicht ohne die Ebenenlückenhypothese für die unendliche Familie. Die übrigen Primzahlbäume und der globale Klassifikationssatz sind offen. Keine Neuheits- oder Peer-Review-Behauptung.

## Konservatives Zertifikat

Das C++-Programm liefert lediglich eine untrusted candidate certificate. Lean prüft die komplette Abdeckung der 1024 Bitbelegungen für jede Elternklasse mittels 1024-Bit-Masken. Die ursprünglichen gewichteten Teilbarkeitssiebe, die Auswahl minimaler kanonischer Orbits und Optimierungen in der C++-Suche werden nicht als korrekt vorausgesetzt.
- `TreeTransport.lean`: Permutations- und Liftvollständigkeit, odd multiplier transport, Übertragung echter Gitterzeugen und kurzer Reste auf die ursprünglichen Tupel.
- `TreeChecker.lean`: bitgenaue Spezifikation der Masken; ein Setbit bedeutet einen tatsächlich gültigen Gitterzeugen, nichtnull kurzen Rest, ausschließlich gerade Einträge oder eine geprüfte Weiterleitung in die nächste Liste. Jede Weiterleitung überprüft die Sortierung der gefalteten, ungerade skalierten Koordinaten und den Zielindex.
- `TreeLayers.lean`: verkettet die Schichtzertifikate, kontrolliert die Elternlisten exakt und schließt bei leerer Endliste.
- `P19First.lean`: unabhängige direkte Kernel-Prüfung aller 1024 Anfangsbelegungen in 16 Blöcken à 64. 1 all-even, 677 Gitterzeugen, 346 Weiterleitungen in 239 Klassen, keine kurzen Ausgänge. Der Satz `p19_first_transition` gilt für beliebig große ursprüngliche Vektoren unter den genannten Prämissen.
- `P19Native.lean`: 13 geprüfte Schichten und leerer Rest, mit `native_decide`. Dieser Modus vertraut der Lean-Compiler-/Auswertungsimplementierung; er ist nicht gleichbedeutend mit einer vollständig durch Kernel-Reduktion kontrollierten Enumeration. `P19Consequence.lean` verwendet denselben expliziten Rechenaxiom-Pfad.

| Kindmodulus | Elternklassen | Weitergeführte Klassen |
|---:|---:|---:|
| 38 | 1 | 239 |
| 76 | 239 | 7681 |
| 152 | 7681 | 32992 |
| 304 | 32992 | 5211 |
| 608 | 5211 | 4234 |
| 1216 | 4234 | 4627 |
| 2432 | 4627 | 5404 |
| 4864 | 5404 | 6801 |
| 9728 | 6801 | 7589 |
| 19456 | 7589 | 9869 |
| 38912 | 9869 | 11619 |
| 77824 | 11619 | 235 |
| 155648 | 235 | 0 |

96.502 Elternklassen, 98.818.048 durch die Zertifikatsmasken abgedeckte rohe Bitbelegungen (1024 pro Elternklasse, mit Multiplikität). Diese Zahlen sind aus den Zertifikatsdateien berechnet, nicht die Anzahl unterschiedlicher Geschwindigkeitsvektoren oder einzeln geprüfter C++-Lift-Repräsentanten. Die größeren Frontiers gegenüber der früheren optimierten Suche sind beabsichtigt: das gewichtete Teilbarkeitssieb wurde entfernt. Die kurzen Ausgänge wurden als solche geprüft, nicht vollständig klassifiziert.

## Reproduktion

Lean 4.19.0 / Mathlib v4.19.0, Python 3, Bash, GNU C++17/OpenMP optional. Nach Installation von Elan:
```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```
`bash reproduce.sh --regenerate` erzeugt die Zertifikate zusätzlich neu in einem separaten Ordner und vergleicht alle Dateien bytegenau. Der eigentliche Lean-Prüfer benötigt den C++-Generator nicht. Die 13 Textdateien liegen in p19_data/, ihre SHA256-Prüfsummen daneben. Die Prüfungen können mehrere Minuten oder länger dauern.

`AuditStage3.lean` prüft den Kernel-only-Pfad mit ausschließlich Classical.choice, Quot.sound, propext. `AuditP19Native.lean` erlaubt zusätzlich explizit Lean.ofReduceBool; sorryAx ist in beiden Prüfungen unerlaubt. Keine Lean-Toolchain oder Mathlib-Cache ist im ZIP enthalten. Das vorherige Stage-2-Archiv bleibt separat unverändert; die ältere Reproduktionsdatei dient hier nur als historische Dokumentation. Sie ist nicht für das erweiterte Projekt bestimmt.
