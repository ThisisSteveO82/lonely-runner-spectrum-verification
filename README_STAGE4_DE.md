# Lonely Runner — Lean Stage 4: vollständige bedingte p=19-Klassifikation

28. Dezember 2026 — Stephan Ogris, mit OpenAI ChatGPT.

## Ergebnis

Für ein primitives Tupel aus zehn paarweise verschiedenen positiven ganzzahligen Geschwindigkeiten, von denen keine durch 19 teilbar ist, gilt unter der expliziten unabhängigen Ebenenlückenhypothese 2/19 außerhalb der Familie:

L(v)<1/10 genau dann, wenn (bis auf Permutation)
- v=(1,2,3,4,5,6,7,8,9,10s), s>0 ganzzahlig; wegen der Voraussetzung 19∤v_i muss zusätzlich 19∤s gelten; L=s/(10s+1); oder
- v=(1,2,3,4,5,6,7,9,16,30), L=3/31, quadrierte euklidische Norm 1377.

Formal ist die linke Seite ¬ Feasible v (1/10), also die Nichterreichbarkeit eines Zeitzeugen bei 1/10. Die exakten Einsamkeitswerte folgen aus den bereits kernelgeprüften Gleichheitssätzen. Für ganzzahlige Geschwindigkeiten ist Feasible am Maximum wegen Periodizität und Stetigkeit erreichbar; der neue Lean-Satz verwendet ausdrücklich die Feasible-Formulierung und liefert ExactLoneliness im Klassifikationsfall.

**Keine unbedingte Klassifikation:** Die geometrische Ebenenlückenhypothese (formal die unabhängige Ebene der zentrierten ganzzahligen Restkonstruktion besitzt einen Zeugen bei 2/19) ist ein explizites Argument des Satzes und außerhalb der Familie zu beweisen. Sie wird hier nicht aus H9 hergeleitet. Die übrigen 40 Primzahlbäume, die globalen geometrischen Reduktionen und die vollständige Neuner-Klassifikation sind noch nicht formal abgeschlossen. Die bereits bekannten Familie und das bekannte sporadische Tupel werden nicht als neue Entdeckungen beansprucht.

## 1. Endrichtungen des modularen Baums

Die vorher geprüften 13 Schichten mit dem konservativen Sieb umfassen 96.502 Elternklassen und 98.818.048 durch Bitmasken abgedeckte rohe Bitbelegungen, mit Multiplizität. Stage 4 rekonstruiert unabhängig von der C++-Richtungsausgabe aus jeder Elternklasse und jedem kurzen Multiplikator die eindeutige gefaltete kurze Restvektorwahl, prüft die Kürze sowie Nichtnullheit, dividiert durch den ggT und sortiert. Die Transportbeweise bewahren nun den vollständigen gefalteten Restvektor auch über Skalierung und Permutation hinweg.

| Klassifikation der 68.464 gespeicherten kurzen Ausgänge | Anzahl (mit Multiplizität) |
|---|---:|
| Null oder wiederholte Einträge nach Normierung | 344 |
| Produktform (nach Ausschluss ungültiger) | 68.070 |
| Andere Richtungen | 50 |
| Davon verschiedene andere Richtungen | 25 |
| Mit explizitem rationalem Zeitzeugen ≥1/10 ausgeschlossen | 24 |
| Verbleibend | 1 |

Die konkreten Marken und die exakte Menge der 25 anderen Richtungen sind in `p19_terminal_checks_native` geprüft. Der separate exakte Python-Prüflauf liefert identische Zahlen. Die 24 rationalen Ausschlüsse (22 mit t=1/10, einer mit t=9/20, einer mit t=1/20) sind in Lean rein kernelgeprüft, nicht über native_decide.

Die 68.464 Ausgänge sind Zertifikatsrekorde, keine verschiedenen Geschwindigkeitstupel. Spiegelungen der Pivot-Abkürzung und redundante Zertifikatsfälle können sich doppeln. Die Klassifikation der Fälle ist vollständig im Sinne der geprüften Abdeckung, nicht die Behauptung, dass jeder Rekord ein reales near-tight Tupel erzeugt.

## 2. Produktfälle ohne geometrische Hypothese und ohne Parameterschranke

Ist ein positives primitives Tupel von der Form (a,2a,...,9a,b), so gcd(a,b)=1. Für a≥2 wähle ganze A,B mit aA+bB=1 und einen ganzen k möglichst nahe an a/2−b/10. Der Zeitpunkt t=(1/10+Bk)/a hat für alle Kernkoordinaten den Bruchteil i/10. Für die zusätzliche Koordinate ist bt modulo eine ganze Zahl gleich (b/10+k)/a; dieser Wert liegt zwischen 1/4 und 3/4, also sicher in [1/10,9/10]. Daher ist der Schwellenwert 1/10 erreichbar. Für a=1 und 10∤b liefert t=1/10 direkt einen Zeugen. Es bleibt genau die konsekutive Familie mit b=10s, s>0.

`ProductCases.lean` und `SpectrumProduct.lean` enthalten die unbeschränkten Beweise, einschließlich der Gegenrichtung und des exakten Werts. Diese Aussagen verwenden **kein** Compileraxiom, keine Ebenenlücke und keine Computerzählung der Produktfälle.

## 3. Richtungsrekonstruktion und Gesamtsatz

- `DirectionRecovery.lean`: unter der Ebenenlücke ist der nichtnull kurze Restvektor ein ganzzahliges Vielfaches des tatsächlichen primitiven Vektors. Die Absolutbeträge bilden daher einen gemeinsamen positiven ganzzahligen Faktor. Division durch den ggT liefert, auch nach Permutation, genau die tatsächliche Richtung. Die Verifikation der eindeutigen kurzen Auswahl und der Transport der Restliste sind ebenfalls kernel-only.
- `TerminalChecker.lean`: allgemeine Korrektheit der Klassifikationsprüfung und Verknüpfung mit der vorherigen vollständigen Baumabdeckung.
- `P19Directions.lean`: exakte 25-Kandidatenliste, 24 explizite Zeitzeugen, allein verbleibendes v10_1; die exakte Einsamkeit dieses Tupels stammt aus `Sporadic.lean`.
- `P19TerminalNative.lean`: konkrete vollständige Endrichtungsprüfung und bedingter Äquivalenzsatz `p19_classification_native`.
- `P19SpectrumNative.lean`: exakte Werte im Gesamtsatz `p19_exact_spectrum_native`.

## 4. Vertrauensgrenze und Reproduktion

Pinned Lean 4.19.0 / Mathlib v4.19.0; Python 3, Bash, GNU C++17/OpenMP optional. Die konkrete Baum- und Terminalenumeration nutzt **native_decide**, also das zusätzliche Axiom Lean.ofReduceBool. Die allgemeinen Korrektheits-, Produkt- und Rekonstruktionssätze, die erste Liftstufe und die 24 endlichen Ausschlusszeugen sind ausschließlich kernelgeprüft. Beide Gruppen werden getrennt transitiv auditiert; sorryAx ist unerlaubt. Keine unabhängige mathematische Begutachtung oder Prioritätsbehauptung.

Nach Installation von Elan:
```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```
Mit `--regenerate` werden die Stage-3-Zertifikate zusätzlich durch den C++-Generator neu erzeugt und bytegenau verglichen. Die eigentliche Lean-Prüfung benötigt den Generator nicht. Die 13 unveränderten Zertifikatsdateien und ihre Prüfsummen stehen in p19_data/. `check_terminals.py` ist ein zusätzlicher unabhängig geschriebener Python-Prüfer aller kurzen Restvektoren und der 24 rationalen Ausschlusszeugen. Das aktuelle Skript und die aktuellen Audits sind maßgeblich; ältere Skripte und Manifeste sind nur archivierte Stände und dürfen nicht als Audits der erweiterten Quellen interpretiert werden. Die neuen Ausführungsprotokolle stehen in verification_stage4/.
