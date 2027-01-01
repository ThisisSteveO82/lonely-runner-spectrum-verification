# Lonely Runner — Lean Stage 5: bedingte p=17- und p=19-Klassifikation

1. Januar 2027 — Stephan Ogris, mit OpenAI ChatGPT.

## Ergebnis

Für ein primitives Tupel v aus zehn paarweise verschiedenen positiven ganzzahligen Geschwindigkeiten, von denen keine durch 17 teilbar ist, gilt unter zwei **expliziten, noch offenen mathematischen Voraussetzungen** außerhalb der konsekutiven Familie:

Nicht-Erreichbarkeit der Einsamkeitsschwelle 1/10 genau dann, wenn v bis auf Permutation eines der folgenden Tupel ist:
- (1,2,3,4,5,6,7,8,9,10s), s>0 ganzzahlig, L=s/(10s+1);
- (1,2,3,4,5,6,7,9,16,30), L=3/31;
- (1,5,6,7,8,11,13,19,20,27), L=3/31.

Die Prämisse 17∤v_i schließt Familienparameter mit 17|s aus. Für p=19 gilt der Satz von Stage 4 mit nur der ersten der beiden sporadischen Richtungen und ohne das neue Teilbarkeitssieb. Ein gemeinsamer Satz deckt Tupel ab, die mindestens eine der beiden Primzahlen vermeiden. Keine globale Klassifikation oder Lösung der Lonely-Runner-Vermutung.

## Was Lean tatsächlich geprüft hat

- Die allgemeine Korrektheit des erweiterten Zertifikatsprüfers für binäre Lifts, Übergänge, kurze Richtungen und arithmetische Teilbarkeitsschnitte (SievedTree.lean).
- Alle 13 Liftstufen (Modul 34 bis 139264), einschließlich aller 1024 rohen Bitbelegungen pro Elternklasse, vollständiger Klassifikationsabdeckung und leerer letzter Front (P17Native.lean).
- 41 verschiedene gespeicherte nichtproduktförmige Kandidaten, davon 39 explizite rationale Zeitzeugen bei 1/10; die 39 Zeugen, Kandidatenzahl und Verschiedenheit sind mit gewöhnlichem decide kernelgeprüft (P17Directions.lean).
- Die unbeschränkten Produktfälle und die exakten Einsamkeitswerte aus den vorherigen Stufen.
- Der abschließende Äquivalenzsatz p17_classification_native, die exakten Werte p17_exact_spectrum_native und der gemeinsame Satz p17_or_p19_classification_native (P17SpectrumNative.lean).
- Der arithmetische Transport des neuen Siebgewichts zurück auf die ursprünglichen Geschwindigkeiten (SieveTransport.lean), sowie die simultane Existenz eines Zeitzeugen für jede nichtleere echte Teilmenge von durch d teilbaren Koordinaten unter der unabhängigen Ebenenlücke (SievePlane.lean).

## Zwei noch vorausgesetzte mathematische Aussagen

1. Außerhalb der Familie gilt die unabhängige Ebenenlücke 2/19. Die formale Aussage hgap steht vollständig im Satz P17SpectrumNative.lean.
2. Außerhalb der Familie gilt DivisibilitySieve10 v (hsieve). Für jeden dyadischen Teiler D=2^e des betrachteten Moduls und jede erreichte Restliste beträgt das Gewicht mindestens vier: ein durch D teilbarer Eintrag hat Gewicht 0, ein Eintrag mit Restordnung 2 Gewicht 2, alle übrigen Gewicht 1. Der allgemeine Transportbeweis reduziert diese Prämisse auf dieselbe Ungleichung für die ursprünglichen Geschwindigkeiten. Die vollständige analytische Shift-/Überdeckungsargumentation, die das Sieb rechtfertigt, ist hier **noch nicht in Lean formalisiert**. Der Teilsatz in SievePlane.lean allein reicht nicht aus.

Die geometrische Richtungsrekonstruktion und die Produktklassifikation sind im Schluss aus hgap und hsieve keine weiteren unbewiesenen Annahmen. Beide expliziten Annahmen müssen jedoch noch mathematisch und formal geschlossen werden, bevor der Satz als unbedingter Beweis verwendet werden darf.

## Unabhängige Python-Auswertung der Zertifikatsrekorde

189142 Elternklassen, 193681408 rohe durch Masken abgedeckte Bitbelegungen (mit Multiplizität); 718 dyadische Schnittrekorde, davon 50 mit e=1, 556 mit e=2 und 112 mit e=3. 46084 kurze Endrekorde: 304 ungültige, 45698 Produktform, 82 sonstige. Die 82 ergeben 41 verschiedene sonstige Richtungen. Die beiden Überlebenden haben den exakten Wert 3/31. Die Endrekordzahlen stammen aus check_p17_terminals.py, nicht aus einer gesonderten native_decide-Zählung. Redundante Rekorde und Spiegelungen sind keine verschiedenen tatsächlichen Tupel.

Zwei Versuche mit schwächerem Sieb wurden an einer Speichergrenze abgebrochen; sie gelten nicht als geschlossen. Der finale Lauf enthält das erweiterte dyadische Sieb und schließt alle fünf Wurzeln. Die C++-Berechnung allein ist kein Beweis; geprüft wird die vollständige Abdeckung ihrer ausgegebenen Zertifikate.

## Vertrauensgrenze und Reproduktion

Lean 4.19.0 / Mathlib v4.19.0. Die konkrete Abdeckungsprüfung nutzt native_decide (Lean.ofReduceBool); dies ist nicht gleichbedeutend mit vollständig kernelinterner Auswertung. Die allgemeinen Korrektheits- und Transportbeweise und die rationalen Zeugen benötigen kein Compileraxiom. Die transitiven Axiome sind getrennt auditiert, ohne sorryAx. Siehe verification_stage5/.

Nach Installation von Elan:
```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
bash reproduce.sh
```
Mit `--regenerate` wird zusätzlich der p=17-Generator ausgeführt und seine Daten bytegenau verglichen. Stage-4-Daten und -Quellmodule sind unverändert; die Dokumentation und Audits wurden erweitert. Die alten Manifeste und Skripte sind historische Stände, nicht für die erweiterte Version maßgeblich. Keine externe Begutachtung oder Prioritätsbehauptung.

Aktueller Gesamtaudit: 629 Satzdeklarationen ohne native Abhängigkeit; 41 mit nativer Abhängigkeit; kein sorryAx.
