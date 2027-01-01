# Lean-Verifikation, Etappe 8: Endliche Erzeugerpaarprüfung

Die bisherigen geometrischen und modularen Beweise werden um eine formal
abgesicherte endliche Suche erweitert.

- Symmetriereduktion auf (1,2,...,9,r) mit 1 ≤ r ≤ 9.
- Der zweite Erzeuger hat dieselben neun Beträge und einen zusätzlichen Betrag s.
- Alle 81 geordneten Kombinationen (r,s) sowie beide globale Vorzeichen
  werden berücksichtigt.
- Lean beweist, dass keine kompatible Vervollständigung durch einen
  Präfixtest abgeschnitten wird, und dass die rekursive Suche alle
  Vervollständigungen erfasst.
- Ein separater C++-Lauf verarbeitet rechnerisch 150.493.593.600 formale
  Paare mit 4.898.919 besuchten Suchknoten; 612 Produktpaare, keine anderen.
  Diese exakten Zählwerte stammen aus C++, nicht aus einem Lean-Zähltheorem.
- Die native Lean-Prüfung prüft die notwendige Produktform, nicht die Zählwerte.

**Reproduktion:** Lean 4.19.0, mathlib v4.19.0; `./reproduce.sh`.
Unabhängige Kontrolle: `g++ -O3 -fopenmp relaxed_reference.cpp -o /tmp/corepair && /tmp/corepair 10`.

Der analytische Eingang `LowNineCore` bleibt eine explizite Voraussetzung.
Die modularen Klassifikationen bleiben auf Tupel beschränkt, welche die
Primzahl 17 oder 19 vermeiden. Es wird keine vollständige Lösung behauptet.
Die früheren Etappen sind mit ihren Dokumentations- und Prüfdateien enthalten.

**Tatsächlicher Lauf:** Alle 81 Teilprüfungen erfolgreich; der zusammengesetzte
Satz `core_pair_rigidity_native : CorePairRigidity` wurde von Lean akzeptiert.
Die Axiomenprüfung erfasste 671 Kerntheoreme und 59 native Theoreme ohne
`sorryAx`. Die nativen Prüfungen nutzen `Lean.ofReduceBool`.
