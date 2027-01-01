# Lean Etappe 9: Die direkte Neunerlücke

**Teilresultat, kein vollständiger Beweis von LowNineCore.**

Die direkte Suche unter 2/19 vermeidet die stärkere Acht-Geschwindigkeiten-
Spektrumlücke. Stattdessen werden ein gewöhnlicher Acht-Geschwindigkeiten-
Zeuge bei 1/9, die bereits geprüfte Koaleszenz-Konstruktion und die neue
Kurzvektorschranke 171 * max|w_i| ≤ 2M verwendet.

- 42 ausgewählte Primzahlbäume in C++ geschlossen (606.437.776 Lifts).
- Sechs verschiedene Endrichtungen, nur die Folge (1,...,9) liegt unter 2/19.
- Sechs ausgewählte Bäume unabhängig mit alternativer Wurzel-Normalisierung
  und direkten Lifts reproduziert.
- Lean: Skalierung, primitive Reduktion, geometrische Ebenenschranke unter
  OrdinaryEight, Kurzvektorrückgewinnung und Primzahlabdeckung bei gegebener
  Normschranke geprüft.
- Der p=19-Baum vollständig in Lean geprüft: sechs Liftstufen (bis 1216);
  die fünf nicht passenden Endrichtungen sind ebenfalls formal ausgeschlossen.
- Der p=11-Pilot wurde am Ressourcenlimit beendet und ist nicht Bestandteil
  der ausgewählten Primzahlabdeckung.

**Noch offen:** OrdinaryEight als formaler Satz, die analytische
Herleitung der Normschranke 4.886.632.800 und die formale Prüfung der
verbleibenden 41 Primzahlbäume. Die C++-Berechnung allein ersetzt diese
Beweisschritte nicht. Für die geometrische Schranke ist OrdinaryEight
ausreichend; die bisherige analytische Normherleitung verwendet die
gewöhnlichen Schranken auch für kleinere Kardinalitäten.

Reproduktion: Lean 4.19.0 / Mathlib v4.19.0, ./reproduce.sh.
Option --rerun-direct wiederholt auch die C++-Läufe.
