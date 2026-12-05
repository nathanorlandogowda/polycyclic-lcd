# All binary polycyclic codes associated with (x^{2·3^v}+x^{3^v}+1)^{2^T} are LCD

**Proves Conjecture 1 of S. Bansal and P. K. Kewat, *On the Hamming distance and LCD properties of binary
polycyclic codes and their duals*, arXiv:2605.12097 (2026). This includes the case v = 0, (x²+x+1)^{2^T},
conjectured in their paper in Finite Fields Appl. 110 (2026) 102741, doi:10.1016/j.ffa.2025.102741.**

Author: Nathan Orlando Gowda (Universitas Padjadjaran). Zenodo: [doi:10.5281/zenodo.24851005](https://doi.org/10.5281/zenodo.24851005). Note: [paper/gowda_polycyclic_lcd.pdf](paper/gowda_polycyclic_lcd.pdf).

## Result

A linear code C is LCD if C ∩ C^⊥ = {0} (Euclidean dual).

* **Theorem.** Let q ≡ 2 (mod 3) and let g ∈ F_q[x] be self-reciprocal of degree d ≥ 1. If g² divides
  x^{2n}+x^n+1, then the code {a·g : deg a < n − d} ⊆ F_q^n is LCD.
* **Corollary.** For all v ≥ 0, T ≥ 1 and 0 ≤ j ≤ 2^T, the binary polycyclic code ⟨P^j⟩ associated with
  P^{2^T}, where P = x^{2·3^v}+x^{3^v}+1, is LCD, and so is its dual. This is the conjecture.
* **Proof idea.** A codeword in C ∩ C^⊥ yields polynomials L, H of degree < d with g² | L + x^n H. Then
  g² | L² − LH + H², which has degree < 2d, so L² − LH + H² = 0. That forces L = H = 0 when q ≡ 2 (mod 3).

## Files

| File | What it is |
|---|---|
| `paper/gowda_polycyclic_lcd.pdf` (`.tex`) | the note: statement, full proof, verification |
| `lean/LcdKey.lean` | Lean 4.36 + Mathlib: `lcd_core` (steps 3–4 of the proof over F₂); `#print axioms` = propext, Classical.choice, Quot.sound |
| `lean/LcdKeyMut.lean` | mutation control (hypothesis g ∣ … instead of g² ∣ …); does not compile |
| `code/lcd.py` | program 1: Gram-matrix rank over GF(2), v = 0, all codes up to length 256 |
| `code/lcd_gen.py` | program 1 for Φ₉, Φ₂₇ and the control Φ₅ (which does have non-LCD codes) |
| `code/lcd2.c` | program 2 (C, different method: dual basis via RREF nullspace, then rank [G; C^⊥] = n), lengths up to 1152 |
| `code/lcd2m.c` | program 2 on the control Φ₅; reproduces program 1's non-LCD lists exactly |
| `code/fq_test.py` | exact F_q check for q = 2, 5, 11 (all LCD) and q = 3, 7, 13 (q = 3 fails, as expected) |
| `data/run_*.txt` | outputs of the runs above |

## Reproduce

```
cd code
python lcd.py 7
python lcd_gen.py
python fq_test.py
gcc -O2 -o lcd2 lcd2.c && ./lcd2 1 7      # v = 1, T = 7
gcc -O2 -o lcd2m lcd2m.c && ./lcd2m 0 3 phi5
```
Lean: place `lean/LcdKey.lean` in a Lean 4.36 project with Mathlib v4.36.0 and run `lake env lean LcdKey.lean`.

## Licence and disclosure
Code: MIT. Text, data, note: CC BY 4.0. Computations and drafting were assisted by an AI system (Claude, Anthropic);
all results were checked as described above.
