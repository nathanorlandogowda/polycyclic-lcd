# Polycyclic codes associated with (x^{2a}+x^a+1)^{2^T} are LCD

**Proves Conjecture 1 of S. Bansal and P. K. Kewat, *On the Hamming distance and LCD properties of binary
polycyclic codes and their duals*, arXiv:2605.12097 (2026). It also proves the case v = 0, (x²+x+1)^{2^T},
which they conjectured in Finite Fields Appl. 110 (2026) 102741, doi:10.1016/j.ffa.2025.102741.
Version 1.1 generalised the result to every field of characteristic ≠ 3 and to all generators, with a Lean 4 proof.
Version 1.2 adds the full journal-style paper (submitted-form manuscript for Finite Fields Appl.), an exact hull dimension and LCD criterion in characteristic 3, and an audit script that recomputes every number in the paper.**

Author: Nathan Orlando Gowda (Universitas Padjadjaran). Zenodo (all versions): [doi:10.5281/zenodo.24851004](https://doi.org/10.5281/zenodo.24851004).
Paper: [paper/paper.pdf](paper/paper.pdf) (source `paper/paper.tex`).

## Results

A linear code C is LCD if C ∩ C^⊥ = {0} (Euclidean dual). Write ⟨g⟩_n = {a·g : deg a < n − deg g} ⊆ K^n and
g*(x) = x^{deg g} g(1/x) (the reciprocal of g).

* **Main theorem.** Let K be any field with char K ≠ 3, and let g ∈ K[x] have g(0) ≠ 0 and deg g ≤ n.
  If g·g* divides x^{2n}+x^n+1, then ⟨g⟩_n is LCD. g need not be self-reciprocal.
* **Exact hull dimension (any field, any g with g(0) ≠ 0).** dim Hull(⟨g⟩_n) = dim ker of
  (L, H) ↦ L + x^n H mod g·g*, over pairs with deg L, deg H < deg g.
* **Corollary (binary, all divisors).** For all a ≥ 1 and T ≥ 0, *every* binary polycyclic code associated
  with (x^{2a}+x^a+1)^{2^T} is LCD, and so is its dual. The case a = 3^v is the Bansal–Kewat conjecture.
* **Characteristic 3 is a true exception:** over F₃, 98 of 180 such codes are not LCD.
* **Characteristic 3, exact (new in v1.2).** If char K = 3, n = 3^e m (3 ∤ m) and g·g* | x^{2n}+x^n+1 = (x^n−1)², then dim Hull(⟨g⟩_n) = deg gcd(g·g*, x^n−1) − deg g = ½ Σ_p deg p · min(μ_p, 2·3^e − μ_p), μ_p = v_p(g g*); LCD ⟺ gcd(g g*, (x^n−1)²/(g g*)) = 1. Proof in the paper; checked on all F₃ codes with n ≤ 12 by the audit and for n ≤ 40 (partly sampled) and F₉ in `code/char3/`.

**Proof idea.** A codeword in C ∩ C^⊥ gives polynomials L, H of degree < d = deg g with g·g* | L + x^n H.
If z²−z+1 has no root in K, then g·g* also divides L² − LH + H², which has too small a degree, so it is 0, and
then L = H = 0. If K contains a cube root of unity ω, then g·g* | (L + ωH)(x^n − ω²). Reflecting this
(g·g* is self-reciprocal) and combining the two relations kills L + ωH. In the same way L + ω²H = 0, so
L = H = 0.

## Files

| File | What it is |
|---|---|
| `paper/paper.pdf` (`paper.tex`) | the paper (v1.2): statements, full proofs, computations, Lean section |
| `paper/audit.py` (+ `paper/code/lcd2*.c`) | recomputes every number printed in the paper; prints ALL OK (`python -I audit.py`, needs sympy and gcc; the F_31 census takes several minutes) |
| `code/char3/` | characteristic-3 scripts, output and `RESULT.md` |
| `lean/LcdFull.lean` | **Lean 4.36 + Mathlib, the whole theorem.** `lcd_of_dvd` covers every field with (3:K) ≠ 0 at the codeword level. `binary_lcd` covers every divisor of (X^{2a}+X^a+1)^{2^T} over F₂. `#print axioms` reports only propext, Classical.choice and Quot.sound |
| `lean/LcdFullMut1.lean`, `LcdFullMut2.lean` | mutation controls (g ∣ … instead of g·g* ∣ …; hypothesis (3:K) ≠ 0 removed); neither compiles |
| `lean/LcdKey.lean`, `LcdKeyMut.lean` | v1.0: the algebraic core over F₂ only, plus its mutation |
| `code/lcd.py`, `lcd_gen.py` | program 1: Gram-matrix rank over GF(2), the conjecture's codes and the control Φ₅ |
| `code/lcd2.c`, `lcd2m.c` | program 2 (C, a different method: dual basis via RREF, then rank [G; C^⊥] = n), lengths up to 1152; control Φ₅ |
| `code/crit.py` (`python crit.py div`) | every divisor of (x^{2a}+x^a+1)^{2^T}, a ≤ 12, T ≤ 2: 1510 codes (1010 not self-reciprocal), all LCD |
| `code/crit2.py` | the exact hull formula against the direct Gram rank: 6000 random (g, n), no mismatch |
| `code/fq_gen.py`, `fq_gen_q1.py` | F_p for p = 5, 11, 17, 7 (n ≤ 12) and 13, 19, 31, 37 (n ≤ 10): all LCD; p = 3: 98/180 not LCD |
| `code/fq_test.py` | v1.0 F_q check |
| `data/run_*.txt` | outputs of all runs above |

## Reproduce

```
cd code
python lcd.py 7
python lcd_gen.py
python crit.py div
python crit2.py
python fq_gen.py
python fq_gen_q1.py
gcc -O2 -o lcd2 lcd2.c && ./lcd2 1 7      # v = 1, T = 7
gcc -O2 -o lcd2m lcd2m.c && ./lcd2m 0 3 phi5
```
Python scripts need sympy (fq_gen*). Lean: place `lean/LcdFull.lean` in a Lean 4.36 project with Mathlib and run
`lake env lean LcdFull.lean`.

## Versions
* v1.0 (5 Dec 2026, doi:10.5281/zenodo.24851005): the conjecture, via self-reciprocal g and q ≡ 2 (mod 3); Lean for the algebraic core.
* v1.1 (5 Dec 2026): every characteristic ≠ 3, any g with g(0) ≠ 0, all divisors of trinomial powers, exact hull formula, and the full Lean formalisation.

## Licence and disclosure
Code: MIT. Text, data, note: CC BY 4.0. Computations and drafting were assisted by an AI system (Claude, Anthropic);
all results were checked as described above.
