import Mathlib

open Polynomial

/-- In `(ZMod 2)[X]` every nonzero polynomial has leading coefficient 1. -/
lemma lc_one {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.leadingCoeff = 1 := by
  have h : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  generalize p.leadingCoeff = c at h ⊢
  fin_cases c
  · exact absurd rfl h
  · rfl

/-- Key lemma: over `F₂`, `L² + LH + H² = 0` forces `L = H = 0`. -/
lemma sq_add_mul_add_sq_eq_zero {L H : (ZMod 2)[X]} (hL : L ≠ 0)
    (hle : H.natDegree ≤ L.natDegree) : L ^ 2 + L * H + H ^ 2 ≠ 0 := by
  intro h0
  set a := L.natDegree
  have hc := congrArg (fun p => p.coeff (a + a)) h0
  simp only [coeff_add, coeff_zero] at hc
  have hLL : (L ^ 2).coeff (a + a) = 1 := by
    rw [pow_two, coeff_mul_degree_add_degree, lc_one hL, one_mul]
  by_cases hH : H = 0
  · subst hH; simp [hLL] at hc
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 : (L * H).coeff (a + a) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (L * H).natDegree ≤ L.natDegree + H.natDegree := natDegree_mul_le
        _ < a + a := by omega
    have h2 : (H ^ 2).coeff (a + a) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (H ^ 2).natDegree ≤ 2 * H.natDegree := natDegree_pow_le
        _ < a + a := by omega
    rw [hLL, h1, h2] at hc; simp at hc
  · have h1 : (L * H).coeff (a + a) = 1 := by
      have : a + a = L.natDegree + H.natDegree := by rw [heq]
      rw [this, coeff_mul_degree_add_degree, lc_one hL, lc_one hH, one_mul]
    have h2 : (H ^ 2).coeff (a + a) = 1 := by
      have : a + a = H.natDegree + H.natDegree := by rw [heq]
      rw [this, pow_two, coeff_mul_degree_add_degree, lc_one hH, one_mul]
    rw [hLL, h1, h2] at hc
    exact absurd hc (by decide)

lemma sq_form_zero {L H : (ZMod 2)[X]} (h : L ^ 2 + L * H + H ^ 2 = 0) : L = 0 ∧ H = 0 := by
  by_cases hL : L = 0
  · subst hL; refine ⟨rfl, ?_⟩; simpa using h
  by_cases hH : H = 0
  · subst hH; exact absurd (by simpa using h) hL
  rcases le_total H.natDegree L.natDegree with hle | hle
  · exact absurd h (sq_add_mul_add_sq_eq_zero hL hle)
  · have h' : H ^ 2 + H * L + L ^ 2 = 0 := by rw [← h]; ring
    exact absurd h' (sq_add_mul_add_sq_eq_zero hH hle)

/-- Core of the LCD argument: if `g² ∣ X^{2n}+X^n+1` and `g² ∣ L + X^n H` with
`deg L, deg H < deg g`, then `L = H = 0`. -/
theorem lcd_core (n : ℕ) (g L H : (ZMod 2)[X])
    (hg : g ^ 2 ∣ X ^ (2 * n) + X ^ n + 1) (hdiv : g ^ 2 ∣ L + X ^ n * H)
    (hLd : L.natDegree < g.natDegree) (hHd : H.natDegree < g.natDegree) : L = 0 ∧ H = 0 := by
  have two : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have hid : L ^ 2 + L * H + H ^ 2 =
      (L + X ^ n * H) * (L + X ^ (2 * n) * H) +
      (X ^ (2 * n) + X ^ n + 1) * (L * H + (1 + X ^ n) * H ^ 2) := by
    linear_combination (-(X ^ n * L * H + X ^ (2 * n) * L * H + X ^ n * H ^ 2 + X ^ (2 * n) * H ^ 2
      + X ^ (3 * n) * H ^ 2)) * two
  have hd : g ^ 2 ∣ L ^ 2 + L * H + H ^ 2 := by
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hg _)
  have hdeg : (L ^ 2 + L * H + H ^ 2).natDegree < (g ^ 2).natDegree := by
    rw [natDegree_pow]
    have a1 : (L ^ 2).natDegree < 2 * g.natDegree := lt_of_le_of_lt natDegree_pow_le (by omega)
    have a2 : (L * H).natDegree < 2 * g.natDegree := lt_of_le_of_lt natDegree_mul_le (by omega)
    have a3 : (H ^ 2).natDegree < 2 * g.natDegree := lt_of_le_of_lt natDegree_pow_le (by omega)
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a1 a2)) a3)
  exact sq_form_zero (eq_zero_of_dvd_of_natDegree_lt hd hdeg)

#print axioms lcd_core
