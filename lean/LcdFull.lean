import Mathlib

open Polynomial Finset

variable {K : Type*} [Field K]

/-- Over a field with no root of `z² - z + 1`, `L² - LH + H² = 0` forces `L = H = 0`. -/
lemma form_ne_zero (hK : ∀ z : K, z ^ 2 - z + 1 ≠ 0) {L H : K[X]} (hL : L ≠ 0)
    (hle : H.natDegree ≤ L.natDegree) : L ^ 2 - L * H + H ^ 2 ≠ 0 := by
  intro h0
  set e := L.natDegree
  have hc := congrArg (fun p => p.coeff (e + e)) h0
  simp only [coeff_add, coeff_sub, coeff_zero] at hc
  have hLL : (L ^ 2).coeff (e + e) = L.leadingCoeff ^ 2 := by
    rw [pow_two, coeff_mul_degree_add_degree, pow_two]
  have hl : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hL
  by_cases hH : H = 0
  · subst hH; simp [hLL] at hc; exact hL hc
  rcases lt_or_eq_of_le hle with hlt | heq
  · have h1 : (L * H).coeff (e + e) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (L * H).natDegree ≤ L.natDegree + H.natDegree := natDegree_mul_le
        _ < e + e := by omega
    have h2 : (H ^ 2).coeff (e + e) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (H ^ 2).natDegree ≤ 2 * H.natDegree := natDegree_pow_le
        _ < e + e := by omega
    rw [hLL, h1, h2] at hc
    simp at hc; exact hL hc
  · have hh : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH
    have h1 : (L * H).coeff (e + e) = L.leadingCoeff * H.leadingCoeff := by
      have : e + e = L.natDegree + H.natDegree := by rw [heq]
      rw [this, coeff_mul_degree_add_degree]
    have h2 : (H ^ 2).coeff (e + e) = H.leadingCoeff ^ 2 := by
      have : e + e = H.natDegree + H.natDegree := by rw [heq]
      rw [this, pow_two, coeff_mul_degree_add_degree, pow_two]
    rw [hLL, h1, h2] at hc
    apply hK (L.leadingCoeff / H.leadingCoeff)
    field_simp
    linear_combination hc

lemma form_zero (hK : ∀ z : K, z ^ 2 - z + 1 ≠ 0) {L H : K[X]}
    (h : L ^ 2 - L * H + H ^ 2 = 0) : L = 0 ∧ H = 0 := by
  by_cases hL : L = 0
  · subst hL; refine ⟨rfl, ?_⟩; simpa using h
  by_cases hH : H = 0
  · subst hH; exact absurd (by simpa using h) hL
  rcases le_total H.natDegree L.natDegree with hle | hle
  · exact absurd h (form_ne_zero hK hL hle)
  · have h' : H ^ 2 - H * L + L ^ 2 = 0 := by rw [← h]; ring
    exact absurd h' (form_ne_zero hK hH hle)

/-- Algebraic core: `M ∣ X^{2n}+X^n+1`, `M ∣ L + X^n H`, `deg L, deg H < m`, `deg M = 2m` ⇒ `L = H = 0`. -/
theorem core (hK : ∀ z : K, z ^ 2 - z + 1 ≠ 0) (n m : ℕ) (M L H : K[X])
    (hM : M ∣ X ^ (2 * n) + X ^ n + 1) (hdiv : M ∣ L + X ^ n * H) (hMd : M.natDegree = 2 * m)
    (hLd : L.natDegree < m) (hHd : H.natDegree < m) : L = 0 ∧ H = 0 := by
  have hid : L ^ 2 - L * H + H ^ 2 =
      (L + X ^ n * H) * (L + X ^ (2 * n) * H) -
      (X ^ (2 * n) + X ^ n + 1) * (L * H + (X ^ n - 1) * H ^ 2) := by ring
  have hd : M ∣ L ^ 2 - L * H + H ^ 2 := by
    rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hM _)
  have hdeg : (L ^ 2 - L * H + H ^ 2).natDegree < M.natDegree := by
    rw [hMd]
    have a1 : (L ^ 2).natDegree < 2 * m := lt_of_le_of_lt natDegree_pow_le (by omega)
    have a2 : (L * H).natDegree < 2 * m := lt_of_le_of_lt natDegree_mul_le (by omega)
    have a3 : (H ^ 2).natDegree < 2 * m := lt_of_le_of_lt natDegree_pow_le (by omega)
    exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt a1 a2)) a3)
  exact form_zero hK (eq_zero_of_dvd_of_natDegree_lt hd hdeg)

/-! ## Fields containing a primitive cube root of unity (e.g. `F_q`, `q ≡ 1 mod 3`). -/

lemma dvd_reflect {M P : K[X]} {d N : ℕ} (hMs : reflect (2 * d) M = M) (hMd : M.natDegree = 2 * d)
    (hM0 : M ≠ 0) (hP : P.natDegree ≤ N) (hdiv : M ∣ P) : M ∣ reflect N P := by
  obtain ⟨Q, rfl⟩ := hdiv
  by_cases hQ : Q = 0
  · subst hQ; simp
  have hdeg : M.natDegree + Q.natDegree ≤ N := by rwa [natDegree_mul hM0 hQ] at hP
  have hN : N = 2 * d + (N - 2 * d) := by omega
  rw [hN, reflect_mul M Q (le_of_eq hMd) (by omega), hMs]
  exact dvd_mul_right _ _

lemma sq_ne_one (h3 : (3 : K) ≠ 0) {r : K} (hr : r ^ 2 + r + 1 = 0) : 1 - r ^ 2 ≠ 0 := by
  intro h1
  apply h3
  linear_combination (2 - r) * hr + (1 - r) * h1

/-- If `r² + r + 1 = 0`, `M` is self-reciprocal of degree `2d`, `deg A < d` and
`M ∣ A (X^n - r)`, then `A = 0`. -/
lemma kill (h3 : (3 : K) ≠ 0) (r : K) (hr : r ^ 2 + r + 1 = 0) (n d : ℕ) (M A : K[X])
    (hM0 : M ≠ 0) (hMs : reflect (2 * d) M = M) (hMd : M.natDegree = 2 * d)
    (hA : A.natDegree < d) (hdiv : M ∣ A * (X ^ n - C r)) : A = 0 := by
  have hXd : (X ^ n - C r : K[X]).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (by simp)
  have hAd : A.natDegree ≤ d - 1 := by omega
  have h1 : M ∣ reflect (d - 1 + n) (A * (X ^ n - C r)) :=
    dvd_reflect hMs hMd hM0 ((natDegree_mul_le).trans (by omega)) hdiv
  rw [reflect_mul A _ hAd hXd, reflect_sub, reflect_monomial, reflect_C, revAt_le (le_refl n),
    Nat.sub_self, pow_zero] at h1
  set A' := reflect (d - 1) A
  have h2 : M ∣ A * A' * C (1 - r ^ 2) := by
    have e : A * A' * C (1 - r ^ 2) =
        A * (A' * (1 - C r * X ^ n)) + C r * A' * (A * (X ^ n - C r)) := by
      simp only [map_sub, map_one, map_pow]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hdiv _)
  have h4 : M ∣ A * A' := by
    have hu : C (1 - r ^ 2) * C (1 - r ^ 2)⁻¹ = (1 : K[X]) := by
      rw [← C_mul, mul_inv_cancel₀ (sq_ne_one h3 hr), C_1]
    have : A * A' = A * A' * C (1 - r ^ 2) * C (1 - r ^ 2)⁻¹ := by
      rw [mul_assoc (A * A'), hu, mul_one]
    rw [this]; exact dvd_mul_of_dvd_left h2 _
  have hA'd : A'.natDegree ≤ d - 1 := natDegree_reflect_le.trans (max_le (le_refl _) hAd)
  have hlt : (A * A').natDegree < M.natDegree := by
    rw [hMd]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · omega
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  rcases mul_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt h4 hlt) with h | h
  · exact h
  · exact reflect_eq_zero_iff.mp h

theorem core_omega (h3 : (3 : K) ≠ 0) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (n d : ℕ) (M L H : K[X])
    (hM0 : M ≠ 0) (hM : M ∣ X ^ (2 * n) + X ^ n + 1) (hMs : reflect (2 * d) M = M)
    (hMd : M.natDegree = 2 * d) (hdiv : M ∣ L + X ^ n * H)
    (hLd : L.natDegree < d) (hHd : H.natDegree < d) : L = 0 ∧ H = 0 := by
  have hωC : (C ω) ^ 2 + C ω + 1 = (0 : K[X]) := by
    have := congrArg C hω; simpa [map_add, map_pow] using this
  have hω2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by linear_combination (ω ^ 2 - ω + 1) * hω
  have deg_lin : ∀ c : K, (L + C c * H).natDegree < d := fun c =>
    lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt hLd (lt_of_le_of_lt (natDegree_C_mul_le _ _) hHd))
  -- (L + X^n H)(X^n - ω²) = (L + ω H)(X^n - ω²) + H (X^{2n}+X^n+1)
  have hA : M ∣ (L + C ω * H) * (X ^ n - C (ω ^ 2)) := by
    have e : (L + C ω * H) * (X ^ n - C (ω ^ 2)) =
        (L + X ^ n * H) * (X ^ n - C (ω ^ 2)) - H * (X ^ (2 * n) + X ^ n + 1) := by
      simp only [map_pow]
      linear_combination (H * (X ^ n - C ω + 1)) * hωC
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_right hM _)
  have hB : M ∣ (L + C (ω ^ 2) * H) * (X ^ n - C ω) := by
    have e : (L + C (ω ^ 2) * H) * (X ^ n - C ω) =
        (L + X ^ n * H) * (X ^ n - C ω) - H * (X ^ (2 * n) + X ^ n + 1) := by
      simp only [map_pow]
      linear_combination (H * (X ^ n - C ω + 1)) * hωC
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_right hM _)
  have hA0 := kill h3 (ω ^ 2) hω2 n d M _ hM0 hMs hMd (deg_lin ω) hA
  have hB0 := kill h3 ω hω n d M _ hM0 hMs hMd (deg_lin (ω ^ 2)) hB
  have hne : ω - ω ^ 2 ≠ 0 := by
    intro e; apply h3; linear_combination (3 - 2 * ω) * hω + (-1 - 2 * ω) * e
  have hH : H = 0 := by
    have : C (ω - ω ^ 2) * H = 0 := by
      rw [map_sub]; linear_combination hA0 - hB0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (C_eq_zero.mp h) hne
    · exact h
  refine ⟨?_, hH⟩
  simpa [hH] using hA0

/-- Combined algebraic core for every field of characteristic `≠ 3`. -/
theorem core3 (h3 : (3 : K) ≠ 0) (n d : ℕ) (M L H : K[X]) (hM0 : M ≠ 0)
    (hM : M ∣ X ^ (2 * n) + X ^ n + 1) (hMs : reflect (2 * d) M = M)
    (hMd : M.natDegree = 2 * d) (hdiv : M ∣ L + X ^ n * H)
    (hLd : L.natDegree < d) (hHd : H.natDegree < d) : L = 0 ∧ H = 0 := by
  by_cases hK : ∀ z : K, z ^ 2 - z + 1 ≠ 0
  · exact core hK n d M L H hM hdiv hMd hLd hHd
  · push_neg at hK
    obtain ⟨z, hz⟩ := hK
    exact core_omega h3 (-z) (by linear_combination hz) n d M L H hM0 hM hMs hMd hdiv hLd hHd

lemma selfrec (g : K[X]) : reflect (2 * g.natDegree) (g * g.reverse) = g * g.reverse := by
  rw [two_mul, reflect_mul g g.reverse (le_refl _) (reverse_natDegree_le g)]
  show reflect g.natDegree g * reflect g.natDegree (reflect g.natDegree g) = _
  rw [reflect_reflect, mul_comm]; rfl

/-- Inner product of the generator row `X^i g` with a word `c` of length `n`, as a coefficient of
`c * reverse g`. -/
lemma inner_eq (g c : K[X]) (n i : ℕ) (hi : i + g.natDegree < n) :
    ∑ t ∈ range n, (X ^ i * g).coeff t * c.coeff t = (c * g.reverse).coeff (i + g.natDegree) := by
  set d := g.natDegree
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- both sides equal ∑_{u < n} w u * c.coeff u with w u = if i ≤ u then g.coeff (u-i) else 0
  have hL : ∀ t, (X ^ i * g).coeff t = if i ≤ t then g.coeff (t - i) else 0 := by
    intro t; rw [coeff_X_pow_mul']
  have hR : ∀ u ∈ range (i + d).succ, c.coeff u * g.reverse.coeff (i + d - u)
      = (if i ≤ u then g.coeff (u - i) else 0) * c.coeff u := by
    intro u hu
    rw [mem_range] at hu
    rw [coeff_reverse]
    by_cases hiu : i ≤ u
    · rw [if_pos hiu, revAt_le (by omega)]
      have : d - (i + d - u) = u - i := by omega
      rw [this, mul_comm]
    · rw [if_neg hiu, revAt_eq_self_of_lt (by omega)]
      rw [coeff_eq_zero_of_natDegree_lt (p := g) (by omega)]; simp
  rw [sum_congr rfl hR]
  simp_rw [hL]
  symm
  apply sum_subset
  · intro u hu; rw [mem_range] at hu ⊢; omega
  · intro u hu hnot
    rw [mem_range] at hu hnot
    have : i ≤ u := by omega
    rw [if_pos this, coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- **Main theorem.** Let `K` be any field of characteristic `≠ 3`, `g(0) ≠ 0`, `deg g = d ≤ n`, and
`g · reverse g ∣ X^{2n} + X^n + 1`. If a codeword `a g` (`deg a < n - d`) of the code `⟨g⟩ ⊆ K^n`
is orthogonal to every generator `X^i g`, `i < n - d`, then `a = 0`. So `⟨g⟩` is LCD. -/
theorem lcd_of_dvd (h3 : (3 : K) ≠ 0) (g a : K[X]) (n : ℕ)
    (hg0 : g.coeff 0 ≠ 0) (hdn : g.natDegree ≤ n)
    (hM : g * g.reverse ∣ X ^ (2 * n) + X ^ n + 1)
    (ha : a = 0 ∨ a.natDegree + g.natDegree < n)
    (horth : ∀ i, i + g.natDegree < n →
      ∑ t ∈ range n, (X ^ i * g).coeff t * (a * g).coeff t = 0) : a = 0 := by
  rcases ha with ha | ha
  · exact ha
  set d := g.natDegree
  have hg : g ≠ 0 := by rintro rfl; simp at hg0
  have hrevd : g.reverse.natDegree = d := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg0)]; simp; rfl
  have hrev0 : g.reverse ≠ 0 := by
    intro h; rw [reverse_eq_zero] at h; exact hg h
  set M := g * g.reverse with hMdef
  have hMd : M.natDegree = 2 * d := by
    rw [hMdef, natDegree_mul hg hrev0, hrevd]; ring
  set P := a * M with hP
  -- vanishing coefficients d ≤ s < n
  have hvan : ∀ s, d ≤ s → s < n → P.coeff s = 0 := by
    intro s hs1 hs2
    have h := horth (s - d) (by omega)
    rw [inner_eq g (a * g) n (s - d) (by omega)] at h
    have : s - d + d = s := by omega
    rw [this] at h
    rw [hP, hMdef, ← mul_assoc]; exact h
  have hPdeg : P.natDegree < n + d := by
    rw [hP]
    calc (a * M).natDegree ≤ a.natDegree + M.natDegree := natDegree_mul_le
      _ = a.natDegree + 2 * d := by rw [hMd]
      _ < n + d := by omega
  -- split P = L + X^n H
  set L : K[X] := ∑ m ∈ range d, monomial m (P.coeff m) with hLdef
  set H : K[X] := ∑ m ∈ range d, monomial m (P.coeff (n + m)) with hHdef
  have hLc : ∀ t, L.coeff t = if t < d then P.coeff t else 0 := by
    intro t; simp [hLdef, coeff_monomial, Finsupp.single_apply, mem_range]
  have hHc : ∀ t, H.coeff t = if t < d then P.coeff (n + t) else 0 := by
    intro t; simp [hHdef, coeff_monomial, Finsupp.single_apply, mem_range]
  have hsplit : P = L + X ^ n * H := by
    ext t
    rw [coeff_add, coeff_X_pow_mul', hLc]
    by_cases h1 : t < d
    · rw [if_pos h1, if_neg (by omega)]; simp
    · rw [if_neg h1, zero_add]
      by_cases h2 : n ≤ t
      · rw [if_pos h2, hHc]
        by_cases h3 : t - n < d
        · rw [if_pos h3]; congr 1; omega
        · rw [if_neg h3]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [if_neg h2]; exact hvan t (by omega) (by omega)
  have hLd : L.natDegree < d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · exact Or.inr h0
    left
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) ?_) (by omega)
    intro m hm; rw [mem_range] at hm
    exact (natDegree_monomial_le _).trans (by omega)
  have hHd : H.natDegree < d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · exact Or.inr h0
    left
    apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := d - 1) ?_) (by omega)
    intro m hm; rw [mem_range] at hm
    exact (natDegree_monomial_le _).trans (by omega)
  have hM0 : M ≠ 0 := mul_ne_zero hg hrev0
  rcases Nat.eq_zero_or_pos d with hd | hd0
  · -- d = 0: all coefficients of P below n vanish and deg P < n, so P = 0
    have hP0 : a * M = 0 := by
      rw [← hP]; ext t
      by_cases ht : t < n
      · exact hvan t (by omega) ht
      · simp only [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact (mul_eq_zero.mp hP0).resolve_right hM0
  rcases hLd with hLd | hLd
  · rcases hHd with hHd | hHd
    · have hdvd : M ∣ L + X ^ n * H := ⟨a, by rw [← hsplit, hP, mul_comm]⟩
      obtain ⟨hL0, hH0⟩ := core3 h3 n d M L H hM0 hM (selfrec g) hMd hdvd hLd hHd
      have hP0 : a * M = 0 := by rw [← hP, hsplit, hL0, hH0]; simp
      exact (mul_eq_zero.mp hP0).resolve_right hM0
    · omega
  · omega


/-! ## The binary corollary: every divisor of `(X^{2a}+X^a+1)^{2^T}` gives an LCD code. -/

section Binary

local notation "P2" a => (X ^ (2 * a) + X ^ a + 1 : (ZMod 2)[X])

lemma tri_natDegree (a : ℕ) (ha : 1 ≤ a) : (P2 a).natDegree = 2 * a := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · simp; omega
    · simp
  · simp [coeff_X_pow, coeff_one]; split_ifs <;> first | omega | decide

lemma tri_reverse (a : ℕ) (ha : 1 ≤ a) : (P2 a).reverse = P2 a := by
  ext k
  rw [coeff_reverse, tri_natDegree a ha]
  by_cases hk : k ≤ 2 * a
  · rw [revAt_le hk]
    simp only [coeff_add, coeff_X_pow, coeff_one]
    split_ifs <;> first | rfl | omega
  · rw [revAt_eq_self_of_lt (by omega)]

lemma reverse_pow_domain {R : Type*} [Semiring R] [NoZeroDivisors R] (f : R[X]) (k : ℕ) :
    (f ^ k).reverse = f.reverse ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← C_1, reverse_C]
  | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

lemma tri_pow_sq (a T : ℕ) :
    (P2 a) ^ (2 ^ T) * (P2 a) ^ (2 ^ T) =
      X ^ (2 * (2 * a * 2 ^ T)) + X ^ (2 * a * 2 ^ T) + 1 := by
  rw [← pow_add, ← two_mul, ← pow_succ']
  rw [add_pow_char_pow, add_pow_char_pow, one_pow, ← pow_mul, ← pow_mul]
  congr 2 <;> ring_nf

/-- **Corollary (binary).** Let `a ≥ 1`, `T ≥ 0`, `n = 2a·2^T` and `g ∣ (X^{2a}+X^a+1)^{2^T}` over `F₂`.
Then the polycyclic code `⟨g⟩ ⊆ F₂^n` is LCD: a codeword `c g` orthogonal to all generators is `0`. -/
theorem binary_lcd (a T : ℕ) (ha1 : 1 ≤ a) (g c : (ZMod 2)[X])
    (hgf : g ∣ (P2 a) ^ (2 ^ T))
    (hc : c = 0 ∨ c.natDegree + g.natDegree < 2 * a * 2 ^ T)
    (horth : ∀ i, i + g.natDegree < 2 * a * 2 ^ T →
      ∑ t ∈ range (2 * a * 2 ^ T), (X ^ i * g).coeff t * (c * g).coeff t = 0) : c = 0 := by
  set f := (P2 a) ^ (2 ^ T) with hf
  have hP0 : (P2 a) ≠ 0 := by
    intro h; have := tri_natDegree a ha1; rw [h] at this; simp at this; omega
  have hf0 : f ≠ 0 := pow_ne_zero _ hP0
  -- g(0) ≠ 0 because f(0) = 1
  have hg0 : g.coeff 0 ≠ 0 := by
    obtain ⟨h, hh⟩ := hgf
    intro h0
    have : f.coeff 0 = 0 := by rw [hh, mul_coeff_zero, h0, zero_mul]
    rw [hf, coeff_zero_eq_eval_zero, eval_pow] at this
    simp only [eval_add, eval_pow, eval_X, eval_one] at this
    rw [zero_pow (by omega), zero_pow (by omega)] at this
    simp at this
  have hdn : g.natDegree ≤ 2 * a * 2 ^ T := by
    have h1 := natDegree_le_of_dvd hgf hf0
    rw [hf, natDegree_pow, tri_natDegree a ha1] at h1
    linarith [h1, show 2 ^ T * (2 * a) = 2 * a * 2 ^ T by ring]
  have hrev : g.reverse ∣ f := by
    obtain ⟨h, hh⟩ := hgf
    refine ⟨h.reverse, ?_⟩
    rw [← reverse_mul_of_domain, ← hh, hf, reverse_pow_domain, tri_reverse a ha1]
  have hM : g * g.reverse ∣ X ^ (2 * (2 * a * 2 ^ T)) + X ^ (2 * a * 2 ^ T) + 1 := by
    rw [← tri_pow_sq]; exact mul_dvd_mul hgf hrev
  exact lcd_of_dvd (K := ZMod 2) (by decide) g c _ hg0 hdn hM hc horth

end Binary

#print axioms lcd_of_dvd
#print axioms binary_lcd
