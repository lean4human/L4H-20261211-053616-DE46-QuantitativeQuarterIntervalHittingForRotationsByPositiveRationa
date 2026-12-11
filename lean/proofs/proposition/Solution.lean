import Target

/-- Orbit of a positive step `δ` meets `[c, c + δ)` modulo one within `≈ 1/δ` steps. -/
lemma hit_up (δ : ℝ) (hδ : 0 < δ) (θ c : ℝ) :
    ∃ m : ℕ, ((m : ℝ) - 1) * δ < 1 ∧
      ∃ z : ℤ, c ≤ θ + m * δ - z ∧ θ + m * δ - z < c + δ := by
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, θ - c ≤ (z : ℝ) ∧ (z : ℝ) < θ - c + 1 :=
    ⟨⌈θ - c⌉, Int.le_ceil _, Int.ceil_lt_add_one _⟩
  obtain ⟨y, hy0, hyδ⟩ : ∃ y : ℝ, 0 ≤ y ∧ y * δ = (z : ℝ) + c - θ :=
    ⟨((z : ℝ) + c - θ) / δ, div_nonneg (by linarith) hδ.le, div_mul_cancel₀ _ hδ.ne'⟩
  have hc1 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hc2 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have h1 := mul_lt_mul_of_pos_right hc1 hδ
  have h2 := mul_le_mul_of_nonneg_right hc2 hδ.le
  refine ⟨⌈y⌉₊, ?_, z, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Same as `hit_up`, for a step of either sign. -/
lemma hit (ε : ℝ) (hε : ε ≠ 0) (θ c : ℝ) :
    ∃ m : ℕ, ((m : ℝ) - 1) * |ε| < 1 ∧
      ∃ z : ℤ, c - |ε| ≤ θ + m * ε - z ∧ θ + m * ε - z ≤ c + |ε| := by
  rcases lt_or_gt_of_ne hε with h | h
  · obtain ⟨m, hm, z, h1, h2⟩ := hit_up (-ε) (by linarith) (-θ) (-c)
    rw [abs_of_neg h]
    refine ⟨m, hm, -z, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · obtain ⟨m, hm, z, h1, h2⟩ := hit_up ε h θ c
    rw [abs_of_pos h]
    refine ⟨m, hm, z, ?_, ?_⟩ <;> nlinarith

/-- Diophantine lower bound: `‖n √2 / M‖ ≥ 1 / (M (M+3) n)` when the distance is at most `1/17`. -/
lemma dioph (n : ℕ) (hn : 1 ≤ n) (M : ℕ) (hM : 1 ≤ M) (r : ℤ)
    (hsmall : |(n : ℝ) * (Real.sqrt 2 / M) - r| ≤ 1 / 17) :
    1 ≤ |(n : ℝ) * (Real.sqrt 2 / M) - r| * ((M * (M + 3) * n : ℕ) : ℝ) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 < 3 / 2 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (n : ℝ) * Real.sqrt 2 - ((r * M : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (n : ℝ) * Real.sqrt 2 + ((r * M : ℤ) : ℝ) := ⟨_, rfl⟩
  have hirr : Irrational ((n : ℝ) * Real.sqrt 2) :=
    irrational_sqrt_two.natCast_mul (by omega)
  have hu0 : u ≠ 0 := by rw [hu]; exact (hirr.sub_intCast _).ne_zero
  have hv0 : v ≠ 0 := by rw [hv]; exact (hirr.add_intCast _).ne_zero
  have huv : u * v = ((2 * (n : ℤ) ^ 2 - (r * M) ^ 2 : ℤ) : ℝ) := by
    rw [hu, hv]; push_cast; linear_combination ((n : ℝ) ^ 2) * hs
  have hz : (2 * (n : ℤ) ^ 2 - (r * M) ^ 2 : ℤ) ≠ 0 := by
    intro h
    apply mul_ne_zero hu0 hv0
    rw [huv, h, Int.cast_zero]
  have h1 : (1 : ℝ) ≤ |u| * |v| := by
    rw [← abs_mul, huv]
    exact_mod_cast Int.one_le_abs hz
  have hε : (n : ℝ) * (Real.sqrt 2 / M) - r = u / M := by
    rw [hu]; push_cast; field_simp
  rw [hε, abs_div, abs_of_pos hM0] at hsmall
  rw [hε, abs_div, abs_of_pos hM0]
  have hu_le : |u| ≤ M / 17 := by
    rw [div_le_iff₀ hM0] at hsmall; linarith
  have hv_eq : v = 2 * (n : ℝ) * Real.sqrt 2 - u := by rw [hu, hv]; ring
  have hv_le : |v| ≤ ((M : ℝ) + 3) * n := by
    have h2 := le_abs_self u
    have h3 := neg_abs_le u
    have h4 : 2 * (n : ℝ) * Real.sqrt 2 ≤ 3 * n := by
      nlinarith [mul_le_mul_of_nonneg_left hs1.le (by positivity : (0 : ℝ) ≤ n)]
    have h5 : (M : ℝ) / 17 ≤ M * n := by
      nlinarith [mul_le_mul_of_nonneg_left hn1 hM0.le]
    have h6 : 0 ≤ 2 * (n : ℝ) * Real.sqrt 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  push_cast
  calc (1 : ℝ) ≤ |u| * |v| := h1
    _ ≤ |u| * (((M : ℝ) + 3) * n) := mul_le_mul_of_nonneg_left hv_le (abs_nonneg u)
    _ = |u| / M * ((M : ℝ) * (M + 3) * n) := by
      rw [div_mul_eq_mul_div, eq_div_iff hM0.ne']; ring

theorem wishpool_solution : wishpool_target_prop := by
  intro M hM p hp θ a ha0 ha1
  obtain ⟨k, hk0, hk16, hkr⟩ :=
    Real.exists_nat_abs_mul_sub_round_le ((p : ℝ) * (Real.sqrt 2 / M)) (n := 16) (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = round ((k : ℝ) * ((p : ℝ) * (Real.sqrt 2 / M))) := ⟨_, rfl⟩
  rw [← hr] at hkr
  have hεeq : (k : ℝ) * ((p : ℝ) * (Real.sqrt 2 / M)) - r =
      ((k * p : ℕ) : ℝ) * (Real.sqrt 2 / M) - r := by
    push_cast; ring
  have hsmall : |((k * p : ℕ) : ℝ) * (Real.sqrt 2 / M) - r| ≤ 1 / 17 := by
    rw [← hεeq]; exact hkr.trans (by norm_num)
  have hkp : 1 ≤ k * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hD := dioph (k * p) hkp M hM r hsmall
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((k * p : ℕ) : ℝ) * (Real.sqrt 2 / M) - r := ⟨_, rfl⟩
  rw [← hε] at hD hsmall
  have hε0 : ε ≠ 0 := by
    intro h; rw [h, abs_zero, zero_mul] at hD; linarith
  obtain ⟨m, hm, z, h1, h2⟩ := hit ε hε0 θ (a + 1 / 8)
  have habs : 0 ≤ |ε| := abs_nonneg ε
  have hmR : (m : ℝ) < ((M * (M + 3) * (k * p) : ℕ) : ℝ) + 1 := by
    by_contra hcon'
    have hcon := not_lt.mp hcon'
    nlinarith [mul_le_mul_of_nonneg_right hcon habs]
  have hmN : m ≤ M * (M + 3) * (k * p) := by
    have : m < M * (M + 3) * (k * p) + 1 := by exact_mod_cast hmR
    exact Nat.le_of_lt_succ this
  refine ⟨m * k, ?_, ?_⟩
  · calc m * k ≤ (M * (M + 3) * (k * p)) * k := Nat.mul_le_mul hmN le_rfl
      _ = M * (M + 3) * p * (k * k) := by ring
      _ ≤ M * (M + 3) * p * (16 * 16) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul hk16 hk16)
      _ = 256 * M * (M + 3) * p := by ring
  · have hw : Int.fract (θ + ((m * k : ℕ) : ℝ) * (p : ℝ) * (Real.sqrt 2 / M)) =
        θ + m * ε - z := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, z + m * r, ?_⟩
      rw [hε]; push_cast; ring
    rw [hw, Set.mem_Icc]
    constructor <;> linarith
