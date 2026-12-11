import Mathlib

-- Lemma (rotation): M ≥ 1, α = √2/M, P = 256 M (M+3). For every p ≥ 1, θ ∈ ℝ and
-- 0 ≤ a ≤ 3/4, some integer 0 ≤ j ≤ P p satisfies {θ + j p α} ∈ [a, a + 1/4],
-- where {t} = t - ⌊t⌋ is `Int.fract t`.
def wishpool_target_prop : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ p : ℕ, 1 ≤ p → ∀ θ : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 3 / 4 →
    ∃ j : ℕ, j ≤ 256 * M * (M + 3) * p ∧
      Int.fract (θ + (j : ℝ) * (p : ℝ) * (Real.sqrt 2 / (M : ℝ))) ∈ Set.Icc a (a + 1 / 4)
