import Mathlib

/-! 第11章　一様連続 -/

namespace Ch11

-- 11.5 一様連続の定義
example (f : ℝ → ℝ) (s : Set ℝ) :
    UniformContinuousOn f s ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s,
        dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuousOn_iff

-- 11.6 x² は実数全体では一様連続でない
theorem sq_not_unif :
    ¬ ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ,
      |x - y| < δ → |x ^ 2 - y ^ 2| < ε := by
  push Not
  refine ⟨1, one_pos, fun δ hδ ↦
    ⟨1 / δ + δ / 2, 1 / δ, ?_, ?_⟩⟩
  · have e : 1 / δ + δ / 2 - 1 / δ = δ / 2 := by ring
    rw [e, abs_of_pos (by positivity)]
    linarith
  · have key :
        (1 / δ + δ / 2) ^ 2 - (1 / δ) ^ 2
          = 1 + δ ^ 2 / 4 := by
      field_simp
      ring
    rw [key, abs_of_pos (by positivity)]
    nlinarith [sq_nonneg δ]

-- 11.8 ハイネの定理
example (f : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    UniformContinuousOn f (Set.Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hf

end Ch11
