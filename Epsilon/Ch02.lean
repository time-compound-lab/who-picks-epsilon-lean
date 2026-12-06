import Mathlib

/-! 第2章　「収束しない」を書く -/

namespace Ch02

-- 2.3 収束の定義の否定
example (a : ℕ → ℝ) (L : ℝ) :
    ¬ (∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) ↔
      ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |a n - L| := by
  push Not
  rfl

-- 2.5 1/n は -1 に収束しない
open Filter Topology

theorem not_tendsto_neg_one :
    ¬ Tendsto (fun n : ℕ ↦ (1 : ℝ) / n)
      atTop (𝓝 (-1)) := by
  rw [Metric.tendsto_atTop]
  push Not
  refine ⟨1, one_pos, fun N ↦ ⟨N, le_refl N, ?_⟩⟩
  rw [Real.dist_eq, sub_neg_eq_add]
  have h : (0 : ℝ) ≤ 1 / N := by positivity
  rw [abs_of_nonneg (by linarith)]
  linarith

-- 2.6 透の答案は、どんな関数でも偽になる
theorem wrong_negation (f : ℝ → ℝ) (a : ℝ) :
    ¬ ∃ ε > 0, ∀ δ > 0, ∀ x,
      |x - a| < δ → ε ≤ |f x - f a| := by
  rintro ⟨ε, hε, h⟩
  have h' := h 1 one_pos a (by simp)
  simp at h'
  linarith

-- 2.6 連続性の定義の否定
example (f : ℝ → ℝ) (a : ℝ) :
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x,
        |x - a| < δ → |f x - f a| < ε) ↔
      ∃ ε > 0, ∀ δ > 0, ∃ x,
        |x - a| < δ ∧ ε ≤ |f x - f a| := by
  push Not
  rfl

-- 2.7 段差の関数は 0 で連続でない
noncomputable def step (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

theorem step_not_cont :
    ¬ ∀ ε > 0, ∃ δ > 0, ∀ x,
      |x - 0| < δ → |step x - step 0| < ε := by
  push Not
  refine ⟨1 / 2, by norm_num, fun δ hδ ↦
    ⟨-(δ / 2), ?_, ?_⟩⟩
  · rw [sub_zero, abs_neg, abs_of_pos (by positivity)]
    linarith
  · have h : ¬ (0 : ℝ) ≤ -(δ / 2) := by linarith
    simp [step, h]
    norm_num

end Ch02
