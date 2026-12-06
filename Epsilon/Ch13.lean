import Mathlib

/-! 第13章　一様収束の極限は連続 -/

namespace Ch13

-- 13.2 0 ≤ x < 1 なら xⁿ は 0 に収束する
open Filter Topology

example (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

-- 13.6 一様収束の極限は連続（ε/3 論法）
theorem unif_limit_cont (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (a : ℝ)
    (hu : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x,
      |F n x - f x| < ε)
    (hc : ∀ n, ∀ ε > 0, ∃ δ > 0, ∀ x,
      |x - a| < δ → |F n x - F n a| < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ x,
      |x - a| < δ → |f x - f a| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 3) (by linarith)
  obtain ⟨δ, hδ, h⟩ := hc N (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have e₁ : |f x - F N x| < ε / 3 := by
    rw [abs_sub_comm]
    exact hN N le_rfl x
  have e₂ := h x hx
  have e₃ := hN N le_rfl a
  calc |f x - f a|
      = |(f x - F N x) + (F N x - F N a)
          + (F N a - f a)| := by ring_nf
    _ ≤ |f x - F N x| + |F N x - F N a|
          + |F N a - f a| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

-- 13.7 Mathlib の定理と照らし合わせる
open Filter Topology

example (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hu : TendstoUniformly F f atTop)
    (hc : ∀ n, Continuous (F n)) : Continuous f :=
  hu.continuous (Frequently.of_forall hc)

end Ch13
