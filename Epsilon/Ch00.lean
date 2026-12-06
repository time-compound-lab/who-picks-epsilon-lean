import Mathlib

/-! はじめに -/

namespace Ch00

-- Lean の最小限のおさらい
example : ∀ x : ℝ, ∃ y : ℝ, x < y := by
  intro x
  use x + 1
  linarith

example (h : ∃ n : ℕ, 10 < n) : ∃ m : ℕ, 9 < m := by
  obtain ⟨n, hn⟩ := h
  use n
  omega

end Ch00
