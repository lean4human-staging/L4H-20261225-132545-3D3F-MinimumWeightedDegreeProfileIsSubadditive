import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (a : Fin (m + n + 1) → Fin (m + n + 1) → ℝ),
    (∀ i j, a i j = a j i) →
    (∀ i, a i i = 0) →
    ∀ (s t : ℝ),
      (∀ E : Finset (Fin (m + n + 1)), E.card = m + 1 →
        ∃ j ∈ E, (∑ i ∈ E, a i j) ≤ s) →
      (∀ E : Finset (Fin (m + n + 1)), E.card = n + 1 →
        ∃ j ∈ E, (∑ i ∈ E, a i j) ≤ t) →
      ∃ j : Fin (m + n + 1), (∑ i, a i j) ≤ s + t
