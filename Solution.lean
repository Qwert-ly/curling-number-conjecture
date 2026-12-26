module

public import Curling

public section

/-!
# Proofs of the five advertised claims

This module imports the completed proofs only. The argument for the eight-entry bound uses the orbit definitions but not the general theorem.

Proof credit: @Qwert-ly.
-/

open Arxiv.«0912.2382»

namespace Curling

/-- Every nonempty finite list of integers eventually has curling number one. -/
theorem termination (L : List ℤ) (h : L ≠ []) : ∃ m, k (S L m) = 1 := by
  exact curling_number_conjecture L h

/-- If the extension is continued, ones occur arbitrarily late. -/
theorem recurrence (L : List ℤ) (h : L ≠ []) (N : ℕ) :
    ∃ m ≥ N, k (S L m) = 1 := by
  exact curling_number_one_often L h N

/-- If no earlier stage has curling number one, a seed over the integers from 2 to its length plus 1 realizes the same outputs through the indicated stage, inclusive. -/
theorem finiteTrace {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i < t, k (S L i) ≠ 1) :
    ∃ R : List ℤ, R.length = L.length ∧ (∀ x ∈ R, 2 ≤ x ∧ x ≤ (L.length : ℤ)+1) ∧
      ∀ i ≤ t, k (S R i) = k (S L i) := by
  exact UniformSeeds.finite_trace ne t alive

/-- For a fixed length, a single finite wait works for all nonempty integer starts. -/
theorem uniform (n : ℕ) :
    ∃ u, ∀ L : List ℤ, L.length = n → L ≠ [] → ∃ i ≤ u, k (S L i) = 1 := by
  exact UniformSeeds.uniform_by_length n

/-- Among all eight-integer starts, the largest possible wait before the first appended one is exactly 58. The witness writes one on move 59. -/
theorem eight :
    (∀ L : List ℤ, L.length = 8 → ∃ i ≤ 58, k (S L i) = 1) ∧
    k (S [2,3,2,2,2,3,2,3] 58) = 1 ∧
    ∀ i < 58, k (S [2,3,2,2,2,3,2,3] i) ≠ 1 := by
  exact eight_integer_wait

end Curling
