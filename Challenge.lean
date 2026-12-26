/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# The curling number conjecture and four consequences

The main assertion is Conjecture 1 of Chaffin and Sloane (arXiv:0912.2382). The two definitions below are the Formal Conjectures definitions at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with project-specific attributes removed. Each entry is one integer. The assertion concerns the first *output* equal to one, even if the given list contains ones. The last four statements are companion results. The intentional holes in this independent statement module are never imported by the solution.

Proof credit: @Qwert-ly.
-/

namespace Arxiv.«0912.2382»

/-- Greatest number of adjacent copies of one nonempty block ending at the right edge.
The prefix may be empty. For a nonempty word the set contains 1 and is bounded by its length. -/
noncomputable def k (S : List ℤ) : ℕ :=
  sSup {k : ℕ | ∃ X Y : List ℤ, Y ≠ [] ∧ S = X ++ (List.replicate k Y).flatten}

/-- The initial list after exactly n extensions. Stage 0 is the given list.
Writing the value computed at stage m is move m+1. -/
noncomputable def S (S₀ : List ℤ) (n : ℕ) : List ℤ :=
  match n with
  | 0 => S₀
  | n + 1 => (S S₀ n) ++ [Int.ofNat (k (S S₀ n))]

end Arxiv.«0912.2382»

open Arxiv.«0912.2382»

namespace Curling

/-- Every nonempty finite list of integers eventually has curling number one. -/
theorem termination (L : List ℤ) (h : L ≠ []) : ∃ m, k (S L m) = 1 := by
  sorry

/-- If the extension is continued, ones occur arbitrarily late. -/
theorem recurrence (L : List ℤ) (h : L ≠ []) (N : ℕ) :
    ∃ m ≥ N, k (S L m) = 1 := by
  sorry

/-- If no earlier stage has curling number one, a seed over the integers from 2 to its length plus 1 realizes the same outputs through the indicated stage, inclusive. -/
theorem finiteTrace {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i < t, k (S L i) ≠ 1) :
    ∃ R : List ℤ, R.length = L.length ∧ (∀ x ∈ R, 2 ≤ x ∧ x ≤ (L.length : ℤ)+1) ∧
      ∀ i ≤ t, k (S R i) = k (S L i) := by
  sorry

/-- For a fixed length, a single finite wait works for all nonempty integer starts. -/
theorem uniform (n : ℕ) :
    ∃ u, ∀ L : List ℤ, L.length = n → L ≠ [] → ∃ i ≤ u, k (S L i) = 1 := by
  sorry

/-- Among all eight-integer starts, the largest possible wait before the first appended one is exactly 58. The witness writes one on move 59. -/
theorem eight :
    (∀ L : List ℤ, L.length = 8 → ∃ i ≤ 58, k (S L i) = 1) ∧
    k (S [2,3,2,2,2,3,2,3] 58) = 1 ∧
    ∀ i < 58, k (S [2,3,2,2,2,3,2,3] i) ≠ 1 := by
  sorry

end Curling
