module

import Solution

/-!
# Local inspection of the solution

This file imports the completed proof alone. The first check states the
original target directly. The second group reports all five dependency sets.
-/

open Arxiv.«0912.2382»

example (L : List ℤ) (h : L ≠ []) : ∃ m, k (S L m) = 1 :=
  Curling.termination L h

#print axioms Arxiv.«0912.2382».curling_number_conjecture
#print axioms Curling.termination
#print axioms Curling.recurrence
#print axioms Curling.finiteTrace
#print axioms Curling.uniform
#print axioms Curling.eight
