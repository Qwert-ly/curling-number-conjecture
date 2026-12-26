module
import Curling.Returns

/-!
# Four short comparisons for H1 and H2

Run with `lake env lean scripts/Coverage.lean`. Each example tests only the
local hypotheses of `Test.cover`. No assertion is made that the full
curling rule generates the displayed word. Positions start at zero.
-/

open OMA.CurlingCycle

namespace CoverageExamples
-- Write A = 0, B = 1 and X = 2.
-- In [A,B,A] only the two copies of A are compared. The first position
-- participates and the comparison has period 2 even when h = 3.
def edge (i : ℕ) : ℕ := if i = 1 then 1 else 0
theorem edgeTest : Test edge 3 2 1 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro i _ hi
    have : i = 0 := by omega
    subst i
    rfl
  intro i hi
  have : i = 0 := by omega
  subst i
  decide

theorem edgeSharp :
    Test edge 3 2 1 ∧
    (∀ i, 0 < i → i+2 < 3 → edge i ≠ 0 → edge i = edge (i+2) → 3 ∣ 2) ∧
    edge 0 = edge 2 ∧ ¬ (2 = 3 ∧ 3*3 ≤ 3+1) := by
  refine ⟨edgeTest,?_,rfl,by decide⟩
  intro i lo hi
  omega

-- [X,B,A,A,B,A,A,B] has an internal comparison, clipped by one position.
def late (i : ℕ) := if i = 0 then 2 else if i%3 = 1 then 1 else 0
theorem lateTest : Test late 8 3 1 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro i lo hi
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl <;> rfl
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- The comparison exists, and all comparisons have exactly this period and tag.
theorem lateSharp {p r : ℕ} (t : Test late 8 p r) : p = 3 ∧ r = 1 := by
  have := t.long
  have start : late 0 ≠ late p := by
    unfold late
    split_ifs <;> omega
  have lock (i : ℕ) (pos : 0 < i) (_ : i+p < 8) (ne : late i ≠ 0)
      (eq : late i = late (i+p)) : 3 ∣ p := by
    unfold late at ne eq
    rw [ite_eq_right pos.ne'] at ne eq
    rw [ite_eq_right (by omega : i+p ≠ 0)] at eq
    split_ifs at ne eq <;> first | contradiction | omega
  obtain ⟨period,_,tag⟩ := t.last 0 (by decide : 3 ≤ 3) (by decide) start lock
  exact ⟨period,tag⟩

-- [X,A,A,A,A] would evade alignment without the no-triple hypothesis.
def flat (i : ℕ) := if i = 0 then 2 else 0
theorem needVariation :
    flat 0 ≠ flat 2 ∧
    (∀ i, 5+1+1 ≤ i+3*2 → i+2 < 5 → flat i = flat (i+2)) ∧
    (∀ i, 0 < i → i+2 < 5 → flat i ≠ 0 → flat i = flat (i+2) → 3 ∣ 2) ∧
    ¬ Test flat 5 2 1 := by
  refine ⟨by decide,?_,?_,fun t => t.varies 1 (by decide) rfl rfl⟩
  · intro i l h
    unfold flat
    split_ifs <;> omega
  intro i l h ne
  exact (ne (ite_eq_right l.ne')).elim

-- Here A and B both repeat in a cycle of length five. C fixes the phase,
-- but the final comparison sees only A,B,A,B in X | A B A B C | A B A B.
def two (i : ℕ) := if i = 0 then 3 else if i%5 = 0 then 2 else (i%5+1)%2

theorem twoExceptions :
    Test two 10 2 1 ∧ two 0 ≠ two 2 ∧ ¬ (5 ∣ 2) ∧
    ∀ i p, 0 < i → two i ≠ 0 → two i ≠ 1 → two i = two (i+p) → 5 ∣ p := by
  refine ⟨⟨by decide,by decide,by decide,?_,?_⟩,by decide,by decide,?_⟩
  · intro i lo hi
    rcases (show i = 6 ∨ i = 7 by omega) with rfl|rfl <;> decide
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro i p pos a b eq
  have atC (j : ℕ) (hj : 0 < j) (u : two j ≠ 0) (v : two j ≠ 1) : j%5 = 0 := by
    unfold two at u v
    split_ifs at u v <;> omega
  have := atC i pos a b
  have := atC (i+p) (by omega) (eq ▸ a) (eq ▸ b)
  omega

#print axioms OMA.CurlingCycle.Test.cover
#print axioms OMA.CurlingCycle.Test.last
#print axioms OMA.CurlingCycle.Test.partner
#print axioms edgeSharp
#print axioms lateTest
#print axioms lateSharp
#print axioms needVariation
#print axioms twoExceptions
end CoverageExamples
