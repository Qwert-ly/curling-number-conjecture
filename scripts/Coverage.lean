module
import Curling.Returns

/-!
# A sharp distance bound and four short comparisons for H1 and H2

Run with `lake env lean scripts/Coverage.lean`. The sharpness test also checks
the finite H1 order inequality. No assertion is made that the full
curling rule generates these words. Positions start at zero.
-/

open OMA.CurlingCycle

namespace CoverageExamples

/-- If a label identifies a phase, any internal comparison with a
different period must miss it. Measure the gap to the exclusive end. -/
theorem distance {α : Type*} {w : ℕ → α} {n h p r k : ℕ} (t : Test w n p r)
    (size : 3 ≤ h) (stop : n ≤ 3*h) (inside : 3*p ≤ n+r) (seen : k < n)
    (phase : ∀ i, 0 < i → i+p < n → w i = w k → w i = w (i+p) → h ∣ p) :
    p = h ∨ 3*p ≤ n-k+r := by
  by_cases miss : k+3*p ≤ n+r
  · exact Or.inr (by omega)
  obtain ⟨i,pos,fit,same,copy⟩ := t.partner inside (by omega) seen
  exact Or.inl (t.one_turn size stop (phase i pos fit same copy))

-- A finite version of the strict order test on H1 returns.
def OrderedPrefix (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ a q, 0 < q → a+3*q ≤ n →
    (∀ j, 0 < j → j < 2*q → w (a+j) = w (a+q+j)) → w a < w (a+q)

-- One exceptional letter, then a repeated turn. Each turn begins
-- with a unique minimum. The other letters cycle with period p.
def witness (h p i : ℕ) : ℕ :=
  if i = 0 then p+2 else
  if (i-1)%h = 0 then 1 else (i-1)%h%p+2

lemma gap {a p q : ℕ} (pos : 0 < q) (eq : a%p = (a+q)%p) : p ≤ q := by
  by_contra! lt
  have small := Nat.mod_lt a (show 0 < p by omega)
  have step : (a%p+q)%p = a%p := by rw [Nat.mod_add_mod, ← eq]
  by_cases lo : a%p+q < p
  · rw [Nat.mod_eq_of_lt lo] at step
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : a%p+q-p < p)] at step
  omega

/-- For every period and both clip flags, equality in the distance
bound is possible, even with the strict order test on the whole prefix.
The unique phase is at k = 1, and the exclusive end is n = h+1. -/
theorem distanceSharp (p r : ℕ) (hp : 2 ≤ p) (hr : r ≤ 1) :
    ∃ (h : ℕ) (w : ℕ → ℕ), 3 ≤ h ∧ p < h ∧ h+r = 3*p ∧
      Test w (h+1) p r ∧ w 0 ≠ w p ∧ OrderedPrefix w (h+1) ∧
      (∀ i, 0 < i → w (i+h) = w i) ∧
      (∀ i, 0 < i → i ≤ h → w i = w 1 → i = 1) := by
  let h := 3*p-r
  have len : h+r = 3*p := by unfold h; omega
  have first : witness h p 1 = 1 := by simp [witness]
  have read (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ h) :
      witness h p i = (i-1)%p+2 := by
    unfold witness
    rw [ite_eq_right (by omega : i ≠ 0), Nat.mod_eq_of_lt (by omega : i-1 < h),
      ite_eq_right (by omega : i-1 ≠ 0)]
  have unique (i : ℕ) (pos : 0 < i) (hi : i ≤ h) (eq : witness h p i = witness h p 1) :
      i = 1 := by
    by_contra! ne
    rw [first,read i (by omega) hi] at eq
    omega
  have ord : OrderedPrefix (witness h p) (h+1) := by
    intro a q pos fit same
    have eq := same 1 (by omega) (by omega)
    have nz : a ≠ 0 := by
      intro zero
      subst a
      have := unique (0+q+1) (by omega) (by omega) eq.symm
      omega
    rw [read _ (by omega) (by omega),read (a+q+1) (by omega) (by omega),
        Nat.add_sub_cancel,Nat.add_sub_cancel] at eq
    have := gap pos (Nat.add_right_cancel eq)
    rw [show a = 1 by omega,first,read (1+q) (by omega) (by omega)]
    omega
  refine ⟨h,witness h p,by omega,by omega,len,⟨hr,hp,by omega,?_,?_⟩,?_,ord,?_,unique⟩
  · intro i start fit
    rw [read i (by omega) (by omega),read (i+p) (by omega) (by omega),
      show i+p-1 = i-1+p by omega,Nat.add_mod_right]
  · intro i hi e f
    have lt := ord i 1 (by decide) (by omega) (by
      intro j lo up
      rw [show j = 1 by omega]
      exact f)
    exact lt.ne e
  · rw [read p hp (by omega),show witness h p 0 = p+2 by rfl]
    have := Nat.mod_lt (p-1) (show 0 < p by omega)
    omega
  intro i pos
  unfold witness
  rw [ite_eq_right (by omega : i+h ≠ 0),ite_eq_right pos.ne',show i+h-1 = i-1+h by omega,
    Nat.add_mod_right]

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
#print axioms distance
#print axioms distanceSharp
#print axioms edgeSharp
#print axioms lateTest
#print axioms lateSharp
#print axioms needVariation
#print axioms twoExceptions
end CoverageExamples
