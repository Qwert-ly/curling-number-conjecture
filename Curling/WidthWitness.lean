module

public import Curling.Markers

@[expose] public section

/-!
# The interval obstruction behind finite width

Only the targets have to belong to the test window. Their sources may lie
arbitrarily far to its left. This formulation works without injectivity.
-/

namespace OMA.Crossing
open OMA.F1 OMA.F1.EventWidth

variable {f : ℕ → ℕ} {N : ℕ}

/-- An arbitrary finite family of arrows with endpoints in the window
that cross the same cut. The cut is before the letter c. -/
def Cross (f : ℕ → ℕ) (a L c : ℕ) (s : Finset ℕ) : Prop :=
  ∀ t ∈ s, a ≤ t ∧ t < a+L ∧ f t < c ∧ c ≤ t

/-- Uniformly bounded simultaneous crossings on arbitrarily long windows. -/
def Thin (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∃ K, ∀ L, ∃ a ≥ N, ∀ c, a ≤ c → c < a+L → ∀ s, Cross f a L c s → s.card ≤ K

/-- If links longer than every specified distance have bounded gaps,
every sufficiently long window contains an arbitrary number of arrows
sharing a cut. We can insist that all these arrows have length > d. -/
theorem crowd (h : LongLinks f N) (d n : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ a ≥ N, ∃ c, a ≤ c ∧ c < a+L ∧
      ∃ s : Finset ℕ, s.card = n ∧ Cross f a L c s ∧ ∀ t ∈ s, f t+d < t := by
  induction n with
  | zero =>
    refine ⟨1,by decide, fun a _ => ⟨a,le_rfl,by omega,∅,rfl,?_,?_⟩⟩ <;>
      simp [Cross]
  | succ n ih =>
    obtain ⟨L,lp,prev⟩ := ih
    obtain ⟨M,mp,next⟩ := h (max L d)
    refine ⟨L+M,by omega,?_⟩
    intro a ha
    obtain ⟨t,lo,hi,far⟩ := next (a+L) (by omega)
    obtain ⟨c,cl,ch,s,num,all,wide⟩ := prev (t-L) (by omega)
    have fresh : t ∉ s := fun mem => by have := all t mem; omega
    refine ⟨c,by omega,by omega,insert t s,by rw [Finset.card_insert_of_notMem fresh,num],?_,?_⟩
    · intro i mem
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact ⟨by omega,by omega,by omega,by omega⟩
      have := all i old
      exact ⟨by omega,by omega,this.2.2⟩
    intro i mem
    rcases Finset.mem_insert.mp mem with rfl|old
    · omega
    exact wide i old

/-- This is exact for the geometry of the terminal contradiction. -/
theorem thin_iff : Thin f N ↔ ¬ LongLinks f N := by
  constructor
  · rintro ⟨K,windows⟩ long
    obtain ⟨L,_,crowded⟩ := crowd long 0 (K+1)
    obtain ⟨a,ha,thin⟩ := windows L
    obtain ⟨c,lo,hi,s,num,all,_⟩ := crowded a ha
    have := thin c lo hi s all
    omega
  intro h
  unfold LongLinks at h
  push Not at h
  obtain ⟨d,gaps⟩ := h
  refine ⟨d,?_⟩
  intro L
  obtain ⟨a,ha,short⟩ := gaps (L+1) (by omega)
  refine ⟨a,ha,?_⟩
  intro c lo hi s all
  have sub : s ⊆ Finset.Ico c (c+d) := by
    intro t ht
    obtain ⟨l,r,lt,ge⟩ := all t ht
    have := short t l (by omega)
    exact Finset.mem_Ico.mpr ⟨ge,by omega⟩
  have := Finset.card_le_card sub
  rw [Nat.card_Ico] at this
  omega

/-- Only local bounded overlap is needed to contradict short-memory
prediction of a cube-free stream. -/
theorem impossible {α : Type} [Fintype α] {x : ℕ → α}
    (ban : NoCube x N) (rule : LocalRule x f N) (h : Thin f N) : False :=
  thin_iff.mp h (long_of_local ban rule)

end OMA.Crossing
