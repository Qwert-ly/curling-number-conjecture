module

public import Curling.Mixed

@[expose] public section

/-!
# Counting repeated stations in their own coordinates

Observe the visits to either station on a common tape. For AA use A
as the origin of the returns. For CC use C. A switch is preferred at
each station, possibly with different delays until the first mismatch.

In each direction, the source is a repetition of the same station.
The two injections therefore have disjoint images on the common tape.
No synchronization of the two return indices is necessary.

Proof credit: @Qwert-ly.
-/

namespace OMA.CurlingProof.F1Rows.Projection
open Alternating

/-- A stay is charged to an earlier stay of the same color. Its cube
starts a fixed distance d before the end of that earlier stay. -/
structure Conserved (w : Line) (A C : Marker) (B L start s d : ℤ) : Prop
    extends SwitchFork w A C L s where
  supply : ∃ T, ∀ a b, T ≤ a → Edge w A C false false a b →
    ∃ t u, start ≤ t ∧ t < a ∧ Edge w A C false false t u ∧
      start ≤ u-d ∧ t-A.len ≤ u-d ∧
      ∃ p, ExitAt w (a+s) p ∧ 2*B ≤ a+s-3*p ∧ a+s-3*p = u-d

variable {w : Line} {A C : Marker} {R S : Row} {B M L t u : ℤ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {v : Bool}

lemma Edge.from_self (p : Edge w (tag A C v) (tag C A v) false false t u) :
    Edge w A C v v t u := by
  cases v
  · exact p
  exact p.flip

/-- Two separate families of ordinary returns now suffice. The cashing
point for a receipt depends only on the station and the previous edge. -/
theorem Layout.no_conservation (h : Layout w A C R S B M L e x)
    (both : ∀ v, ∃ s d, Conserved w (tag A C v) (tag C A v) B L (e 0) s d) :
    False := by
  choose s d rule using both
  have give (v : Bool) := (rule v).supply
  choose T giveAt using give
  apply h.no_stays (d := d) (n := (max (T false) (T true) - e 0).toNat)
    (fun v => (rule v).toSwitchFork) id (fun _ _ eq => Or.inl eq)
  intro i late stay
  have := h.toTape.grows i
  have lim : T (x i) ≤ e i := by cases x i <;> omega
  obtain ⟨t,u,le,earlier,old,start,room,exit⟩ :=
    giveAt _ _ _ lim (h.paid_edge stay)
  have edge := Edge.from_self old
  obtain ⟨j,atJ,name⟩ := h.toTape.cover h.best.toEndPair edge.left le
  have next := h.edge j
  rw [atJ,name] at next
  obtain ⟨atEnd,same⟩ := next.unique edge h.best.toEndPair
  have lt := h.toTape.strict.lt_iff_lt.mp (atJ.trans_lt earlier)
  refine ⟨j,name.symm,lt.le,name.trans same.symm,?_,?_⟩
  · unfold oldCut
    rw [atEnd,name]
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · exact start
    have bound := space h.best.toEndPair (h.toTape.hit (j-1)) (h.toTape.hit j)
      (h.toTape.strict (by omega))
    rw [atJ,name] at bound
    exact bound.trans room
  unfold due oldCut
  rwa [atEnd,name]
end OMA.CurlingProof.F1Rows.Projection
