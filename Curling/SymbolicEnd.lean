module

public import Curling.SymbolicStays
public import Curling.Certificates

@[expose] public section

/-!
# Apply the symbolic obstruction before physical receipts are constructed

This comparison module uses the original proof up to the two small-cap
settings. The proof below does not invoke either the original contradiction
or its ledger. See docs/VERIFICATION.md for the exact scope.
-/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords F1Rows.Projection OMA.SymbolicStays

variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e b : ℕ → ℤ} {price Q D : Seq} {x : ℕ → Bool} {N : ℕ}

namespace SmallCaps

lemma Reflection.separate (h : Reflection D N) {K : ℕ} (big : N+2 ≤ K) :
    Separate D K := by
  intro i j li lj p q z
  have no (a : ℕ) (ha : N+2 ≤ a) (eq : D (a-1) = D a) : D (a-1) = 1 := by
    exact h.double _ (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)])
  have size := h.small (i-1)
  have size' := h.small j
  by_contra! high
  have one : D (i-1) = 1 := by
    by_cases zero : D (i-1) = 0
    · have := no i (by omega) (by omega)
      omega
    by_cases two : D (i-1) = 2
    · have := no j (by omega) (by omega)
      omega
    omega
  rw [h.across (by omega) one,h.across (by omega) (q.symm.trans one)] at p
  have := congrArg reflect p
  rw [reflect_twice,reflect_twice] at this
  omega

/-- Only the cheapest label and a full window are used. No comparison
of physical offsets for different departures is needed. -/
theorem Setting.symbolic (h : Setting w A C R S B M L e price Q)
    (u : Reflection (counts w C e) N) : ∃ K, Good (counts w C e) K := by
  obtain ⟨m,offers⟩ := h.available
  obtain ⟨j,_,win⟩ := h.head 0
  refine ⟨max m (2*N+6),fun a _ => h.codec.noCube h.actual h.basic a,
    u.separate (by omega),?_⟩
  intro n late zero
  have lt := h.higher (i := n) (fun eq => by have := h.winner eq; omega)
  rw [← win] at lt
  obtain ⟨l,fo⟩ := (h.rank.lower j n).mp lt
  obtain ⟨p,s,f,q,r,v⟩ := offers n (by omega) _ _ fo
  obtain ⟨full,one⟩ := h.ordinary u (by omega) v zero
  have fit := v.fits
  have pos := v.pos
  have end_ : n-3*q+3*q = n := by omega
  have path := v.trail h.codec full end_
  have mid := path (n-3*q+q) (by omega) (by omega)
  rw [show n-3*q+q+q = n-q by omega,one] at mid
  have start : counts w C e (n-3*q) = 0 := by
    by_contra bad
    exact h.terminal pos (by omega) path
  exact ⟨_,_,end_.symm,pos,start,mid,path,by rwa [end_]⟩

theorem Setting.reading (h : Setting w A C R S B M L e price Q)
    (u : Reflection (counts w C e) N)
    (t : Layout w A C R S B M L b x) (le : b 0 ≤ e 0) :
    ∃ s : Read x false, ∃ K, Good s.D K := by
  have locate (i : ℕ) : ∃ j, b j = e i ∧ x j = false :=
    t.toTape.cover h.best.toEndPair (b := false) (h.step i).start
      (le.trans (h.strict.monotone (Nat.zero_le i)))
  choose I atI using locate
  have bits (i : ℕ) := Stream.bitsAt h.toStream t (atI i).1 rfl
  obtain ⟨K,ok⟩ := h.symbolic u
  refine ⟨⟨I,counts w C e,fun i => (atI i).2,?_,?_⟩,K,ok⟩
  · exact fun i => t.toTape.strict.injective ((atI (i+1)).1.trans (bits i).2.2.symm)
  intro i j lo hi
  rw [(bits i).2.1 j lo hi]
  decide

end SmallCaps

/-- Alternative end of Both.full_pair for the double-switch case. -/
theorem Both.full_pair_symbolic (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (pair : Twins w C A (cap w C S) (cap w A R)) : False := by
  obtain ⟨e,p,Q,e',p',Q',a,c⟩ := DoubleSwitch.both h sw other pair
  have left : SmallCaps.Setting w A C R S B M L e p Q := ⟨a,c.maximum⟩
  have right : SmallCaps.Setting w C A S R B M L e' p' Q' := ⟨c,a.maximum⟩
  obtain ⟨_,r⟩ := left.reflection right
  obtain ⟨_,r'⟩ := right.reflection left
  let start := min (e 0) (e' 0)
  obtain ⟨v,hit⟩ : ∃ v, (tag A C v).ends w start := by
    unfold start
    rcases le_total (e 0) (e' 0) with le|le
    · rw [min_eq_left le]
      exact ⟨false,(left.step 0).start⟩
    rw [min_eq_right le]
    exact ⟨true,(right.step 0).start⟩
  obtain ⟨f,y,eq,_,tape⟩ := build h.best.toLivePair hit
  have layout : Layout w A C R S B M L f y :=
    ⟨h,tape,by rw [eq]; exact le_min (left.late 0) (right.late 0)⟩
  obtain ⟨s,k,hs⟩ := left.reading r layout (eq.le.trans (min_le_left _ _))
  obtain ⟨t,l,ht⟩ := right.reading r' layout.reverse (eq.le.trans (min_le_right _ _))
  let z : Read y true := ⟨t.I,t.D,fun n => inv_false.mp (t.hit n),t.step,
    fun n i lo hi h => t.inner n i lo hi (inv_false.mpr h)⟩
  let read : ∀ v, Read y v := fun v => match v with
    | false => s
    | true => z
  exact OMA.SymbolicStays.impossible read (fun v => if v then l else k)
    (by rintro (_|_); exact hs; exact ht)

end OMA.CurlingProof.Alternating
