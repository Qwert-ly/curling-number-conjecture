module

public import Curling.Descent

@[expose] public section

/-!
# Maximal pairs of nonoverlapping markers

Use end coordinates for occurrences. A route ends at the first occurrence of the other marker. Two recurrent routes in one direction are nested at the arrival end.

Proof credit: @Qwert-ly.
-/

/- Two maximal nonoverlapping hard words -/

namespace OMA.CurlingProof
section SeedMarkers
variable {w z : Line} {A C : Marker} {B M i j t k a c : ℤ}
def Marker.recurs (A : Marker) (w : Line) : Prop :=
  ∀ N : ℤ, ∃ t, N ≤ t ∧ A.ends w t
lemma Marker.recurs.repeat (u : A.recurs w) : Repeats w w (A.stop-A.len) A.len := by
  intro N
  obtain ⟨a,lo,h⟩ := u (N+A.len)
  refine ⟨a-A.len,by omega,?_⟩
  apply Tail.block
  rw [sub_add_cancel,sub_add_cancel]
  exact Tail.flip h
lemma Marker.recurs.next (v : A.recurs w) (a : ℤ) : ∃ c, NextEnd w A a c := by
  classical
  obtain ⟨b,l,e⟩ := v (a+1)
  have ex : ∃ n : ℕ, 0 < n ∧ A.ends w (a+n) :=
    ⟨(b-a).toNat,by omega,by rwa [show a+↑(b-a).toNat = b by omega]⟩
  obtain ⟨lo,h⟩ := Nat.find_spec ex
  refine ⟨_,⟨by omega,h,?_⟩⟩
  intro t hi atT
  have := Nat.find_min' ex (m:=(t-a).toNat)
    ⟨by omega,by rwa [show a+↑(t-a).toNat = t by omega]⟩
  omega
lemma Marker.recurs.bounds (u : A.recurs w) (v : History w B M)
    (l : A.stop-A.len ≤ i) (r : i < A.stop) : 2 ≤ w i ∧ w i ≤ M := by
  obtain ⟨c,hi,e⟩ := u (B+A.len)
  rw [show i = A.stop+(i-A.stop) by omega,e _ (by omega) (by omega)]
  exact (v.law _ (by omega)).bounds
theorem History.first_end (v : History w B M) (h : HardEnd w A) :
    ∃ t, 1 ≤ t ∧ t < B ∧ A.ends w t := by
  classical
  have nn (i : ℤ) (f : A.ends w i) : 1 ≤ i := by
    by_contra! bad
    have e := f.low h
    rw [v.pad _ (by omega)] at e
    omega
  have hi := nn _ (A.here w)
  have ex : ∃ n : ℕ, A.ends w n :=
    ⟨A.stop.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact A.here w⟩
  have e := Nat.find_spec ex
  refine ⟨_,nn _ e,?_,e⟩
  by_contra! late
  obtain ⟨d,sq⟩ := v.support _ late
  obtain ⟨_,prior⟩ := e.square h sq
  have := nn _ prior
  have := sq.1
  have := Nat.find_min' ex (m:=((Nat.find ex:ℤ)-d).toNat)
    (by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ (Nat.find ex:ℤ)-d)])
  omega
lemma History.seed_end (v : History w B M) (h : HardEnd w A)
    (real : w (A.stop-A.len) ≠ 0) :
    ∃ t, A.len ≤ t ∧ t < B ∧ A.ends w t := by
  obtain ⟨t,_,lt,e⟩ := v.first_end h
  refine ⟨t,?_,lt,e⟩
  by_contra! bad
  apply real
  have p := h.pos
  rw [sub_eq_add_neg,e _ le_rfl (by omega),v.pad _ (by omega)]
lemma Marker.recurs.nonzero (u : A.recurs w) (v : History w B M) (pos : 0 < A.len) :
    w (A.stop-A.len) ≠ 0 := by
  have := u.bounds v le_rfl (by omega)
  omega
lemma Marker.recurs.short (u : A.recurs w) (v : History w B M) (h : HardEnd w A) :
    A.len < B := by
  obtain ⟨_,l,r,_⟩ := v.seed_end h (u.nonzero v h.pos)
  omega
theorem UntilEnd.seed (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) :
    ∃ t, c-a+A.len ≤ t ∧ t < B ∧ Tail w w c t (c-a+A.len) := by
  apply v.seed_end ((e.clean g).hardEnd g.right)
  change w (c-(c-a+A.len)) ≠ 0
  have pos := g.left.pos
  have h := e.fromA (-A.len) le_rfl (by omega)
  rw [show c-(c-a+A.len) = a+ -A.len by omega,← h,← sub_eq_add_neg]
  exact r.nonzero v pos
theorem UntilEnd.short (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) : c-a+A.len < B := by
  obtain ⟨_,lo,hi,_⟩ := e.seed v g r
  omega
end SeedMarkers
section PairsOnHistory
variable {w z : Line} {B M D a t u : ℤ} {A C : Marker}
lemma Actual.recurrent_tail (v : Actual w B M) (D : ℤ) :
    ∃ L, ∀ t, L ≤ t → ∀ d, d ≤ D → (Marker.mk t d).recurs w := by
  obtain ⟨N,later⟩ := v.later D
  refine ⟨N+D+1,?_⟩
  intro t late d le
  have aux (n : ℕ) : ∃ b, t+(n:ℤ) ≤ b ∧ Tail w w t b D := by
    induction n with
    | zero => exact ⟨t,by omega,Tail.refl _ _ _⟩
    | succ n ih =>
      obtain ⟨b,h,e⟩ := ih
      obtain ⟨c,lt,bl⟩ := later (b-D) (by omega)
      have f := bl.tail
      rw [sub_add_cancel] at f
      exact ⟨c+D,by omega,e.trans f⟩
  intro K
  obtain ⟨b,l,h⟩ := aux (K-t).toNat
  exact ⟨b,by omega,h.sub le⟩
structure LivePair (w : Line) (A C : Marker) : Prop extends EndPair w A C where
  oftenA : A.recurs w
  oftenC : C.recurs w
structure BestPair (w : Line) (A C : Marker) : Prop extends LivePair w A C where
  largest : ∀ D E, LivePair w D E → D.len+E.len ≤ A.len+C.len
lemma LivePair.flip (u : LivePair w A C) : LivePair w C A :=
  ⟨u.toEndPair.flip,u.oftenC,u.oftenA⟩
lemma BestPair.flip (u : BestPair w A C) : BestPair w C A := by
  refine ⟨u.toLivePair.flip,?_⟩
  intro D E h
  have := u.largest D E h
  omega
end PairsOnHistory
end OMA.CurlingProof

namespace OMA.CurlingProof
section RowsOnHistory
variable {w : Line} {A C : Marker} {B M a b t c d L : ℤ} {R S : Row}
def LiveSpan (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  UntilEnd w A C a c ∧ (Marker.mk c (c-a+A.len)).recurs w
def LiveRow (w : Line) (A C : Marker) (R : Row) : Prop :=
  ∃ a c, LiveSpan w A C a c ∧ (∀ b d, LiveSpan w A C b d → d-b ≤ c-a) ∧
    R=⟨w,A.len,a,c⟩
lemma BestPair.chain (u : BestPair w A C) (f : LiveSpan w A C a c)
    (g : LiveSpan w A C b d) (le : c-a ≤ d-b) : Tail w w c d (c-a+A.len) := by
  have r := f.1.clean u.toEndPair
  have s := g.1.clean u.toEndPair
  by_contra bad
  have apart : Apart w ⟨c,c-a+A.len⟩ ⟨d,d-b+A.len⟩ := by
    intro i j e h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact Or.inl (s.2.2 _ _ h (r.occurs e) lt)
    · subst i
      exact False.elim (bad (e.transfer (Tail.flip h) (show c-a+A.len ≤ d-b+A.len by omega)))
    exact Or.inr (r.2.2 _ _ e (s.occurs h) gt)
  have total := u.largest _ _
    ⟨⟨r.hardEnd u.right,s.hardEnd u.right,apart⟩,f.2,g.2⟩
  change c-a+A.len+(d-b+A.len) ≤ A.len+C.len at total
  have := f.1.room u.toEndPair
  have := u.left.pos
  have := u.right.pos
  omega
lemma LivePair.span_after (u : LivePair w A C) (v : Actual w B M)
    (late : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)
    (atA : A.ends w a) (l : L ≤ a) : ∃ c, LiveSpan w A C a c := by
  obtain ⟨c,h⟩ := u.oftenC.next a
  have e : UntilEnd w A C a c := ⟨h,atA⟩
  exact ⟨c,e,late c (l.trans h.later.le) _ (e.short v.toHistory u.toEndPair u.oftenA).le⟩
theorem LivePair.row (u : LivePair w A C) (v : Actual w B M) : ∃ R, LiveRow w A C R := by
  classical
  have bound (a c : ℤ) (e : LiveSpan w A C a c) : c-a < B := by
    have := e.1.short v.toHistory u.toEndPair u.oftenA
    have := u.left.pos
    omega
  obtain ⟨L,late⟩ := v.recurrent_tail B
  obtain ⟨a,l,h⟩ := u.oftenA L
  obtain ⟨c,e⟩ := u.span_after v late h l
  have ex : ∃ n : ℕ, ∃ b d, LiveSpan w A C b d ∧ d-b = B-n :=
    ⟨(B-(c-a)).toNat,a,c,e,by have := bound _ _ e; omega⟩
  obtain ⟨b,d,f,eq⟩ := Nat.find_spec ex
  refine ⟨_,b,d,f,?_,rfl⟩
  intro i j g
  have := bound _ _ g
  have := Nat.find_min' ex (m:=(B-(j-i)).toNat) ⟨i,j,g,by omega⟩
  omega
lemma LiveRow.len (p : LiveRow w A C R) : R.len = A.len := by
  obtain ⟨_,_,_,_,rfl⟩ := p
  rfl
lemma LiveRow.word (p : LiveRow w A C R) : R.text = w := by
  obtain ⟨_,_,_,_,rfl⟩ := p
  rfl
lemma LiveRow.line (p : LiveRow w A C R) : LiveSpan w A C R.a R.c := by
  obtain ⟨_,_,u,_,rfl⟩ := p
  exact u
lemma LiveRow.hit (p : LiveRow w A C R) : R.hit w t ↔ A.ends w t := by
  unfold Row.hit
  rw [p.len,p.word]
  exact ⟨fun e => p.line.1.fromA.transfer e le_rfl,fun e => p.line.1.fromA.same e⟩
lemma LiveRow.max (p : LiveRow w A C R) (v : LiveSpan w A C a c) : c-a ≤ R.span := by
  obtain ⟨_,_,_,m,rfl⟩ := p
  exact m _ _ v
end RowsOnHistory
end OMA.CurlingProof

namespace OMA.CurlingProof
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}
def repad (w : Line) (a : ℤ) : Line := fun i => if i < 0 then 0 else w (a+i)
lemma repad_at (nn : 0 ≤ i) : repad w a i = w (a+i) := ite_eq_right (by omega)
lemma repad_power (fit : r*p ≤ i) : Power (repad w a) i r p ↔ Power w (a+i) r p := by
  have e : Same (repad w a) (offset w a) (i-r*p) i :=
    fun _ l _ => repad_at (by omega)
  rw [← offset_power (a:=a)]
  exact ⟨fun u => ⟨u.1,e.move u.1 u.2⟩,fun u => ⟨u.1,e.flip.move u.1 u.2⟩⟩
lemma repad_copy (nn : 0 ≤ b) :
    Block (repad w a) z b t n ↔ Block w z (a+b) t n := by
  constructor
  · intro f i l h
    rw [add_assoc,← repad_at (w:=w) (a:=a) (by omega : 0 ≤ b+i)]
    exact f i l h
  · intro f i l h
    rw [repad_at (by omega),← add_assoc]
    exact f i l h
lemma repad_repeats :
    Repeats (repad w a) z t n ↔ Repeats w z t n := by
  constructor
  · intro h N
    obtain ⟨b,l,e⟩ := h (max 0 (N-a))
    exact ⟨a+b,by omega,(repad_copy (by omega)).mp e⟩
  intro h N
  obtain ⟨b,l,e⟩ := h (max a (a+N))
  exact ⟨b-a,by omega,(repad_copy (by omega)).mpr
    (by rwa [show a+(b-a) = b by omega])⟩
end DiscardingPrefixes
end OMA.CurlingProof

namespace OMA.CurlingProof
section StableOrigin
def Stable (w : Line) (K : ℤ) : Prop :=
  ∀ t n, 0 ≤ t → n ≤ 2*K → Repeats w w t n
def EventuallyHard (w : Line) (A : Marker) : Prop :=
  ∃ N : ℤ, ∀ t, N ≤ t → A.ends w t → ∀ d, SqAt w t d → A.len ≤ d
def EventuallyApart (w : Line) (A C : Marker) : Prop :=
  ∃ N : ℤ, ∀ a c, N ≤ a → N ≤ c → A.ends w a → C.ends w c →
    a ≤ c-C.len ∨ c ≤ a-A.len
end StableOrigin
end OMA.CurlingProof

namespace OMA.CurlingProof
section EventualMaximality
variable {w : Line} {A C : Marker} {B M K t i a c : ℤ}
lemma Marker.recurs.real (u : A.recurs w) (v : History w B M) (e : A.ends w t)
    (l : t-A.len ≤ i) (r : i < t) : 2 ≤ w i := by
  rw [show i = t+(i-t) by omega,← e _ (by omega) (by omega)]
  exact (u.bounds v (by omega) (by omega)).1
lemma Marker.recurs.in_history (u : A.recurs w) (v : History w B M)
    (e : A.ends w t) (pos : 0 < A.len) : A.len ≤ t := by
  by_contra! bad
  have := u.real v e (i:=t-A.len) le_rfl (by omega)
  rw [v.pad _ (by omega)] at this
  omega
theorem Stable.hard (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (pos : 0 < A.len) (le : A.len ≤ K)
    (h : EventuallyHard w A) : Hard w A.stop A.len := by
  obtain ⟨N,late⟩ := h
  intro t atT d sq
  by_contra! bad
  have room := u.in_history v atT pos
  have pp := sq.1
  have full : 2*d ≤ t := by
    by_contra! early
    have eq := sq.2 (-1) (by omega) (by omega)
    have := u.real v atT (i:= -1+d) (by omega) (by omega)
    rw [v.pad _ (by omega)] at eq
    omega
  let l := max A.len (2*d)
  have el : l = max A.len (2*d) := rfl
  obtain ⟨b,high,copy⟩ := f (t-l) l (by omega) (by omega) N
  have r := copy.tail.flip
  rw [sub_add_cancel] at r
  exact (not_le_of_gt bad) (late (b+l) (by omega)
    (Marker.ends.transfer (A:=A) atT r (by omega)) d (r.sq sq (by omega)))
theorem Stable.apart (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (r : C.recurs w) (pa : 0 < A.len) (pc : 0 < C.len)
    (ha : A.len ≤ K) (hc : C.len ≤ K) (h : EventuallyApart w A C) : Apart w A C := by
  obtain ⟨N,late⟩ := h
  intro a c e g
  by_contra! bad
  have := u.in_history v e pa
  have := r.in_history v g pc
  let l := min (a-A.len) (c-C.len)
  let m := max a c
  have el : l = min (a-A.len) (c-C.len) := rfl
  have em : m = max a c := rfl
  obtain ⟨b,lo,copy⟩ := f l (m-l) (by omega) (by omega) N
  have p := copy.tail.flip
  rw [show l+(m-l) = m by omega] at p
  have := late _ _ (by omega) (by omega) (e.copy p (by omega) (by omega))
    (g.copy p (by omega) (by omega))
  omega
structure LatePair (w : Line) (A C : Marker) : Prop where
  freqA : A.recurs w
  freqC : C.recurs w
  posA : 0 < A.len
  posC : 0 < C.len
  endA : w (A.stop-1) = 2
  endC : w (C.stop-1) = 2
  hardA : EventuallyHard w A
  hardC : EventuallyHard w C
  apart : EventuallyApart w A C
lemma Stable.upgrade (f : Stable w K) (v : History w B M)
    (u : LatePair w A C) (ha : A.len ≤ K) (hc : C.len ≤ K) : LivePair w A C :=
  ⟨⟨⟨u.posA,u.endA,f.hard v u.freqA u.posA ha u.hardA⟩,
    ⟨u.posC,u.endC,f.hard v u.freqC u.posC hc u.hardC⟩,
    f.apart v u.freqA u.freqC u.posA u.posC ha hc u.apart⟩,u.freqA,u.freqC⟩
structure StrongPair (w : Line) (A C : Marker) : Prop extends BestPair w A C where
  late : ∀ D E, LatePair w D E → D.len+E.len ≤ A.len+C.len
end EventualMaximality
end OMA.CurlingProof

namespace OMA.CurlingProof
section CompareReturns
variable {w : Line} {A : Marker} {a b c d i j p B M : ℤ}
structure ForkAt (w : Line) (A : Marker) (a b c d j : ℤ) : Prop where
  left : ReturnTo w A a b
  right : ReturnTo w A c d
  nn : 0 ≤ j
  bound : a+j < b
  before : c+j < d
  common : Block w w a c j
  high : w (a+j) = 3
  low : w (c+j) = 2
def SameReturn (w : Line) (a b c d : ℤ) := b-a = d-c ∧ Block w w a c (b-a)
lemma SameReturn.flip (e : SameReturn w a b c d) : SameReturn w c d a b :=
  ⟨e.1.symm,by rw [← e.1]; exact e.2.flip⟩
lemma ReturnTo.mismatch (v : ReturnTo w A a b) (u : ReturnTo w A c d) (h : HardEnd w A)
    (ne : ¬ SameReturn w a b c d) :
    ∃ j, 0 ≤ j ∧ a+j < b ∧ c+j < d ∧ Block w w a c j ∧ w (a+j) ≠ w (c+j) := by
  classical
  have ex : ∃ n : ℕ, a+n < b ∧ c+n < d ∧ w (a+n) ≠ w (c+n) := by
    by_contra! bad
    have matchBoth : Block w w a c (min (b-a) (d-c)) := by
      intro i lo hi
      have := bad i.toNat (by omega) (by omega)
      rwa [Int.toNat_of_nonneg lo] at this
    apply ne
    rcases le_total (b-a) (d-c) with le|le
    · rw [min_eq_left le] at matchBoth
      exact ⟨v.prefix_free u h le matchBoth,matchBoth⟩
    rw [min_eq_right le] at matchBoth
    exact SameReturn.flip ⟨u.prefix_free v h le matchBoth.flip,matchBoth.flip⟩
  obtain ⟨s,t,e⟩ := Nat.find_spec ex
  refine ⟨_,by omega,s,t,?_,e⟩
  intro i l r
  by_contra bad
  have := Nat.find_min' ex (m:=i.toNat)
    ⟨by omega,by omega,by rwa [Int.toNat_of_nonneg l]⟩
  omega
lemma HardEnd.prepend (h : HardEnd w A) (u : A.ends w a) (v : A.ends w c)
    (copy : Block w w a c j) : Block w w (a-1) (c-1) (j+1) := by
  intro i l r
  by_cases zero : i = 0
  · rw [zero,add_zero,add_zero,u.low h,v.low h]
  rw [show a-1+i = a+(i-1) by omega,show c-1+i = c+(i-1) by omega]
  exact copy _ (by omega) (by omega)
lemma Actual.fork (v : Actual w B M) (h : HardEnd w A) (u : ReturnTo w A a b)
    (r : ReturnTo w A c d) (late : 4*B ≤ a) (early : 4*B ≤ c)
    (ne : ¬ SameReturn w a b c d) :
    ∃ j, ForkAt w A a b c d j ∨ ForkAt w A c d a b j := by
  obtain ⟨j,l,s,t,e,diff⟩ := u.mismatch r h ne
  have := v.bp
  have low := (v.law (a+j) (by omega)).bounds
  have low' := (v.law (c+j) (by omega)).bounds
  have f := h.prepend u.start r.start e
  have g := v.predict (L:=2*B) le_rfl 0
  have x := g.high _ _ _ (by omega) (by omega) (u.start.low h) (by omega) f
  have y := g.high _ _ _ (by omega) (by omega) (r.start.low h) (by omega) f.flip
  rw [show a-1+(j+1) = a+j by omega,show c-1+(j+1) = c+j by omega] at x y
  by_cases val : w (a+j) = 3
  · exact ⟨j,Or.inl ⟨u,r,l,s,t,e,val,by omega⟩⟩
  exact ⟨j,Or.inr ⟨r,u,l,t,s,e.flip,by omega,by omega⟩⟩
lemma ForkAt.join (u : ForkAt w A a b c d j) :
    Tail w w (a+j) (c+j) (A.len+j) := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  by_cases pos : 0 ≤ j+i
  · exact u.common _ pos (by omega)
  exact u.left.start.same u.right.start _ (by omega) (by omega)
lemma ForkAt.reaches (u : ForkAt w A a b c d j) (v : Actual w B M) (r : A.recurs w)
    (late : 4*B ≤ c) (cube : CuAt w (a+j) p) : A.len+j < 3*p := by
  have := v.bp
  have := u.nn
  have pos : 0 < A.len ∨ A.len ≤ 0 := lt_or_ge _ _
  by_contra! bad
  have room : A.len ≤ c := by
    rcases pos with hp|nonpos
    · exact r.in_history v.toHistory u.right.start hp
    omega
  have := v.force _ _ (by omega) (by omega) (u.join.cube cube bad)
  have := u.low
  omega
lemma ForkAt.long (u : ForkAt w A a b c d j)
    (cube : CuAt w (a+j) p) (le : A.len+j < 3*p) : j < p := by
  by_contra! small
  have pos := cube.1
  have atLater : A.ends w (a+p) := by
    intro i l r
    rw [u.left.start _ l r,show a+p+i = a+i+p by omega]
    exact cube.2 _ (by omega) (by omega)
  have := u.left.first _ (by omega) atLater
  have := u.bound
  omega
end CompareReturns
end OMA.CurlingProof

namespace OMA.CurlingProof
section PaymentAtAChoice
variable {w : Line} {A : Marker} {a b c d j p s f B M K : ℤ}
structure ReturnPayment (w : Line) (A : Marker) (a b j p s f B : ℤ) : Prop where
  target : ReturnTo w A a b
  witness : LeastCu w (a+j) p
  copied : ReturnTo w A (a-p) f
  fork : ForkAt w A a b (a-p) f s
  start : 0 ≤ a+s-3*p
  shift : j ≤ s
  early : s < j+B
  inside : s < p
  gap : NoTwo w (a+j) (a+s+1)
  endpoint : ExitAt w (a+s) p
lemma ReturnPayment.period (h : ReturnPayment w A a b j p s f B) (g : HardEnd w A) :
    A.len ≤ p := by
  have := h.endpoint.least.1.1
  have := g.distance h.copied.start h.target.start (by omega)
  omega
lemma ReturnPayment.before (h : ReturnPayment w A a b j p s f B) : f ≤ a :=
  h.copied.first a (by have := h.endpoint.least.1.1; omega) h.target.start
lemma ReturnPayment.copy (h : ReturnPayment w A a b j p s f B) :
    Tail w w (a-p) a (2*p-s) := by
  have e := h.endpoint.least.1.2.tail (i:=a-p) (h:=2*p-s)
    (by omega) (by have := h.fork.nn; omega)
  rwa [sub_add_cancel] at e
theorem ForkAt.pay (u : ForkAt w A a b c d j) (v : Actual w B M)
    (g : HardEnd w A) (r : A.recurs w) (late : 4*B ≤ a) (also : 4*B ≤ c) :
    ∃ p s f, ReturnPayment w A a b j p s f B := by
  have bp := v.bp
  have nn := u.nn
  have finish := u.bound
  obtain ⟨p,fit,cu⟩ := v.least (by omega) u.high
  have pp := cu.1.1
  have reaches := u.reaches v r also cu.1
  have lt := u.long cu.1 reaches
  have low := u.left.start.low g
  have sq := cu.1.square (a:=a) (by omega) (by omega)
  obtain ⟨le,back⟩ := u.left.start.square g sq
  obtain ⟨f,next⟩ := r.next (a-p)
  have ret : ReturnTo w A (a-p) f := ⟨next,back⟩
  obtain ⟨K,l,h,small,gap,run⟩ := v.align (by omega) fit cu.1
    ⟨a-1,by omega,by omega,low⟩
  have stop : K < b-1 := by
    by_contra! bad
    exact gap (b-1) (by omega) (by omega) (u.left.hit.low g)
  have short : K < a+p := by
    by_contra! bad
    have copy := run.least.1.2 (a-1) (by omega) (by omega)
    exact gap (a-1+p) (by omega) (by omega) (copy.symm.trans low)
  have inside : K-p < f := by
    by_contra! bad
    have room := ret.span g
    have pos := g.pos
    have hit : A.ends w (f+p) := by
      intro i lo hi
      rw [next.hit _ lo hi,show f+p+i = f+i+p by omega]
      exact run.least.1.2 _ (by omega) (by omega)
    have := u.left.first _ (by omega) hit
    omega
  have common : Block w w a (a-p) (K-a) := by
    intro i lo hi
    have e := run.least.1.2 (a-p+i) (by omega) (by omega)
    rwa [show a-p+i+p = a+i by omega,eq_comm] at e
  have e : a+(K-a) = K := by omega
  have f' : a-p+(K-a) = K-p := by omega
  refine ⟨p,K-a,f,u.left,cu,ret,⟨u.left,ret,by omega,by omega,by omega,
    common,by rw [e,run.three],by rw [f',run.two]⟩,by omega,by omega,by omega,
    by omega,?_,?_⟩
  · rwa [e]
  rwa [e]
theorem Actual.late_payments (v : Actual w B M) (L : ℤ) :
    ∃ N, 4*B ≤ N ∧ ∀ (A : Marker) (a b c d j : ℤ), N ≤ a → 4*B ≤ c →
      HardEnd w A → A.recurs w → ForkAt w A a b c d j →
        ∃ p s f, ReturnPayment w A a b j p s f B ∧ L < a+s-3*p := by
  obtain ⟨T,_,bound⟩ := v.initial_cubes L.toNat
  refine ⟨max (4*B) (L+3*T+1),by omega,?_⟩
  intro H a b c d j late other h r u
  obtain ⟨p,s,f,e⟩ := u.pay v h r (by omega) other
  refine ⟨p,s,f,e,?_⟩
  by_contra! bad
  have := bound _ p e.start (by omega) (by rw [sub_add_cancel]; exact e.endpoint.least.1)
  have := e.fork.nn
  omega
lemma ReturnPayment.noSlide (e : ReturnPayment w A a b j p s f B)
    (u : ForkAt w A a b c d j)
    (only : SameReturn w (a-p) f a b ∨ SameReturn w (a-p) f c d) : s = j := by
  have := e.fork.before
  have := e.shift
  have := u.nn
  have := e.fork.nn
  have hit := e.fork.high
  have low := e.fork.low
  rcases only with upper|lower
  · have := upper.2 s (by omega) (by omega)
    omega
  by_contra! bad
  have := lower.2 j (by omega) (by omega)
  have := e.fork.common j (by omega) (by omega)
  have := u.high
  have := u.low
  omega
end PaymentAtAChoice
end OMA.CurlingProof

namespace OMA.CurlingProof
section FollowerAtMarker
variable {w : Line} {A : Marker} {B M a k i L : ℤ}
lemma Actual.after_two (v : Actual w B M) (l : 2*B ≤ i) (h : w (i-1) = 2) :
    w i = 2 ∨ w i = 3 := by
  have bp := v.bp
  have law := v.law i (by omega)
  have := law.bounds
  by_contra! bad
  have big : 4 ≤ w i := by omega
  obtain ⟨p,pow,fit⟩ := law.high big
  have := mul_le_mul_of_nonneg_right big pow.1.le
  have := pow.1
  have cube : CuAt w (i-1) p := ⟨pow.1,pow.2.sub (by omega) (by omega)⟩
  have := v.force _ _ (by omega) (by omega) cube
  omega
def LowAfter (w : Line) (A : Marker) (k : ℤ) : Prop :=
  ∀ L : ℤ, ∃ a, L ≤ a ∧ A.ends w a ∧ ∀ i, 0 ≤ i → i < k → w (a+i) = 2
theorem LowAfter.step (prev : LowAfter w A k) (v : Actual w B M) (h : HardEnd w A)
    (nn : 0 ≤ k) (small : k ≤ 1) : LowAfter w A (k+1) := by
  classical
  intro L
  have bp := v.bp
  have pos := h.pos
  obtain ⟨N,reg⟩ := v.recurrent_tail (A.len+B+1)
  let T := max L (max N (4*B))
  have tl : L ≤ T := le_max_left _ _
  have tn : N ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have tb : 4*B ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ ∃ a, T ≤ a ∧ A.ends w a ∧
      (∀ i, 0 ≤ i → i < k → w (a+i) = 2) ∧ w (a+k+n) = 2 := by
    obtain ⟨a,lo,hit,low⟩ := prev T
    obtain ⟨b,l,r,two⟩ := v.windows (a+k+B) (by omega) 2 le_rfl (by have := v.top; omega)
    exact ⟨(b-(a+k)).toNat,by omega,a,lo,hit,low,by rwa [show a+k+↑(b-(a+k)).toNat = b by omega]⟩
  let m : ℤ := Nat.find ex
  have defm : m = (Nat.find ex:ℤ) := rfl
  obtain ⟨bound,a,la,ha,low,last⟩ := Nat.find_spec ex
  change w (a+k+m) = 2 at last
  have rep := reg (a+k+m+1) (by omega) (A.len+k+m+1) (by omega)
  obtain ⟨b,lb,e⟩ := rep (2*T+k+m+1)
  let c := b-(k+m+1)
  have ce : c = b-(k+m+1) := rfl
  have copy (i : ℤ) (l : -A.len ≤ i) (r : i ≤ k+m) : w (a+i) = w (c+i) := by
    change Tail w w (a+k+m+1) b (A.len+k+m+1) at e
    have eq := e (i-(k+m+1)) (by omega) (by omega)
    rwa [show a+k+m+1+(i-(k+m+1)) = a+i by omega,
      show b+(i-(k+m+1)) = c+i by omega] at eq
  have mark : A.ends w c := ha.transfer (d:=A.len) (fun _ l r => copy _ l (by omega)) le_rfl
  have lows (i : ℤ) (l : 0 ≤ i) (r : i < k) : w (c+i) = 2 :=
    (copy i (by omega) (by omega)).symm.trans (low i l r)
  have start : w (c+k-1) = 2 := by
    by_cases zero : k = 0
    · rw [zero,add_zero,mark.low h]
    rw [show c+k-1 = c+(k-1) by omega]
    exact lows _ (by omega) (by omega)
  rcases v.after_two (by omega) start with yes|high
  · refine ⟨c,by omega,mark,?_⟩
    intro i l r
    rcases lt_or_eq_of_le (show i ≤ k by omega) with lt|eq
    · exact lows _ l lt
    rwa [eq]
  obtain ⟨p,fit,cu⟩ := v.least (by omega) high
  have := cu.1.1
  have sq := cu.1.square (a:=c) (by omega) (by omega)
  obtain ⟨_,prior⟩ := mark.square h sq
  obtain ⟨u,ul,ur,_,gap,exit⟩ := v.align (by omega) fit cu.1
    ⟨c+k-1,by omega,by omega,start⟩
  have lt : u < c+k+m := by
    by_contra! wrong
    apply gap (c+k+m) (by omega) (by omega)
    rw [add_assoc,← copy _ (by omega) le_rfl,← add_assoc,last]
  have other (i : ℤ) (l : 0 ≤ i) (r : i < k) : w (c-p+i) = 2 := by
    rw [cu.1.2 _ (by omega) (by omega),show c-p+i+p = c+i by omega]
    exact lows i l r
  have := Nat.find_min' ex (m:=(u-(c+k)).toNat)
    ⟨by omega,c-p,by omega,prior,other,by
      rw [show c-p+k+↑(u-(c+k)).toNat = u-p by omega,exit.two]⟩
  omega
theorem Actual.double_follower (v : Actual w B M) (g : HardEnd w A) (r : A.recurs w)
    (L : ℤ) : ∃ a, L ≤ a ∧ A.ends w a ∧ w a = 2 ∧ w (a+1) = 2 := by
  have e : LowAfter w A 0 := by
    intro N
    obtain ⟨b,l,h⟩ := r N
    exact ⟨b,l,h,fun _ l u => by omega⟩
  obtain ⟨a,l,h,f⟩ := ((e.step v g le_rfl (by omega)).step v g (by omega) (by omega)) L
  exact ⟨a,l,h,by simpa using f 0 le_rfl (by omega),f 1 (by omega) (by omega)⟩
end FollowerAtMarker
end OMA.CurlingProof

namespace OMA.F1
section FiniteWidth
structure Flow (f : ℕ → ℕ) (N : ℕ) : Prop where
  backstep : ∀ t ≥ N, f t ≤ t
  unique : ∀ t ≥ N, ∀ u ≥ N, f t = f u → t = u
/-- Positions below a not yet claimed by times in [N,b). The two cuts
can move independently. -/
def holes (f : ℕ → ℕ) (N a b : ℕ) : Finset ℕ :=
  Finset.range a \ (Finset.Ico N b).image f

variable {f : ℕ → ℕ} {N a b c d x : ℕ}

lemma mem_holes : x ∈ holes f N a b ↔
    x < a ∧ ∀ t, N ≤ t → t < b → f t ≠ x := by
  simp only [holes,Finset.mem_sdiff,Finset.mem_range,Finset.mem_image,Finset.mem_Ico]
  simp only [not_exists,not_and]
  exact ⟨fun ⟨h,g⟩ => ⟨h,fun i l r => g i ⟨l,r⟩⟩,
    fun ⟨h,g⟩ => ⟨h,fun i m => g i m.1 m.2⟩⟩

lemma holes_mono (left : a ≤ c) (right : d ≤ b) :
    holes f N a b ⊆ holes f N c d := by
  intro i hi
  obtain ⟨lt,miss⟩ := mem_holes.mp hi
  exact mem_holes.mpr ⟨lt.trans_le left,fun t ht lt => miss t ht (lt.trans_le right)⟩

/-- Every diagonal cut has exactly N unclaimed positions. -/
lemma Flow.card_holes (hf : Flow f N) (ha : N ≤ a) : (holes f N a a).card = N := by
  have sub : (Finset.Ico N a).image f ⊆ Finset.range a := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp ht
    exact Finset.mem_range.mpr ((hf.backstep t lo).trans_lt lt)
  have inj : Set.InjOn f ↑(Finset.Ico N a) :=
    fun i hi j hj => hf.unique i (Finset.mem_Ico.mp hi).1 j (Finset.mem_Ico.mp hj).1
  unfold holes
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Finset.card_image_of_injOn inj,
    Nat.card_Ico]
  omega

/-- At most N positions can be missed forever. -/
theorem Flow.onto_tail (hf : Flow f N) : ∃ L, ∀ i ≥ L, ∃ t ≥ N, f t = i := by
  by_contra! miss
  have many (k : ℕ) : ∃ a ≥ N, ∀ b, k ≤ (holes f N a b).card := by
    induction k with
    | zero => exact ⟨N,le_rfl,fun _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨a,ha,bound⟩ := ih
      obtain ⟨i,hi,absent⟩ := miss a
      refine ⟨i+1,by omega,fun b => (bound b).trans_lt (Finset.card_lt_card
        ⟨holes_mono (by omega) le_rfl,?_⟩)⟩
      intro sub
      have := (mem_holes.mp (sub (mem_holes.mpr
        ⟨Nat.lt_succ_self i,fun t ht _ => absent t ht⟩))).1
      omega
  obtain ⟨a,ha,bound⟩ := many (N+1)
  exact Nat.not_succ_le_self N ((bound a).trans (hf.card_holes ha).le)

/-- Minimize the uniform bound on the number of positions still unclaimed
after a delay d. For an arbitrarily long extra delay k, some cut still
reaches the bound. Monotonicity forces equality throughout the interval. -/
lemma Flow.plateau (hf : Flow f N) :
    ∃ d, ∀ k : ℕ, ∃ a ≥ N, ∀ b, a ≤ b → b ≤ a+k →
      holes f N a (a+k+d) = holes f N b (b+d) := by
  classical
  let bound (r : ℕ) := ∃ d, ∀ a ≥ N, (holes f N a (a+d)).card ≤ r
  have ex : ∃ r, bound r := ⟨N,0,fun a ha => (hf.card_holes ha).le⟩
  obtain ⟨d,cap⟩ := Nat.find_spec ex
  refine ⟨d,fun k => ?_⟩
  have full : ∃ a ≥ N, Nat.find ex ≤ (holes f N a (a+k+d)).card := by
    by_contra! bad
    have := bad N le_rfl
    apply Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    refine ⟨k+d,fun a ha => ?_⟩
    rw [← Nat.add_assoc]
    have := bad a ha
    omega
  obtain ⟨a,ha,lo⟩ := full
  exact ⟨a,ha,fun b ab ba => Finset.eq_of_subset_of_card_le
    (holes_mono ab (by omega)) ((cap b (by omega)).trans lo)⟩

/-- The same delay works in both directions. On arbitrarily long
intervals, every target has a nearby source and conversely. -/
theorem Flow.short_windows (hf : Flow f N) :
    ∃ d, ∀ k : ℕ, ∃ a ≥ N, ∀ t, a ≤ t → t < a+k →
      t ≤ f t+d ∧ ∃ u ≥ N, f u = t ∧ u ≤ t+d := by
  obtain ⟨d,flat⟩ := hf.plateau
  refine ⟨d,fun k => ?_⟩
  obtain ⟨a,ha,eq⟩ := flat (d+k)
  refine ⟨a+d,by omega,fun t lo hi => ⟨?_,?_⟩⟩
  · by_contra! far
    have mem : f t ∈ holes f N (t-d) (t-d+d) := by
      refine mem_holes.mpr ⟨by omega,fun u hu lt hit => ?_⟩
      have := hf.unique u hu t (by omega) hit
      omega
    rw [← eq (t-d) (by omega) (by omega)] at mem
    exact (mem_holes.mp mem).2 t (by omega) (by omega) rfl
  by_contra! far
  have mem : t ∈ holes f N (t+1) (t+1+d) := mem_holes.mpr
    ⟨by omega,fun u hu lt hit => by have := far u hu hit; omega⟩
  rw [← eq (t+1) (by omega) (by omega)] at mem
  have := (mem_holes.mp mem).1
  omega

def LongLinks (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ a ≥ N, ∃ t, a ≤ t ∧ t < a+M ∧ f t+d < t

theorem finite_width (hf : Flow f N) (long : LongLinks f N) : False := by
  obtain ⟨d,short⟩ := hf.short_windows
  obtain ⟨k,_,hit⟩ := long d
  obtain ⟨a,ha,near⟩ := short k
  obtain ⟨t,lo,hi,far⟩ := hit a ha
  exact far.not_ge (near t lo hi).1
end FiniteWidth
lemma finite_repeat (α : Type) [Fintype α] (g : ℕ → α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ g i = g j := by
  classical
  let G : Fin (Fintype.card α+1) → α := fun i => g i.val
  have fail : ¬ Function.Injective G := by
    intro hi
    have le := Fintype.card_le_of_injective G hi
    rw [Fintype.card_fin] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,eq,ne⟩ := fail
  have neq : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne neq with h | h
  · exact ⟨i.val,j.val,h,by omega,eq⟩
  · exact ⟨j.val,i.val,h,by omega,eq.symm⟩
namespace EventWidth
variable {α : Type} {x : ℕ → α} {f : ℕ → ℕ} {N : ℕ}
def NoCube (x : ℕ → α) (N : ℕ) : Prop :=
  ∀ a ≥ N, ∀ p : ℕ, 0 < p →
    (∀ i < 2*p, x (a+i) = x (a+i+p)) → False
def PastEq (x : ℕ → α) (a b k : ℕ) : Prop :=
  ∀ i < k, x (a-(i+1)) = x (b-(i+1))
lemma PastEq.symm {a b k : ℕ} (h : PastEq x a b k) : PastEq x b a k :=
  fun i hi => (h i hi).symm
def LocalRule (x : ℕ → α) (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, ∀ a b, N+k ≤ a → N+k ≤ b →
    a ≤ f a+d → b ≤ f b+d → PastEq x a b k → x a = x b
theorem long_of_local [Fintype α]
    (ban : NoCube x N) (rule : LocalRule x f N) : LongLinks f N := by
  intro d
  obtain ⟨k,step⟩ := rule d
  let D := Fintype.card (Fin k → α)
  refine ⟨k+3*D+1,by omega,?_⟩
  intro a ha
  let g (i : ℕ) (r : Fin k) := x (a+i+r.val)
  obtain ⟨i,j,ij,hj,eq⟩ := finite_repeat (Fin k → α) g
  have bound : j ≤ D := hj
  by_contra! short
  have same (t : ℕ) (ht : t < k+2*(j-i)) :
      x (a+i+t) = x (a+j+t) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < k
      · exact congrFun eq (⟨t,small⟩ : Fin k)
      apply step (a+i+t) (a+j+t) (by omega) (by omega)
        (short (a+i+t) (by omega) (by omega)) (short (a+j+t) (by omega) (by omega))
      intro r hr
      rw [show a+i+t-(r+1) = a+i+(t-(r+1)) by omega,
        show a+j+t-(r+1) = a+j+(t-(r+1)) by omega]
      exact ih _ (by omega) (by omega)
  apply ban (a+i) (by omega) (j-i) (by omega)
  intro u hu
  rw [show a+i+u+(j-i) = a+j+u by omega]
  exact same u (by omega)

/-- A source may be used by at most one target. Several sources can
initially be available for the same target. -/
structure Sources (pay : ℕ → Prop) (link : ℕ → ℕ → Prop) (N : ℕ) : Prop where
  issue : ∀ a ≥ N, pay a → ∃ i, link a i
  back : ∀ a i, N ≤ a → pay a → link a i → i ≤ a ∧ pay i
  unique : ∀ a b i, N ≤ a → N ≤ b → pay a → pay b → link a i → link b i → a = b

variable {pay : ℕ → Prop} {link : ℕ → ℕ → Prop}

/-- Select the earliest allowed source at every event and keep all
other positions fixed. The resulting injection preserves event status.
Bounding a selected distance bounds every allowed distance there. -/
theorem Sources.assign (h : Sources pay link N) :
    ∃ f, Flow f N ∧ (∀ a ≥ N, pay (f a) ↔ pay a) ∧
      ∀ a ≥ N, pay a → link a (f a) ∧ ∀ i, link a i → f a ≤ i := by
  classical
  let f (a : ℕ) := if hit : N ≤ a ∧ pay a then Nat.find (h.issue a hit.1 hit.2) else a
  have yes (a : ℕ) (ha : N ≤ a) (pa : pay a) :
      link a (f a) ∧ ∀ i, link a i → f a ≤ i := by
    unfold f
    rw [dite_eq_left (And.intro ha pa)]
    exact ⟨Nat.find_spec _,fun _ => Nat.find_min' _⟩
  have no (a : ℕ) (pa : ¬ pay a) : f a = a := dite_eq_right (fun h => pa h.2)
  have fixed (a : ℕ) (ha : N ≤ a) : pay (f a) ↔ pay a := by
    by_cases pa : pay a
    · exact iff_of_true (h.back a _ ha pa (yes a ha pa).1).2 pa
    rw [no a pa]
  refine ⟨f,⟨?_,?_⟩,fixed,yes⟩
  · intro a ha
    by_cases pa : pay a
    · exact (h.back a _ ha pa (yes a ha pa).1).1
    exact (no a pa).le
  intro a ha b hb eq
  have same : pay a ↔ pay b := by rw [← fixed a ha,← fixed b hb,eq]
  by_cases pa : pay a
  · have left := (yes a ha pa).1
    rw [eq] at left
    exact h.unique _ _ _ ha hb pa (same.mp pa) left (yes b hb (same.mp pa)).1
  rwa [no a pa,no b (mt same.mpr pa)] at eq

/-- Sufficiently late events are all used, even if the allowed source
was not specified uniquely. -/
theorem Sources.saturation (h : Sources pay link N) :
    ∃ L, ∀ i ≥ L, pay i → ∃ a ≥ N, pay a ∧ link a i := by
  obtain ⟨f,moves,keep,first⟩ := h.assign
  obtain ⟨L,cover⟩ := moves.onto_tail
  refine ⟨L,fun i hi pi => ?_⟩
  obtain ⟨a,ha,rfl⟩ := cover i hi
  have pa := (keep a ha).mp pi
  exact ⟨a,ha,pa,(first a ha pa).1⟩

/-- On a finite cube-free alphabet, bounded links cannot determine
the next symbol from a fixed length of history. -/
theorem Sources.impossible [Fintype α] (h : Sources pay link N) (ban : NoCube x N)
    (rule : ∀ d : ℕ, ∃ k : ℕ, ∀ a b, N+k ≤ a → N+k ≤ b →
      (pay a → ∀ i, link a i → a ≤ i+d) → (pay b → ∀ i, link b i → b ≤ i+d) →
      PastEq x a b k → x a = x b) : False := by
  obtain ⟨f,moves,_,first⟩ := h.assign
  apply finite_width moves
  apply long_of_local ban
  intro d
  obtain ⟨k,test⟩ := rule d
  refine ⟨k,fun a b ha hb sa sb => test _ _ ha hb ?_ ?_⟩
  · exact fun pa i v => sa.trans (Nat.add_le_add_right ((first a (by omega) pa).2 i v) d)
  exact fun pb i v => sb.trans (Nat.add_le_add_right ((first b (by omega) pb).2 i v) d)
end EventWidth
end OMA.F1

namespace OMA.CurlingProof
section FiniteMemoryCuts
open OMA.F1
variable {w : Line} {B M t a b k p q L lag : ℤ} {m : ℕ}
theorem Actual.forgets (v : Actual w B M) (big : B < k) :
    ∃ H : ℤ, 0 < H ∧ ∀ a, 2*B ≤ a →
      ∃ i j, a ≤ i ∧ i < j ∧ j < a+H ∧ Tail w w i j k ∧ w i ≠ w j := by
  let D := Fintype.card (Fin k.toNat → Fin M.toNat)
  have bp := v.bp
  refine ⟨k+4*D+B,by omega,?_⟩
  intro a l
  let code (n : ℕ) (r : Fin k.toNat) : Fin M.toNat :=
    ⟨(w (a+n+r.val)-2).toNat,by have := (v.law (a+n+r.val) (by omega)).bounds; omega⟩
  obtain ⟨u,h,lt,hi,eq⟩ := finite_repeat _ code
  change h ≤ D at hi
  have block : Block w w (a+u) (a+h) k := by
    intro r lo hr
    have e := congrArg Fin.val (congrFun eq (⟨r.toNat,by omega⟩ : Fin k.toNat))
    change (w (a+u+r.toNat)-2).toNat = (w (a+h+r.toNat)-2).toNat at e
    rw [Int.toNat_of_nonneg lo] at e
    have := (v.law (a+u+r) (by omega)).bounds
    have := (v.law (a+h+r) (by omega)).bounds
    omega
  obtain ⟨d,nn,diff,same⟩ := v.diverge (by omega) big (by omega) block.tail
  refine ⟨_,_,by omega,by omega,?_,same.sub (by omega),diff⟩
  by_contra! far
  let z := a+u
  let P : ℤ := h-u
  have ze : z = a+u := rfl
  have pe : P = (h:ℤ)-u := rfl
  obtain ⟨b,lo,up,two⟩ := v.windows (z+3*P+B) (by omega) 2 le_rfl (by have := v.top; omega)
  have cu : CuAt w b P := by
    refine ⟨by omega,?_⟩
    intro i lb ub
    have e := same (i-(a+u+k+d)) (by omega) (by omega)
    rwa [show a+u+k+d+(i-(a+u+k+d)) = i by omega,
      show a+h+k+d+(i-(a+u+k+d)) = i+P by omega] at e
  have := v.force _ _ (by omega) (by omega) cu
  omega
theorem Actual.no_local_flow (v : Actual w B M) {N : ℕ} {f : ℕ → ℕ}
    (large : 2*B ≤ N) (moves : Flow f N)
    (determined : ∀ d : ℕ, ∃ k : ℤ, B < k ∧ ∀ a b : ℕ, N ≤ a → N ≤ b →
      a ≤ f a+d → b ≤ f b+d → Tail w w a b k → w a = w b) : False := by
  apply finite_width moves
  intro d
  obtain ⟨k,big,rule⟩ := determined d
  obtain ⟨H,hp,dup⟩ := v.forgets big
  refine ⟨H.toNat,by omega,?_⟩
  intro a late
  obtain ⟨i,j,l,lt,r,h,ne⟩ := dup a (by omega)
  by_contra! bad
  have i0 : (i.toNat:ℤ) = i := by omega
  have j0 : (j.toNat:ℤ) = j := by omega
  apply ne
  have := rule i.toNat j.toNat (by omega) (by omega)
    (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega)) (by rwa [i0,j0])
  rwa [i0,j0] at this
lemma ExitAt.gapBack (e : ExitAt w t p) (h : GapAtEnd w t m) :
    GapAtEnd w (t-2*p) m := by
  have pp := e.least.1.1
  have start := h.short e.two (by omega)
  have zero := h.1
  have cp (i : ℤ) (lo : t-2*p-m ≤ i) (hi : i < t-2*p) : w i = w (i+2*p) := by
    rw [e.least.1.2 i (by omega) (by omega),e.least.1.2 (i+p) (by omega) (by omega)]
    congr 1
    omega
  refine ⟨zero,?_,?_⟩
  · rw [cp _ le_rfl (by omega),show t-2*p-m+2*p = t-m by omega,h.2.1]
  intro i lo hi low
  rw [cp _ (by omega) hi] at low
  exact h.2.2 _ (by omega) (by omega) low
end FiniteMemoryCuts
end OMA.CurlingProof

namespace OMA.CurlingProof
section ChargeTheCuts
variable {w : Line} {B M t a b k p q L lag c : ℤ} {m : ℕ} {S : ℤ → Prop}
structure Debit (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) : Prop where
  prev : 0 ≤ c
  step : c ≤ t
  live : S c
  due : ∃ p, ExitAt w t p ∧ 2*B ≤ t-3*p ∧ c = t-3*p+lag ∧ GapAtEnd w t m
lemma ExitAt.same_charge (v : Actual w B M) (u : ExitAt w a p) (z : ExitAt w b q)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (h : GapAtEnd w a m) (g : GapAtEnd w b m) : a = b := by
  have e : p = q := by
    apply v.labels late
    · rwa [show a-3*p+3*p = a by omega]
    · rwa [show a-3*p+3*q = b by omega]
    · rw [show a-3*p+p = a-2*p by omega]
      exact u.gapBack h
    rw [show a-3*p+q = b-2*q by omega]
    exact z.gapBack g
  omega
lemma Debit.unique (f : Debit w B lag m S a c) (g : Debit w B lag m S b c)
    (v : Actual w B M) : a = b := by
  obtain ⟨p,u,late,e,h⟩ := f.due
  obtain ⟨q,z,_,eq,two⟩ := g.due
  exact ExitAt.same_charge v u z late (by omega) h two
def PaidAt (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) :=
  (S t ∧ Debit w B lag m S t c) ∨ (¬ S t ∧ t = c)
lemma PaidAt.unique (f : PaidAt w B lag m S a c) (g : PaidAt w B lag m S b c)
    (v : Actual w B M) : a = b := by
  rcases f with ⟨_,u⟩|⟨bad,rfl⟩ <;> rcases g with ⟨_,h⟩|⟨off,eq⟩
  · exact u.unique h v
  · exact (off (eq.symm ▸ u.live)).elim
  · exact (bad h.live).elim
  exact eq.symm
lemma PaidAt.different (f : PaidAt w B lag m S a c) (v : Actual w B M)
    (la : 2*B ≤ b) (low : w b = 2) (same : Tail w w a b k)
    (on : S a) (le : a+lag ≤ c+k) : False := by
  rcases f with ⟨_,u⟩|⟨off,_⟩
  · obtain ⟨p,e,_,h,_⟩ := u.due
    have cu := same.cube e.least.1 (by omega)
    have := v.bp
    have := v.force _ _ (by omega) (v.cube_fits la cu) cu
    omega
  exact off on
theorem Actual.no_debits (v : Actual w B M) (big : 2*B ≤ L)
    (detect : ∀ i j, L ≤ i → L ≤ j → Tail w w i j L → w i = 3 → w j = 2 → S i)
    (source : ∀ t, L ≤ t → S t → ∃ c, Debit w B lag m S t c) : False := by
  classical
  have bp := v.bp
  let N := L.toNat
  have ndef : (N:ℤ) = L := by dsimp [N]; omega
  have ex (n : ℕ) (late : N ≤ n) : ∃ c : ℕ, PaidAt w B lag m S n c := by
    by_cases he : S n
    · obtain ⟨t,d⟩ := source n (by omega) he
      exact ⟨t.toNat,Or.inl ⟨he,by rwa [Int.toNat_of_nonneg d.prev]⟩⟩
    exact ⟨n,Or.inr ⟨he,rfl⟩⟩
  choose! f hf using ex
  have moves : OMA.F1.Flow f N := by
    constructor
    · intro n hi
      rcases hf _ hi with ⟨_,u⟩|⟨_,eq⟩
      · have := u.step
        omega
      omega
    intro i il j jl eq
    have u := hf i il
    rw [eq] at u
    have := u.unique (hf j jl) v
    omega
  apply v.no_local_flow (by omega : 2*B ≤ N) moves
  intro d
  let k : ℤ := max L (d+lag)
  have kl : L ≤ k := le_max_left _ _
  have kd : d+lag ≤ k := le_max_right _ _
  refine ⟨k,by omega,?_⟩
  intro i j il jl is js same
  by_contra ne
  rcases (v.law i (by omega)).mismatch (v.law j (by omega))
      (same.sub (by omega)) ne with ⟨a,b⟩|⟨a,b⟩
  · exact (hf i il).different v (by omega) b same
      (detect _ _ (by omega) (by omega) (same.sub kl) a b) (by omega)
  exact (hf j jl).different v (by omega) a same.flip
    (detect _ _ (by omega) (by omega) (same.flip.sub kl) b a) (by omega)
end ChargeTheCuts
end OMA.CurlingProof

namespace OMA.CurlingProof
section NoBackwardExtension
variable {w : Line} {A : Marker} {a b j p s f B M t : ℤ}
lemma CuAt.extendLeft (cu : CuAt w t p) {d : ℤ} (nn : 0 ≤ d)
    (same : Tail w w (t-3*p) (t-2*p) d) : CuAt w (t-d) p := by
  refine ⟨cu.1,?_⟩
  intro i lo hi
  by_cases late : t-3*p ≤ i
  · exact cu.2 _ late (by omega)
  have h := same (i-(t-3*p)) (by omega) (by omega)
  rwa [show t-3*p+(i-(t-3*p)) = i by omega,
    show t-2*p+(i-(t-3*p)) = i+p by omega] at h
end NoBackwardExtension
end OMA.CurlingProof

namespace OMA.CurlingProof
section ForcedDouble
variable {w : Line} {B M t p : ℤ}
lemma CuAt.earlier_non_two (cu : CuAt w t p) (v : Actual w B M)
    (late : B < t) (fit : 3*p < t) (low : w (t-1) = 2) : w (t-3*p-1) ≠ 2 := by
  intro prev
  have pp := cu.1
  have eq : Tail w w (t-3*p) (t-2*p) 1 := by
    intro i l r
    rw [show i= -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,prev,
      cu.2 _ (by omega) (by omega),cu.2 (t-2*p-1+p) (by omega) (by omega),
      show t-2*p-1+p+p = t-1 by omega,low]
  have := v.force _ _ (by omega) (by omega) (cu.extendLeft (by omega) eq)
  omega
theorem Actual.double_three (v : Actual w B 3) (N : ℤ) :
    ∃ t, N ≤ t ∧ w t = 3 ∧ w (t+1) = 3 := by
  by_contra! isolated
  have bp := v.bp
  obtain ⟨K,big,hi⟩ := v.initial_cubes (2*B).toNat
  let L := max (N+1) (2*B+3*K+1)
  have le : N+1 ≤ L := le_max_left _ _
  have far : 2*B+3*K+1 ≤ L := le_max_right _ _
  apply v.no_debits (lag:= -1) (m:=1) (S:=fun i => w i = 3) (L:=L) (by omega)
  · exact fun _ _ _ _ _ h _ => h
  intro t l hit
  change w t = 3 at hit
  obtain ⟨p,fit,cu⟩ := v.least (by omega) hit
  have pp := cu.1.1
  have start : 2*B < t-3*p := by
    by_contra! small
    have := hi (t-3*p) p (by omega) (by omega) (by rw [sub_add_cancel]; exact cu.1)
    omega
  have low : w (t-1) = 2 := by
    have := (v.law (t-1) (by omega)).bounds
    by_contra ne
    have e := isolated (t-1) (by omega) (by omega)
    rw [sub_add_cancel] at e
    exact e hit
  have after : w (t+1) = 2 := by
    have := (v.law (t+1) (by omega)).bounds
    have := isolated t (by omega) hit
    omega
  obtain ⟨u,h,_,_,gap,exit⟩ := v.align (by omega) fit cu.1
    ⟨t-1,by omega,by omega,low⟩
  have eq : u = t := by
    by_contra ne
    exact gap _ (by omega) (by omega) after
  subst u
  have above := cu.1.earlier_non_two v (by omega) (by omega) low
  have := (v.law (t-3*p-1) (by omega)).bounds
  refine ⟨t-3*p-1,by omega,by omega,?_,p,exit,by omega,by omega,
    by decide,by simpa using low,?_⟩
  · omega
  intro i l r
  omega
end ForcedDouble
end OMA.CurlingProof
