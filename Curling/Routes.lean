module

public import Curling.Traces

@[expose] public section

/-!
# Two repeating stations and return comparisons

Coordinate switches and self returns, and relate the ordering on digit strings to the possible extensions of return records.

Proof credit: @Qwert-ly.
-/

/- The alternative in which both markers can repeat -/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
structure Both (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop where
  actual : Actual w B M
  best : StrongPair w A C
  ac : LiveRow w A C R
  ca : LiveRow w C A S
  left : R.repeats
  right : S.repeats
  base : 4*B ≤ L
  ready : Ready w A C L
  live : ∀ x, L ≤ x → ∀ d, d ≤ 4*B → (Marker.mk x d).recurs w
structure Tour (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  out : Direct w A C a c
  back : LiveSpan w C A c b
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {a b c d x y z t i j : ℤ}
theorem setup (act : Actual w B M) (g : StrongPair w A C)
    (p : LiveRow w A C R) (q : LiveRow w C A S)
    (h : R.repeats) (k : S.repeats) : ∃ L, Both w A C R S B M L := by
  obtain ⟨n,f⟩ := F1Rows.ready act g.toLivePair
  obtain ⟨l,live⟩ := act.recurrent_tail (4*B)
  refine ⟨max (4*B) (max n l),act,g,p,q,h,k,by omega,?_,?_⟩
  · exact ⟨fun {_ _} lo => f.ac (by omega), fun {_ _} lo => f.ca (by omega)⟩
  intro u lo
  exact live u (by omega)
lemma Tour.step (h : Tour w A C a b c) (g : EndPair w A C) : ReturnTo w A a b := by
  have lt := h.out.later
  have after_ := h.back.1.later
  refine ⟨⟨by omega,h.back.1.hit,?_⟩,h.out.fromA⟩
  intro i lo hit
  rcases lt_trichotomy i c with first | eq | last
  · exact (h.out.empty i lo first hit).elim
  · subst i
    have := g.apart _ _ hit h.out.hit
    have := g.left.pos
    have := g.right.pos
    omega
  exact h.back.1.first i last hit
lemma Tour.len (h : Tour w A C a b c) (g : EndPair w A C) :
    C.len ≤ c-a ∧ A.len ≤ b-c :=
  ⟨h.out.toChange.toUntilEnd.room g, h.back.1.room g.flip⟩
lemma Tour.endLeg (h : Tour w A C a b c)
    (f : Ready w A C L) (late : L ≤ b) :
    ∃ t, c ≤ t ∧ Direct w C A t b := by
  have head : Head w A C b := ⟨c,h.out.hit,h.back.1.toNextEnd⟩
  obtain ⟨t,leg⟩ := head.change
  exact ⟨t,le_of_not_gt (fun lt => leg.empty c lt h.back.1.later h.out.hit),
    leg,(f.ca late leg.toUntilEnd).2⟩
lemma Tour.same (h : Tour w A C a b c) (k : Tour w A C x y z)
    (g : BestPair w A C) (len : b-a = y-x) : SameReturn w a b x y := by
  have eq := h.out.unique g k.out
  have prefix_ := g.chain h.out.span k.out.span eq.le
  have suffix_ := g.flip.chain h.back k.back (by omega)
  have := g.left.pos
  have := g.right.pos
  refine ⟨len, ?_⟩
  intro t tl tr
  rcases lt_or_ge (a+t) c with lt | ge
  · have cp := prefix_ (a+t-c) (by omega) (by omega)
    rwa [show c+(a+t-c) = a+t by omega, show z+(a+t-c) = x+t by omega] at cp
  have cp := suffix_ (a+t-b) (by omega) (by omega)
  rwa [show b+(a+t-b) = a+t by omega, show y+(a+t-b) = x+t by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma flip : Both w C A S R B M L :=
  ⟨h.actual, flipStrong h.best, h.ca,h.ac,h.right,h.left,h.base,h.ready.flip,h.live⟩
lemma casesOf (u : ReturnTo w A a b) (late : L ≤ a) :
    (∃ c, Slice w A C a b c) ∨ ∃ c, Tour w A C a b c := by
  obtain ⟨c,r⟩ := h.best.oftenC.next a
  have before := r.later
  have span := h.ready.ac (by omega : L ≤ c) (show UntilEnd w A C a c from ⟨r,u.start⟩)
  rcases lt_trichotomy b c with lt | eq | gt
  · exact Or.inl ⟨c,span,u.toNextEnd,lt⟩
  · subst c
    have := h.best.apart _ _ u.hit r.hit
    have := h.best.left.pos
    have := h.best.right.pos
    omega
  right
  have after_ : UntilEnd w C A c b := ⟨u.toNextEnd.middle before.le gt,r.hit⟩
  refine ⟨c,⟨⟨span.1,?_⟩,span.2⟩,h.ready.ca (by omega) after_⟩
  intro i lo hi hit
  have := u.first i lo hit
  omega
lemma direct : ∃ a b, Direct w A C a b := by
  obtain ⟨a,late,hit⟩ := h.best.oftenA L
  obtain ⟨b,nx⟩ := h.best.oftenC.next a
  have head : Head w C A b := ⟨a,hit,nx⟩
  obtain ⟨u,r⟩ := head.change
  have := nx.later
  exact ⟨u,b,r,(h.ready.ac (by omega) r.toUntilEnd).2⟩
lemma bounds (u : ReturnTo w A a b) (late : L ≤ a) : A.len ≤ b-a ∧ b-a < 2*B := by
  refine ⟨u.span h.best.left,?_⟩
  have := h.actual.bp
  have := h.best.left.pos
  have := h.best.right.pos
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,v⟩
  · have := s.span.1.short h.actual.toHistory h.best.toEndPair h.best.oftenA
    have := s.internal
    omega
  have := v.out.toChange.toUntilEnd.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  omega
lemma viaLonger (u : Slice w A C a b c) (v : Tour w A C x y z)
    (late : L ≤ y) :
    b-a < y-x ∧ Tail w w b y (b-a) := by
  obtain ⟨t,le,d⟩ := v.endLeg h.ready late
  obtain ⟨short,_,cp⟩ := u.suffix h.best h.actual h.ca h.right d
  have := (v.len h.best.toEndPair).1
  exact ⟨by omega,cp.sub (le_max_left _ _)⟩
lemma sameSelf (u : Slice w A C a b c) (v : Slice w A C x y z)
    (len : b-a = y-x) : SameReturn w a b x y := by
  obtain ⟨p,q,d⟩ := h.flip.direct
  have r := (u.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  have s := (v.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  rw [← len] at s
  refine ⟨len,Tail.block ?_⟩
  rw [show a+(b-a) = b by omega,show x+(b-a) = y by omega]
  exact r.trans s.flip
lemma same (u : ReturnTo w A a b) (v : ReturnTo w A x y)
    (late : L ≤ a) (later : L ≤ x) : b-a = y-x ↔ SameReturn w a b x y := by
  refine ⟨fun len => ?_,fun cp => cp.1⟩
  have := u.later
  have := v.later
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,p⟩ <;>
    rcases h.casesOf v later with ⟨z,r⟩ | ⟨z,q⟩
  · exact h.sameSelf s r len
  · have := (h.viaLonger s q (by omega)).1
    omega
  · have := (h.viaLonger r p (by omega)).1
    omega
  exact p.same q h.best.toBestPair len
end Both
def spanLabel (e : ℕ → ℤ) (i : ℕ) : ℕ := (e (i+1)-e i).toNat
structure Stream (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop extends Both w A C R S B M L, Trace w A e where
  initial : L ≤ e 0
variable {e : ℕ → ℤ}
lemma Both.stream (h : Both w A C R S B M L) (start : A.ends w a) (late : L ≤ a) :
    ∃ e, Stream w A C R S B M L e ∧ e 0 = a := by
  choose next hn using h.best.oftenA.next
  let e (i : ℕ) := Nat.rec (motive := fun _ => ℤ) a (fun _ z => next z) i
  have hit (i : ℕ) : A.ends w (e i) := by
    cases i with
    | zero => exact start
    | succ i => exact (hn (e i)).hit
  exact ⟨e,⟨h,⟨fun i => ⟨hn (e i),hit i⟩⟩,late⟩,rfl⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma late (k : ℕ) : L ≤ e k :=
  h.initial.trans (h.strict.monotone (Nat.zero_le k))
lemma literal : Coding w A e (spanLabel e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro m n
  rw [← h.same (h.step m) (h.step n) (h.late m) (h.late n)]
  have := (h.step m).later
  have := (h.step n).later
  unfold spanLabel
  omega
lemma finite : OMA.CurlingWords.FiniteLetters (spanLabel e) := by
  refine ⟨(2*B).toNat,?_⟩
  intro i
  have := h.bounds (h.step i) (h.late i)
  have := (h.step i).later
  unfold spanLabel
  omega
lemma priced : ∃ price, Ranked w A e (spanLabel e) price :=
  h.literal.prices h.finite h.actual (h.base.trans h.initial)
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
noncomputable def spots (w : Line) (C : Marker) (a b : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (b-a).toNat).filter (fun k => C.ends w (b-k))
noncomputable def tally (w : Line) (C : Marker) (a b : ℤ) : ℕ :=
  (spots w C a b).card
noncomputable def depth (w : Line) (C : Marker) (c b : ℤ) : ℕ :=
  tally w C (c-1) b
lemma spot {k : ℕ} : k ∈ spots w C a b ↔ a < b-k ∧ C.ends w (b-k) := by
  classical
  rw [spots, Finset.mem_filter, Finset.mem_range]
  exact and_congr (by omega) Iff.rfl
lemma initialSpot (u : LiveSpan w C A c b) : (b-c).toNat ∈ spots w C (c-1) b := by
  have := u.1.later
  exact spot.mpr ⟨by omega,by rw [show b-↑(b-c).toNat = c by omega]; exact u.1.fromA⟩
lemma depth_pos (u : LiveSpan w C A c b) : 0 < depth w C c b :=
  Finset.card_pos.mpr ⟨_,initialSpot u⟩
lemma spot_subset (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y)
    (le : b-c ≤ y-z) : spots w C (c-1) b ⊆ spots w C (z-1) y := by
  intro k hk
  obtain ⟨early,hit⟩ := spot.mp hk
  have cp := hit.copy (g.flip.chain u v le) (by omega) (by omega)
  rw [show y-(b-(b-k)) = y-k by omega] at cp
  exact spot.mpr ⟨by omega,cp⟩
lemma depth_le (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b ≤ depth w C z y ↔ b-c ≤ y-z := by
  constructor
  · intro le
    by_contra! gt
    have ss : spots w C (z-1) y ⊂ spots w C (c-1) b := by
      refine ⟨spot_subset g v u gt.le, ?_⟩
      intro bad
      have := (spot.mp (bad (initialSpot u))).1
      omega
    exact (not_lt_of_ge le) (Finset.card_lt_card ss)
  exact fun le => Finset.card_le_card (spot_subset g u v le)
lemma depth_eq (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b = depth w C z y ↔ b-c = y-z := by
  constructor
  · intro e
    exact le_antisymm ((depth_le g u v).mp e.le) ((depth_le g v u).mp e.ge)
  intro e
  exact le_antisymm ((depth_le g u v).mpr e.le) ((depth_le g v u).mpr e.ge)
lemma tour_tally (h : Tour w A C a b c) : tally w C a b = depth w C c b := by
  have := h.out.later
  have eq : spots w C a b = spots w C (c-1) b := by
    ext k
    rw [spot,spot]
    constructor
    · rintro ⟨lo,hit⟩
      have := h.out.first _ lo hit
      exact ⟨by omega,hit⟩
    rintro ⟨lo,hit⟩
    exact ⟨by omega,hit⟩
  unfold depth tally
  rw [eq]
lemma slice_tally (s : Slice w A C a b c) : tally w C a b = 0 := by
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.notMem_empty, iff_false]
  intro hit
  obtain ⟨lo,cp⟩ := spot.mp hit
  have := s.span.1.first _ lo cp
  have := s.internal
  omega
lemma tour_pos (v : Tour w A C a b c) : 0 < tally w C a b := by
  rw [tour_tally v]
  exact depth_pos v.back
lemma tour_order (g : BestPair w A C) (h : Tour w A C a b c) (k : Tour w A C x y z) :
    tally w C a b ≤ tally w C x y ↔ b-a ≤ y-x := by
  rw [tour_tally h, tour_tally k, depth_le g h.back k.back]
  have := h.out.unique g k.out
  omega
lemma depth_step (s : Slice w C A a b c) :
    depth w C a c = depth w C b c + 1 := by
  have lt := s.next.later
  have le := s.internal
  have eq : spots w C (a-1) c = insert (c-a).toNat (spots w C (b-1) c) := by
    ext k
    rw [Finset.mem_insert,spot,spot]
    constructor
    · rintro ⟨lo,h⟩
      by_cases first : c-k = a
      · exact Or.inl (by omega)
      have := s.next.first _ (by omega) h
      exact Or.inr ⟨by omega,h⟩
    rintro (rfl | ⟨lo,h⟩)
    · exact spot.mp (initialSpot s.span)
    exact ⟨by omega,h⟩
  have no : (c-a).toNat ∉ spots w C (b-1) c := by
    intro hit
    have := (spot.mp hit).1
    omega
  unfold depth tally
  rw [eq, Finset.card_insert_of_notMem no]
lemma depth_one (u : Direct w C A c b) (g : EndPair w A C) : depth w C c b = 1 := by
  have lt := u.later
  have eq : spots w C (c-1) b = {(b-c).toNat} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro mem
      obtain ⟨lo,hit⟩ := spot.mp mem
      have := g.apart _ _ u.hit hit
      have := g.left.pos
      have := g.right.pos
      by_contra ne
      exact u.empty _ (by omega) (by omega) hit
    rintro rfl
    exact initialSpot u.span
  unfold depth tally
  rw [eq, Finset.card_singleton]
lemma split_depth (g : LivePair w A C) (u : LiveSpan w C A c b)
    (two : 2 ≤ depth w C c b) : ∃ x, Slice w C A c x b := by
  obtain ⟨x,h⟩ := g.oftenC.next c
  by_cases lt : x < b
  · exact ⟨x,u,h,lt⟩
  have r : Direct w C A c b := by
    refine ⟨⟨u.1,?_⟩,u.2⟩
    intro i lo hi hit
    have := h.first _ lo hit
    omega
  have := depth_one r g.toEndPair
  omega
lemma proper_depth (g : LivePair w A C) (u : LiveSpan w C A c b) {n : ℕ}
    (pos : 0 < n) (lt : n < depth w C c b) :
    ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n := by
  suffices ∀ k : ℕ, depth w C c b = n + 1 + k →
      ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n from
    this (depth w C c b - (n+1)) (by omega)
  clear lt
  intro k
  induction k generalizing c with
  | zero =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    exact ⟨c,x,le_rfl,r,by omega⟩
  | succ k ih =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    obtain ⟨z,t,le,v,h⟩ := ih r.piece (by omega)
    exact ⟨z,t,r.next.later.le.trans le,v,h⟩
noncomputable def cap (w : Line) (C : Marker) (S : Row) : ℕ :=
  depth w C S.a S.c
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma cap_two : 2 ≤ cap w C S := by
  obtain ⟨i,lo,hi,hit⟩ := h.right
  rw [h.ca.word] at hit
  obtain ⟨x,r⟩ := h.best.oftenC.next S.a
  have le := r.first i lo (h.ca.hit.mp hit)
  have u : Slice w C A S.a x S.c := ⟨h.ca.line,r,by omega⟩
  have := depth_pos u.piece
  unfold cap
  rw [depth_step u]
  omega
lemma upper (u : LiveSpan w C A c b) : depth w C c b ≤ cap w C S :=
  (depth_le h.best.toBestPair u h.ca.line).mpr (h.ca.max u)
lemma limit (u : ReturnTo w A a b) (late : L ≤ a) : tally w C a b ≤ cap w C S := by
  rcases h.casesOf u late with ⟨_,s⟩ | ⟨_,v⟩
  · rw [slice_tally s]
    exact Nat.zero_le _
  rw [tour_tally v]
  exact h.upper v.back
end Both
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows
def Level (w : Line) (A C : Marker) (n : ℕ) (d : ℤ) : Prop :=
  ∃ a b, LiveSpan w A C a b ∧ depth w A a b = n ∧ b-a = d
noncomputable def countOf (w : Line) (A C : Marker) (S : Row) (u : ℕ) : ℕ := by
  classical
  exact if e : ∃ n, Level w A C n (u-S.span) then e.choose else 0
def literalStep (w : Line) (a b : ℤ) : ℤ × Line :=
  (b-a, fun i => if 0 ≤ i ∧ i < b-a then w (a+i) else 0)
def IsStep (w : Line) (A C : Marker) (k : ℕ) (s : ℤ × Line) : Prop :=
  ∃ a r b, Slice w A C a r b ∧ depth w A a b = k ∧ literalStep w a r = s
noncomputable def selfList (w : Line) (A C : Marker) (n i : ℕ) : ℤ × Line := by
  classical
  exact if e : ∃ s, IsStep w A C (n-i) s then e.choose else (0,fun _ => 0)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d r t : ℤ}
  {e : ℕ → ℤ} {n k i j u v : ℕ}
lemma Level.le (h : Level w A C n r) (s : Level w A C k t)
    (g : BestPair w A C) : n ≤ k ↔ r ≤ t := by
  obtain ⟨a,b,p,rfl,rfl⟩ := h
  obtain ⟨c,d,q,rfl,rfl⟩ := s
  exact depth_le g.flip p q
lemma Level.label (h : Level w A C n (u-S.span)) (g : BestPair w A C) :
    countOf w A C S u = n := by
  have ex : ∃ k, Level w A C k (u-S.span) := ⟨n,h⟩
  rw [countOf,dite_eq_left ex]
  exact le_antisymm ((ex.choose_spec.le h g).mpr le_rfl) ((h.le ex.choose_spec g).mpr le_rfl)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma visit (i : ℕ) : LiveSpan w A C (e i+S.span) (e (i+1)) :=
  h.layout.liveAC (h.layout.rest (h.step i) (h.late i))
    ((h.late i).trans (h.layout.firstA (h.step i).start (h.late i)).later.le)
lemma levelAt (i : ℕ) : Level w A C (depth w A (e i+S.span) (e (i+1)))
    (weight e i - S.span) :=
  ⟨_,_,h.visit i,rfl,by have := h.val i; omega⟩
lemma count_val (i : ℕ) :
    countOf w A C S (weight e i) = depth w A (e i+S.span) (e (i+1)) :=
  (h.levelAt i).label h.layout.best.toBestPair
lemma count_pos (i : ℕ) : 0 < countOf w A C S (weight e i) :=
  (h.count_val i).symm ▸ depth_pos (h.visit i)
lemma count_le (i j : ℕ) :
    countOf w A C S (weight e i) ≤ countOf w A C S (weight e j) ↔ weight e i ≤ weight e j := by
  rw [h.count_val,h.count_val,(h.levelAt i).le (h.levelAt j) h.layout.best.toBestPair]
  omega
lemma count_lt (i j : ℕ) :
    countOf w A C S (weight e i) < countOf w A C S (weight e j) ↔ weight e i < weight e j := by
  rw [← not_le,h.count_le,not_le]
lemma count_eq (i j : ℕ) :
    countOf w A C S (weight e i) = countOf w A C S (weight e j) ↔ weight e i = weight e j := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=weight e i),h.count_le,h.count_le]
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows
variable {w : Line} {A C : Marker} {a b c d r s i j t : ℤ} {n k : ℕ}
lemma matchA (u : A.ends w a) (v : A.ends w c) (e : Block w w a c j)
    (l : a ≤ t) (h : t ≤ a+j) (m : A.ends w t) : A.ends w (c+(t-a)) := by
  intro z lo hi
  rw [m _ lo hi,add_assoc c]
  by_cases lt : t-a+z < 0
  · have f := u.same v (t-a+z) (by omega) lt
    rwa [show a+(t-a+z) = t+z by omega] at f
  have f := e (t-a+z) (by omega) (by omega)
  rwa [show a+(t-a+z) = t+z by omega] at f
lemma literal_eq (p : literalStep w a r = literalStep w c s) :
    SameReturn w a r c s := by
  have len : r-a = s-c := congrArg Prod.fst p
  refine ⟨len,?_⟩
  intro i l h
  simpa only [literalStep,ite_eq_left (And.intro l h),ite_eq_left (And.intro l (h.trans_eq len))]
    using congrFun (congrArg Prod.snd p) i
lemma self_step (g : BestPair w A C) (u : Slice w A C a r b) :
    selfList w A C (depth w A a b) 0 = literalStep w a r := by
  have ex : ∃ s, IsStep w A C (depth w A a b) s := ⟨_,a,r,b,u,rfl,rfl⟩
  rw [selfList,Nat.sub_zero,dite_eq_left ex]
  obtain ⟨c,s,d,v,count,eq⟩ := ex.choose_spec
  rw [← eq]
  have same := (depth_eq g.flip v.span u.span).mp count
  have other := (depth_eq g.flip v.piece u.piece).mp
    (by rw [depth_step u,depth_step v] at count; omega)
  have cp := g.chain v.span u.span same.le
  have := g.left.pos
  have := v.internal
  have le : s-c = r-a := by omega
  unfold literalStep
  apply Prod.ext le
  funext i
  dsimp only
  rw [← le]
  split
  · have x := cp (c-d+i) (by omega) (by omega)
    rwa [show d+(c-d+i) = c+i by omega,show b+(c-d+i) = a+i by omega] at x
  rfl
lemma self_next (u : Slice w A C a r b) (i : ℕ) :
    selfList w A C (depth w A a b) (i+1) = selfList w A C (depth w A r b) i := by
  unfold selfList
  rw [depth_step u,show depth w A r b+1-(i+1) = depth w A r b-i by omega]
lemma same_step (g : LivePair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a < t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    ∃ r s, Slice w A C a r b ∧ Slice w A C c s d ∧
      r-a = s-c ∧ r ≤ t ∧ Block w w r s (j-(r-a)) := by
  obtain ⟨r,x⟩ := g.oftenA.next a
  obtain ⟨s,y⟩ := g.oftenA.next c
  have f := x.first t lt hit
  have l := x.later
  have h := y.first _ (by omega : c < c+(r-a))
    (matchA u.1.fromA v.1.fromA e l.le (by omega) x.hit)
  have q := y.later
  have m := x.first _ (by omega : a < a+(s-c))
    (matchA v.1.fromA u.1.fromA e.flip q.le (by omega) y.hit)
  refine ⟨r,s,⟨u,x,by omega⟩,⟨v,y,by omega⟩,by omega,f,?_⟩
  intro i lo hi
  have z := e (r-a+i) (by omega) (by omega)
  rwa [show a+(r-a+i) = r+i by omega,show c+(r-a+i) = s+i by omega] at z
theorem read_self (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a ≤ t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
      ∀ i, i < depth w A a b - depth w A t b →
        selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i := by
  suffices aux : ∀ n : ℕ, t-a ≤ (n:ℤ) →
      depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
        ∀ i, i < depth w A a b - depth w A t b →
          selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i from
    aux (t-a).toNat (by omega)
  intro n
  induction n generalizing a c j with
  | zero =>
    intro hi
    have := depth_pos v
    rw [show a = t by omega]
    rw [sub_self,add_zero]
    exact ⟨by omega,by omega,fun i l => by omega⟩
  | succ n ih =>
    intro hi
    rcases lt.eq_or_lt with rfl|l
    · have := depth_pos v
      rw [sub_self,add_zero]
      exact ⟨by omega,by omega,fun i k => by omega⟩
    obtain ⟨r,s,p,q,eq,bound,copy⟩ := same_step g.toLivePair u v e past l rt le hit
    have := p.next.later
    obtain ⟨balance,short,same⟩ := ih p.piece q.piece copy (by omega) bound (by omega) (by omega)
    have := depth_step p
    have := depth_step q
    rw [show c+(t-a) = s+(t-r) by omega]
    refine ⟨by omega,by omega,?_⟩
    intro i lo
    cases i with
    | zero =>
        rw [self_step g p,self_step g q]
        unfold literalStep
        apply Prod.ext eq
        funext k
        dsimp only
        rw [← eq]
        split
        · exact e k (by omega) (by omega)
        rfl
    | succ i =>
      rw [self_next p,self_next q]
      exact same i (by omega)
end OMA.CurlingProof.Isolated

namespace OMA.CurlingRotation
open OMA.CurlingComb
structure ForkList {α : Type*} (f : ℕ → α) (z t w : ℕ) : Prop where
  pos : 0 < t
  middle : t < w
  bigger : w < z
  outer : HasStep f (z-1) (z-t)
  same : Agree f (z-w) (t-1)
  diff : f (t-1) ≠ f (t-1+(z-w))
def FullStep {α : Type*} (f : ℕ → α) (z u : ℕ) : Prop :=
  ∃ p, 0 < p ∧ p ≤ u+1 ∧ Agree f p (z-u-2)
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}
theorem ForkList.short (r : ForkList f z t w) : 2*t < z := by
  have := r.pos
  have := r.middle
  have := r.bigger
  have := early r.outer (by omega) r.same (by omega) r.diff
  omega
lemma ForkList.unique (r : ForkList f z t w) (h : ForkList f z u w) : t = u := by
  have := r.pos
  have := h.pos
  rcases lt_trichotomy t u with l|e|l
  · exact (r.diff (h.same _ (by omega))).elim
  · exact e
  exact (h.diff (r.same _ (by omega))).elim
theorem ForkList.regular_follower (r : ForkList f z t w) (h : ForkList f z w j) : False :=
  r.diff (h.outer _ (by have := r.pos; have := r.middle; have := r.bigger; omega))
theorem ForkList.no_smaller (r : ForkList f z t w) (s : FullStep f z u) : t ≤ u := by
  by_contra! small
  obtain ⟨p,pos,le,ag⟩ := s
  have := r.short
  have := r.middle
  have := r.bigger
  have sub : Agree (wrap f (z-t)) p (z-t-1) :=
    wrap_agree r.outer (by omega) (fun i hi => ag i (by omega)) (by omega)
  have loop : Loop (wrap f (z-t)) (z-t-1+1) := by
    rw [show z-t-1+1 = z-t by omega]
    exact wrap_loop _ _
  have per := (aligned r.outer (by omega) (by omega) pos (by omega) (loop.one_left sub)).1
  have := early per pos r.same (by omega) r.diff
  omega
theorem ForkList.two (r : ForkList f z t w) (s : FullStep f z t) :
    ∀ i, i < z-1 → f i = f (t-1) ∨ f i = f (t-1+(z-w)) := by
  have := r.pos
  have := r.short
  have := r.middle
  have := r.bigger
  have usePeriod (p : ℕ) (pos : 0 < p) (per : HasStep f (z-1) p) (le : p ≤ t+1) :
      ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near per pos r.same (by omega) (by omega) with all|done
    · have bad := all (t-1)
      rw [wrap_eq per pos _ (by omega),wrap_eq per pos _ (by omega)] at bad
      exact (r.diff bad).elim
    exact done
  obtain ⟨p,pos,le,ag⟩ := s
  obtain ⟨a,b,pair⟩ : ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near r.outer (by omega) ag (by omega) (by omega) with all|done
    · exact usePeriod p pos
        (aligned r.outer (by omega) (by omega) pos (by omega) all).1 le
    exact done
  intro i l
  have ne := r.diff
  rcases pair (t-1) (by omega) with e|e <;>
    rcases pair (t-1+(z-w)) (by omega) with g|g <;>
    rcases pair i l with k|k <;> grind
end OMA.CurlingRotation

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j x : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}
lemma self_shift (le : b ≤ z) (i : ℕ) :
    selfList w A C b i = selfList w A C z (i + (z-b)) := by
  unfold selfList
  rw [show z-(i+(z-b)) = b-i by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma read_return (prefixEq : Block w w (e v) (e n) j)
    (endLt : e n+j < e (n+1)) (lo : e v+S.span ≤ x)
    (hi : x < e (v+1)) (copied : x ≤ e v+j) (hit : A.ends w x) :
    countOf w A C S (weight e v) + depth w A (e n+(x-e v)) (e (n+1)) =
      countOf w A C S (weight e n) + depth w A x (e (v+1)) ∧
    countOf w A C S (weight e v) - depth w A x (e (v+1)) < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S (weight e v) - depth w A x (e (v+1)) →
        selfList w A C (countOf w A C S (weight e v)) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [h.count_val,h.count_val]
  rw [show e n+(x-e v) = e n+S.span+(x-(e v+S.span)) by omega]
  refine read_self h.layout.best.toBestPair (h.visit v) (h.visit n) (j:=j-S.span)
    ?_ (by omega) lo hi (by omega) hit
  intro k l r
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  rw [add_assoc,add_assoc]
  exact prefixEq _ (by omega) (by omega)
lemma past_source (d : SplitAt w C e z a n u v j) (hit : A.ends w x)
    (hi : x < e (v+1)) (span : LiveSpan w A C x (e (v+1)))
    (lt : countOf w A C S (weight e u) < depth w A x (e (v+1))) :
    x-A.len < e v+j := by
  by_contra! bad
  have g := h.layout.best.toBestPair
  rw [h.count_val] at lt
  have more := mt (depth_le g.flip span (h.visit u)).mpr (not_le.mpr lt)
  have back := hit.copy d.offset.copy.flip (by omega) hi.le
  have lim := h.layout.limited (h.step u) (h.step v) (h.less d.lt) d.offset
  have side := g.apart _ _ back (h.step u).start
  have := g.left.pos
  have := (h.layout.firstA (h.step u).start (h.late u)).first _ (by omega) back
  omega
lemma key_agree (d : SplitAt w C e z a n u v j) :
    countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
        selfList w A C (countOf w A C S z) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [← d.source,← d.base]
  have pos := h.count_pos n
  by_cases large : countOf w A C S (weight e u) + 2 < countOf w A C S (weight e v)
  · obtain ⟨r,t,base,s,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit v)
      (n:=countOf w A C S (weight e u)+1) (by omega) (by rw [← h.count_val]; omega)
    have late := h.past_source d s.next.hit s.piece.1.later s.piece (by omega)
    have := h.layout.best.left.distance s.span.1.fromA s.next.hit s.next.later
    have rcopy := h.read_return d.fork.common.flip d.fork.bound base
      s.span.1.later (by omega) s.span.1.fromA
    have rcopy := rcopy.2
    rw [depth_step s,eq] at rcopy
    rwa [show countOf w A C S (weight e v) - countOf w A C S (weight e u) - 2 =
      countOf w A C S (weight e v) - (countOf w A C S (weight e u)+1+1) by omega]
  exact ⟨by omega,fun i l => by omega⟩
theorem full_step (d : SplitAt w C e z a n u v j) (lt : weight e n < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨short,same⟩ := h.key_agree d
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [← d.base,h.count_lt,d.base]
    exact lt
  refine ⟨countOf w A C S z-countOf w A C S (weight e n),by omega,by omega,?_⟩
  intro i l
  exact (same i l).trans (self_shift less.le i)
theorem key_step (d : Key w C e B z a b) (lt : b < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨n,g,rfl⟩ := d
  obtain ⟨u,v,j,r⟩ := h.keyHit g
  exact h.full_step r lt
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k x y : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}
structure LastOn (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v : ℕ) (x : ℤ) : Prop where
  start : e v+S.span ≤ x
  fine : x < e (v+1)
  hit : A.ends w x
  last : ∀ t, x < t → A.ends w t → e (v+1) ≤ t
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma last_on (v : ℕ) : ∃ x, LastOn w A C S e v x := by
  obtain ⟨x,l,r,m,t⟩ := h.layout.lastA (h.step v) (h.late v)
  exact ⟨x,l,r,m,t⟩
lemma one_left (s : LastOn w A C S e v x) : depth w A x (e (v+1)) = 1 := by
  have span := span_inside (h.visit v) s.start s.fine s.hit
  exact depth_one (show Direct w A C x (e (v+1)) from
    ⟨⟨span.1,fun t l r hit => r.not_ge (s.last _ l hit)⟩,span.2⟩) h.layout.best.toEndPair.flip
lemma last_before (s : LastOn w A C S e v x) (late : e (v+1)-C.len ≤ e v+j) :
    x ≤ e v+j := by
  have := h.layout.best.apart _ _ s.hit (h.step v).hit
  have := s.fine
  have := h.layout.best.left.pos
  omega
theorem read_edge (s : LastOn w A C S e v x) (pre : Block w w (e v) (e n) j)
    (past : e n+j < e (n+1)) (bound : e v+j < e (v+1))
    (edge : x ≤ e v+j) (lt : weight e v < weight e n) :
    (∀ i, i < countOf w A C S (weight e v)-1 →
        selfList w A C (countOf w A C S (weight e v)) i =
        selfList w A C (countOf w A C S (weight e n)) i) ∧
    ∃ r, e n+j < r ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e v)-1) =
      literalStep w (e n+(x-e v)) r := by
  obtain ⟨bal,_,cp⟩ := h.read_return pre past s.start s.fine edge s.hit
  rw [h.one_left s] at bal cp
  have inc := (h.count_lt v n).mpr lt
  have len := (h.layout.firstA (h.step v).start (h.late v)).room h.layout.best.toEndPair.flip
  have lo := s.start
  have atN := s.hit.copy pre.tail (by omega) edge
  rw [show e n+j-(e v+j-x) = e n+(x-e v) by omega] at atN
  have span := span_inside (h.visit n) (by omega) (by omega) atN
  obtain ⟨r,q⟩ := split_depth h.layout.best.toLivePair.flip span (by omega)
  refine ⟨cp,r,?_,?_⟩
  · by_contra! bad
    have := q.next.later
    have back := q.next.hit.copy pre.tail.flip (by omega) bad
    have := s.last _ (by omega) back
    omega
  have eq := self_step h.layout.best.toBestPair q
  have := h.count_pos v
  unfold selfList at eq ⊢
  rw [Nat.sub_zero] at eq
  rwa [show countOf w A C S (weight e n) - (countOf w A C S (weight e v)-1) =
    depth w A (e n+(x-e v)) (e (n+1)) by omega]
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
  {e : ℕ → ℤ} {n q v i : ℕ}
structure SharedEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v n i : ℕ)
    (j : ℤ) : Prop where
  late : ∃ x, LastOn w A C S e v x ∧ x ≤ e v+j
  bound : e v+j < e (v+1)
  one : Block w w (e v) (e n) j
  two : Block w w (e v) (e i) j
  pre : e n+j < e (n+1)
  post : e i+j < e (i+1)
  diff : w (e n+j) ≠ w (e i+j)
lemma SharedEnd.flip (u : SharedEnd w A C S e v n i j) : SharedEnd w A C S e v i n j :=
  ⟨u.late,u.bound,u.two,u.one,u.post,u.pre,u.diff.symm⟩
noncomputable def TripFork (w : Line) (A C : Marker) (S : Row) (z t y : ℕ) : Prop :=
  ForkList (selfList w A C (countOf w A C S z))
    (countOf w A C S z) (countOf w A C S t) (countOf w A C S y)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipped (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    SharedEnd w A C S e (n-q) n i j := by
  obtain ⟨x,t⟩ := h.last_on (n-q)
  have cut := (u.clip.resolve_left (by omega)).2
  have := u.back
  have := u.next
  have hi := h.last_before t (j:=s) (by omega)
  have gap := u.pay.shift
  have e1 : Block w w (e (n-q)) (e n) j := fun k l b => u.fork.common.flip k l (by omega)
  have early : x ≤ e (n-q)+j := by
    by_contra! bad
    have eq := u.fork.common.flip (x-1-e (n-q)) (by have := r.nn; omega) (by omega)
    rw [show e (n-q)+(x-1-e (n-q)) = x-1 by omega,t.hit.low h.layout.best.left] at eq
    exact u.pay.gap _ (by omega) (by omega) eq.symm
  exact ⟨⟨x,t,early⟩,by have := u.fork.before; omega,e1,
    fun k l b => (e1 k l b).trans (r.common k l b),r.bound,r.before,by rw [r.high,r.low]; decide⟩
lemma share_le (u : SharedEnd w A C S e v n i j) : weight e v ≤ weight e i := by
  obtain ⟨x,t,l⟩ := u.late
  have le := (h.read_return u.two u.post t.start t.fine l t.hit).2.1
  rw [h.one_left t] at le
  exact (h.count_le _ _).mp (by omega)
lemma share_ne (u : SharedEnd w A C S e v n i j) : weight e n ≠ weight e i := by
  intro eq
  obtain ⟨x,t,l⟩ := u.late
  have lo := t.start
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  have := u.pre
  exact u.diff (((h.literal n i).mpr eq).2 j (by omega) (by omega))
theorem share_fork (u : SharedEnd w A C S e v n i j)
    (mid : weight e v < weight e n) (big : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e v) (weight e n) := by
  obtain ⟨x,t,l⟩ := u.late
  obtain ⟨a,r,hr,eqr⟩ := h.read_edge t u.one u.pre u.bound l mid
  obtain ⟨b,d,hd,eqd⟩ := h.read_edge t u.two u.post u.bound l (mid.trans big)
  have sm := (h.count_lt v n).mpr mid
  have lg := (h.count_lt n i).mpr big
  have pos := h.count_pos v
  refine ⟨pos,sm,lg,?_,?_,?_⟩
  · intro k lo
    exact (b k (by omega)).symm.trans (self_shift (sm.trans lg).le k)
  · intro k lo
    exact (b k lo).symm.trans ((a k lo).trans (self_shift lg.le k))
  intro bad
  rw [← self_shift lg.le,eqr,eqd] at bad
  have same := (literal_eq bad).2 (e v+j-x) (by omega) (by omega)
  rw [show e i+(x-e v)+(e v+j-x) = e i+j by omega,
    show e n+(x-e v)+(e v+j-x) = e n+j by omega] at same
  exact u.diff same.symm
theorem clipped_le (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    weight e (n-q) ≤ weight e i ∧ weight e (n-q) < weight e n ∧ weight e n ≠ weight e i :=
  ⟨h.share_le (h.clipped u r),h.higher u,h.share_ne (h.clipped u r)⟩
theorem clipped_fork (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (lt : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e (n-q)) (weight e n) :=
  h.share_fork (h.clipped u r) (h.higher u) lt
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {q t y z b u v : ℕ}
def ClipPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (q z t y : ℕ) : Prop :=
  ∃ n j p s f, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n-q) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j
lemma FirstPay.clip (p : FirstPay w C e B z t y) : ClipPay w C e B 1 z t y := p.pay
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clip_le (p : ClipPay w C e B q z t y) : t ≤ z ∧ t < y ∧ y ≠ z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_le d r
lemma clip_fork (p : ClipPay w C e B q z t y) (lt : y < z) :
    TripFork w A C S z t y := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_fork d r lt
lemma clip_flip (p : ClipPay w C e B q z t y) (lo : t < z) (hi : z < y) :
    TripFork w A C S y t z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.share_fork (h.clipped d r).flip lo hi
theorem first_le (p : FirstPay w C e B z t y) : t ≤ z ∧ t < y ∧ y ≠ z :=
  h.clip_le p.clip
theorem first_fork (p : FirstPay w C e B z t y) (lt : y < z) :
    TripFork w A C S z t y :=
  h.clip_fork p.clip lt
theorem first_unique (p : FirstPay w C e B z t y) (r : FirstPay w C e B z u y)
    (lt : y < z) : t = u := by
  have eq := ForkList.unique (h.first_fork p lt) (h.first_fork r lt)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨i,_,_,_,_,_,rfl,_⟩ := r.pay
  exact (h.count_eq _ _).mp eq
theorem first_next (p : FirstPay w C e B z t y) (r : FirstPay w C e B z y v)
    (lt : v < z) : False :=
  ForkList.regular_follower (h.first_fork p ((h.first_le r).2.1.trans lt)) (h.first_fork r lt)
theorem clip_key (p : ClipPay w C e B q z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u := by
  have le := ForkList.no_smaller (h.clip_fork p lt) (h.key_step k lo)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p
  obtain ⟨m,g,_⟩ := k
  obtain ⟨i,j,s,d⟩ := h.keyHit g
  rw [← d.source] at le ⊢
  exact (h.count_le _ _).mp le
theorem first_key (p : FirstPay w C e B z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u :=
  h.clip_key p.clip lt k lo
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps OMA.CurlingRotation
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n q t u y z : ℕ}
def Reg (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ OMA.CurlingWords.Pair D t z
def Irr (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ ¬ OMA.CurlingWords.Pair D t z
def Joint (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ) :=
  ∃ t y b q, ClipPay w C e B q z t y ∧ Key w C e B z t b
structure TopCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z : ℕ) : Prop
    extends BaseRow w C e B M z z where
  deny : ¬ Joint w C e B z
lemma BaseRow.keyLow (v : BaseRow w C e B M z z) (d : Key w C e B z t b) :
    Low (weight e) z b := by
  obtain ⟨i,g,rfl⟩ := d
  exact ⟨v.present i,lt_of_le_of_ne (v.top i) g.high⟩
lemma BaseRow.clipLow (v : BaseRow w C e B M z z) (d : ClipPay w C e B q z t y) :
    Low (weight e) z y := by
  obtain ⟨i,_,_,_,_,g,_,rfl,_⟩ := d
  exact ⟨v.present i,lt_of_le_of_ne (v.top i) (v.least _ _ _ g.fork)⟩
lemma actualSplit {j p s f : ℤ} {r : ℕ} (d : F3Trace.Window w C e n j p s f B q r) :
    F3Trace.Window w C e n s p s f B q r := by
  have := d.pay.shift
  have := d.pay.early
  exact ⟨d.trace,d.hard,⟨d.pay.target,d.pay.endpoint.least,d.pay.copied,d.pay.fork,
    d.pay.start,le_rfl,by omega,d.pay.inside,d.pay.gap.sub (by omega) le_rfl,d.pay.endpoint⟩,
    d.late,d.pos,d.le,d.back,d.next,d.clip⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma regKey (v : BaseRow w C e B M z z) (r : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ OMA.CurlingWords.Pair (weight e) z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular v.toPreferred r.1.2 r.2
  refine ⟨b,v.keyLow key,?_,key⟩
  intro T
  obtain ⟨i,l,_,_,first,last⟩ := word T
  exact ⟨i + 2,by omega,first,last⟩
theorem allKey (v : BaseRow w C e B M z z)
    (all : ∀ a, Low (weight e) z a → Reg (weight e) z a) (l : Low (weight e) z b) :
    ∃ a, Key w C e B z a b := by
  classical
  have next (i : ℕ) (ok : Low (weight e) z i) :
      ∃ j, Low (weight e) z j ∧ Key w C e B z i j := by
    obtain ⟨j,lo,_,key⟩ := h.regKey v (all i ok)
    exact ⟨j,⟨lo,key⟩⟩
  choose! g hg using next
  have p : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u s eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j s).2
  obtain ⟨k,o,d⟩ := p.lap l
  have key := (hg _ (d.stays (k - 1))).2
  rw [d.prev] at key
  exact ⟨_,key⟩
theorem someIrr (v : TopCase w C e B M z) : ∃ t, Irr (weight e) z t := by
  by_contra bad
  have all (a : ℕ) (l : Low (weight e) z a) : Reg (weight e) z a :=
    ⟨l,Classical.byContradiction fun no => bad ⟨a,l,no⟩⟩
  obtain ⟨n,j,p,s,f,q,_,lt,d⟩ := h.topClipped v.toBaseRow 0
  obtain ⟨a,key⟩ := h.allKey v.toBaseRow all ⟨v.toBaseRow.present n,lt⟩
  obtain ⟨b,eq,fork⟩ := h.keyedSplit key v.toBaseRow.toPreferred d.fork
  obtain ⟨_,_,_,match_⟩ := h.regKey v.toBaseRow
    (all _ ⟨v.toBaseRow.present _,(h.higher d).trans lt⟩)
  exact v.deny ⟨_,_,_,q,⟨n,s,p,s,f,actualSplit d,rfl,rfl,b,eq,fork⟩,match_⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u y z : ℕ}
def LocalOnly (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (n : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r → q = 1
structure JumpTo (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  lt : t < y
  target : Reg (weight e) z y
lemma Chosen.twoLocal (g : Chosen w C e B x a 2) : LocalOnly w C e B (a + 2) := by
  intro _ _ _ _ _ _ d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma jumpTo (v : BaseRow w C e B M z z) (l : Irr (weight e) z t) :
    ∃ y, JumpTo w C e B z t y := by
  obtain ⟨y,g,start⟩ := h.firstFollower v.toPreferred l.1.1
  rcases start with rfl|pay
  · exact False.elim (l.2 g.seen)
  have low := v.clipLow pay.clip
  refine ⟨y,l,g,pay,(h.first_le pay).2.1,low,?_⟩
  obtain ⟨b,f,rfl|other⟩ := h.firstFollower v.toPreferred low.1
  · exact f.seen
  exact False.elim (h.first_next pay other (v.clipLow other.clip).2)
lemma regNoClip (v : TopCase w C e B M z) (l : Reg (weight e) z t)
    (pay : FirstPay w C e B z t y) : False := by
  obtain ⟨b,_,_,d⟩ := h.regKey v.toBaseRow l
  exact v.deny ⟨t,y,b,1,pay.clip,d⟩
lemma onlyClip (g : Chosen w C e B x a n) (loc : LocalOnly w C e B (a + n))
    (diff : x (n - 2) ≠ x (n - 1))
    (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 ∧ r = 1 := by
  have one := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (diff (h.localFull g d).2.1)
  exact ⟨rfl,rfl⟩
lemma localReg (v : TopCase w C e B M z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (diff : x (n - 2) ≠ x (n - 1))
    (l : Reg (weight e) z (x (n - 1)) ∨ x (n - 1) = z) : x n = z := by
  by_contra bad
  have pay := h.fromOne v.toBaseRow.toPreferred g bad
    (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  rcases l with reg|last
  · exact h.regNoClip v reg pay
  have := (h.payRise pay).1
  have := (v.toBaseRow.clipLow pay.clip).2
  omega
lemma localJump (tgt : JumpTo w C e B z t y) (g : Chosen w C e B x a n)
    (word : Often (weight e) x (n + 1)) (pos : 0 < n)
    (loc : LocalOnly w C e B (a + n)) (diff : x (n - 2) ≠ x (n - 1))
    (last : x (n - 1) = t) : x n = y :=
  h.repeatFollower tgt.choice tgt.pay g word pos last
    (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
lemma localDouble (v : BaseRow w C e B M z z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (fit : 3 ≤ n)
    (one : x (n - 2) = z) (two : x (n - 1) = z) :
    Key w C e B z (x (n - 3)) (x n) := by
  have high : weight e (a + n) ≠ z := by
    intro bad
    have ban := h.noThree (z := z) (a + (n - 2)) ((g.text _ (by omega)).trans one)
      (by rw [show a + (n - 2) + 1 = a + (n - 1) by omega,g.text _ (by omega),two])
    exact ban (by rw [show a + (n - 2) + 2 = a + n by omega,bad])
  refine ⟨a + n,⟨high,v.sample,g.offers,?_,h.preferredFork v.toPreferred high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  have eq := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show a + n - 1 = a + (n - 1) by omega,show a + n - 3 * 1 = a + (n - 3) by omega]
    exact ⟨rfl,(g.text _ (by omega)).trans two,g.text _ (by omega)⟩
  have := (h.localPart g d).2.2 (by omega)
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c d i t u y z : ℕ}
structure Special (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z t y : ℕ) : Prop where
  base : TopCase w C e B M z
  jump : JumpTo w C e B z t y
  only : ∀ b, Low (weight e) z b → OMA.CurlingWords.Pair (weight e) z b →
    Reg (weight e) z b ∨ b = t
lemma twoOften (p : OMA.CurlingWords.Pair D a b) :
    Often D (fun i => if i = 0 then a else b) 2 := by
  intro N
  obtain ⟨j,l,x,y⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact x
  exact y
lemma threeOften (p : Triple D a b c) :
    Often D (fun i => if i = 0 then a else if i = 1 then b else c) 3 := by
  intro N
  obtain ⟨j,l,x,y,r⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact x
  · exact y
  exact r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma pickPair (p : OMA.CurlingWords.Pair (weight e) a b) :
    ∃ x i, Often (weight e) x 3 ∧ x 0 = a ∧ x 1 = b ∧ Chosen w C e B x i 2 := by
  obtain ⟨x,o,g,least⟩ := (twoOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),v⟩
lemma jumpPair (v : BaseRow w C e B M z z) (j : JumpTo w C e B z t y)
    (p : OMA.CurlingWords.Pair (weight e) a t) (diff : a ≠ t) :
    Triple (weight e) a t y ∧ t < a := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have ne : x 0 ≠ x 1 := by omega
  have end_ : x 2 = y := h.localJump j g o (by decide) g.twoLocal ne r
  have low := j.target.1.2
  have lt := (h.afterPair v.toPreferred g ne (by omega)).2
  refine ⟨?_,by omega⟩
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma increasingPair (v : Preferred w C e z) (p : OMA.CurlingWords.Pair (weight e) a b)
    (lt : a < b) : Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ : x 2 = z := by
    by_contra bad
    have := (h.afterPair v g (by omega) bad).2
    omega
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma riseEqual (v : BaseRow w C e B M z z)
    (p : Triple (weight e) z a b) (q : Triple (weight e) z c d)
    (l : a < b) (r : c < d) (lo : b < z) (hi : d < z) : a = c ∧ b = d := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  obtain ⟨j,_,j0,j1,j2⟩ := q 0
  have same := h.riseUnique (i := i) (j := j) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (v.short _ (by decide)) (v.short _ (by decide))
  rwa [i1,i2,j1,j2] at same
theorem special (v : TopCase w C e B M z) : ∃ t y, Special w C e B M z t y := by
  by_cases first : ∃ b, Irr (weight e) z b ∧ OMA.CurlingWords.Pair (weight e) z b
  · obtain ⟨t,l,p⟩ := first
    obtain ⟨y,j⟩ := h.jumpTo v.toBaseRow l
    have w1 := (h.jumpPair v.toBaseRow j p (ne_of_gt l.1.2)).1
    refine ⟨t,y,v,j,?_⟩
    intro a lo q
    by_cases reg : OMA.CurlingWords.Pair (weight e) a z
    · exact Or.inl ⟨lo,reg⟩
    obtain ⟨b,k⟩ := h.jumpTo v.toBaseRow (t := a) ⟨lo,reg⟩
    have w2 := (h.jumpPair v.toBaseRow k q (ne_of_gt lo.2)).1
    exact Or.inr (h.riseEqual v.toBaseRow w2 w1 k.lt j.lt k.target.1.2 j.target.1.2).1
  obtain ⟨t,l⟩ := h.someIrr v
  obtain ⟨y,j⟩ := h.jumpTo v.toBaseRow l
  exact ⟨t,y,v,j,fun a lo p => Or.inl ⟨lo,Classical.byContradiction
    (fun no => first ⟨a,⟨lo,no⟩,p⟩)⟩⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingLaps
variable {α : Type} {ok : α → Prop} {g : α → α} {a : α}
structure Walk (ok : α → Prop) (g : α → α) (a : α) (k : ℕ) (s : ℕ → α) : Prop where
  pos : 0 < k
  start : s 0 = a
  stays : ∀ i, ok (s i)
  step : ∀ i, s (i + 1) = g (s i)
  turn : ∀ i, 0 < i → s (i + k) = s i
  unique : ∀ i p, 0 < i → s i = s (i + p) → k ∣ p
theorem oneTrail (ha : ok a) (next : ∀ u, ok u → ok (g u))
    (inj : ∀ u v, ok u → ok v → u ≠ a → v ≠ a → g u = g v → u = v)
    (rank : α → ℕ) (b : ℕ) (bound : ∀ u, ok u → rank u < b)
    (one : ∀ u v, ok u → ok v → rank u = rank v → u = v) :
    ∃ k s, Walk ok g a k s := by
  classical
  let f : ℕ → α := Nat.rec a (fun _ x => g x)
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have stays (i : ℕ) : ok (f i) := by
    induction i with
    | zero => exact ha
    | succ i ih => exact next _ ih
  have back (i p : ℕ) (pos : 0 < p) (eq : f i = f (i + p)) :
      ∃ j, 0 < j ∧ f (1 + j) = f 1 := by
    induction i with
    | zero =>
      rw [Nat.zero_add p] at eq
      exact ⟨p,pos,by rw [Nat.add_comm]; exact congrArg g eq.symm⟩
    | succ i ih =>
      rw [Nat.succ_add] at eq
      by_cases u : i = 0
      · subst i
        rw [Nat.zero_add p] at eq
        exact ⟨p,pos,by rw [Nat.add_comm]; exact eq.symm⟩
      rcases Classical.em (f i = a) with x|x
      · exact ⟨i,by omega,by rw [Nat.add_comm]; exact congrArg g x⟩
      rcases Classical.em (f (i + p) = a) with y|y
      · exact ⟨i + p,by omega,by rw [Nat.add_comm]; exact congrArg g y⟩
      exact ih (inj _ _ (stays i) (stays (i + p)) x y eq)
  have rep : ∃ j, 0 < j ∧ f (1 + j) = f 1 := by
    let F (i : Fin (b + 1)) : Fin b := ⟨rank (f i.val),bound _ (stays _)⟩
    have bad : ¬ Function.Injective F := by
      intro mono
      have := Fintype.card_le_of_injective F mono
      simp at this
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    have same := one _ _ (stays i.val) (stays j.val) (congrArg Fin.val eq)
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine back i.val (j.val - i.val) (by omega) ?_
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    refine back j.val (i.val - j.val) (by omega) ?_
    rw [show j.val + (i.val - j.val) = i.val by omega]
    exact same.symm
  have minP (P : ℕ → Prop) (s : ∃ n, P n) : ∃ n, P n ∧ ∀ i, P i → n ≤ i :=
    ⟨Nat.find s,Nat.find_spec s,fun i hi => Nat.find_min' s hi⟩
  obtain ⟨h,⟨pos,root⟩,mn⟩ := minP _ rep
  have advance (i j n : ℕ) (eq : f i = f j) : f (i + n) = f (j + n) := by
    induction n with
    | zero => exact eq
    | succ n ih => exact congrArg g ih
  have turn (i : ℕ) (l : 0 < i) : f (i + h) = f i := by
    have u := advance (1+h) 1 (i - 1) root
    rwa [show 1 + h + (i - 1) = i + h by omega,show 1 + (i - 1) = i by omega] at u
  have divides (p : ℕ) (hit : f (1 + p) = f 1) : h ∣ p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases zero : p = 0
      · rw [zero]
        exact dvd_zero _
      have le : h ≤ p := mn p ⟨by omega,hit⟩
      have earlier := turn (1 + (p - h)) (by omega)
      rw [show 1 + (p - h) + h = 1 + p by omega,hit] at earlier
      have div := ih (p - h) (by omega) earlier.symm
      have add : h ∣ p - h + h := Nat.dvd_add div (dvd_refl h)
      rwa [Nat.sub_add_cancel le] at add
  refine ⟨h,f,pos,rfl,stays,step,turn,?_⟩
  intro i p lo eq
  apply divides
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases u : i = 0
    · subst i
      exact eq.symm
    apply ih (by omega)
    have nxt := advance (i+1) (i+1+p) (h - 1) eq
    rw [show i + 1 + (h - 1) = i + h by omega,
      show i + 1 + p + (h - 1) = i + p + h by omega,turn i (by omega),
      turn (i + p) (by omega)] at nxt
    exact nxt
end OMA.CurlingLaps

namespace OMA.CurlingLaps
abbrev Place := ℕ × ℕ
def Active (r : ℕ → Prop) (t : ℕ) (u : Place) : Prop :=
  u = (t,0) ∨ (r u.1 ∧ u.2 ≤ 2)
def move (g : ℕ → ℕ) (t y : ℕ) (u : Place) : Place :=
  if u.1 = t then (y,0) else if u.2 = 2 then (g u.1,0) else (u.1,u.2 + 1)
def label (z : ℕ) (u : Place) := if u.2 = 0 then u.1 else z
structure Route (r : ℕ → Prop) (g : ℕ → ℕ) (t y z : ℕ) : Prop where
  lt : t < y
  target : r y
  skip : ¬ r t
  bound : ∀ a, r a → a < z
  out : ∀ a, r a → r (g a) ∨ g a = t
  inj : ∀ a b, r a → r b → g a = g b → a = b
structure Track (r : ℕ → Prop) (g : ℕ → ℕ) (t y z k : ℕ) (s : ℕ → Place) : Prop
    extends Route r g t y z where
  path : Walk (Active r t) (move g t y) (t,0) k s
variable {r : ℕ → Prop} {g : ℕ → ℕ} {t y z k a b i j : ℕ} {s : ℕ → Place}
lemma Route.diff (v : Route r g t y z) (h : r a) : a ≠ t := by
  intro eq
  exact v.skip (eq ▸ h)
lemma Route.next (v : Route r g t y z) (u : Place) (p : Active r t u) :
    Active r t (move g t y u) := by
  rcases p with rfl|⟨h,l⟩
  · rw [show move g t y (t,0) = (y,0) by simp [move]]
    exact Or.inr ⟨v.target,by simp⟩
  rw [move,ite_eq_right (v.diff h)]
  split
  · rcases v.out u.1 h with yes|no
    · exact Or.inr ⟨yes,by simp⟩
    exact Or.inl (by rw [no])
  exact Or.inr ⟨h,show u.2 + 1 ≤ 2 by omega⟩
lemma Route.cancel (v : Route r g t y z) (u w : Place)
    (p : Active r t u) (q : Active r t w) (hu : u ≠ (t,0)) (hw : w ≠ (t,0))
    (eq : move g t y u = move g t y w) : u = w := by
  obtain ⟨a,_⟩ := Or.resolve_left p hu
  obtain ⟨b,_⟩ := Or.resolve_left q hw
  rw [move,ite_eq_right (v.diff a),move,ite_eq_right (v.diff b)] at eq
  split at eq
  · split at eq
    · exact Prod.ext (v.inj _ _ a b (congrArg Prod.fst eq)) (by omega)
    simp at eq
  split at eq
  · simp at eq
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext eq.1 (Nat.add_right_cancel eq.2)
theorem Route.track (v : Route r g t y z) : ∃ k s, Track r g t y z k s := by
  have small (u : Place) (ok : Active r t u) : u.1 < z ∧ u.2 ≤ 2 := by
    rcases ok with rfl|⟨h,l⟩
    · exact ⟨v.lt.trans (v.bound _ v.target),by simp⟩
    exact ⟨v.bound _ h,l⟩
  have bound (u : Place) (ok : Active r t u) : 3 * u.1 + u.2 < 3 * z := by
    have := small u ok
    omega
  have one (u w : Place) (p : Active r t u) (q : Active r t w)
      (eq : 3 * u.1 + u.2 = 3 * w.1 + w.2) : u = w := by
    have := small u p
    have := small w q
    exact Prod.ext (by omega) (by omega)
  obtain ⟨k,s,path⟩ := oneTrail (ok:=Active r t) (g:=move g t y) (a:=(t,0)) (Or.inl rfl : Active r t (t,0)) v.next v.cancel
    (fun u => 3 * u.1 + u.2) (3 * z) bound one
  exact ⟨k,s,v,path⟩
namespace Track
variable (v : Track r g t y z k s)
include v
lemma first : s 1 = (y,0) := by
  rw [v.path.step 0,v.path.start]
  simp [move]
lemma second : s 2 = (y,1) := by
  rw [v.path.step 1,v.first]
  simp [move,v.toRoute.diff v.target]
lemma third : s 3 = (y,2) := by
  rw [v.path.step 2,v.second]
  simp [move,v.toRoute.diff v.target]
lemma size : 3 ≤ k := by
  have pos := v.path.pos
  have eq := v.path.turn 1 (by decide)
  rw [v.first] at eq
  by_contra! tiny
  rcases show k = 1 ∨ k = 2 by omega with rfl|rfl
  · have same := v.second.symm.trans eq
    simp at same
  have same := v.third.symm.trans eq
  simp at same
lemma status (i : ℕ) : s i = (t,0) ∨ ∃ a, r a ∧
    (s i = (a,0) ∨ s i = (a,1) ∨ s i = (a,2)) := by
  rcases v.path.stays i with yes|⟨h,l⟩
  · exact Or.inl yes
  refine Or.inr ⟨(s i).1,h,?_⟩
  rcases show (s i).2 = 0 ∨ (s i).2 = 1 ∨ (s i).2 = 2 by omega with e|e|e
  · exact Or.inl (Prod.ext rfl e)
  · exact Or.inr (Or.inl (Prod.ext rfl e))
  exact Or.inr (Or.inr (Prod.ext rfl e))
end Track
end OMA.CurlingLaps

namespace OMA.CurlingLaps
open OMA.CurlingCycle
variable {r : ℕ → Prop} {g : ℕ → ℕ} {t y z k a b i n : ℕ} {s : ℕ → Place}
def roll (z : ℕ) (s : ℕ → Place) (a i : ℕ) :=
  if i = 0 then a else label z (s i)
lemma roll_eq (pos : 0 < i) : roll z s a i = label z (s i) :=
  ite_eq_right pos.ne'
namespace Track
variable (v : Track r g t y z k s)
include v
lemma low : y < z := v.toRoute.bound _ v.target
lemma introWord (a : ℕ) : roll z s a 1 = y ∧ roll z s a 2 = z := by
  rw [roll_eq (i := 1) (by decide),roll_eq (i := 2) (by decide),v.first,v.second]
  exact ⟨rfl,rfl⟩
lemma repeats (a i : ℕ) (pos : 0 < i) : roll z s a (i + k) = roll z s a i := by
  rw [roll_eq (i := i + k) (by omega),roll_eq pos,v.path.turn i pos]
omit v in
lemma letter (i : ℕ) (pos : 0 < i) (ne : roll z s a i ≠ z) :
    s i = (roll z s a i,0) := by
  rw [roll_eq pos] at ne ⊢
  unfold label at ne ⊢
  split at ne
  · rename_i eq
    rw [ite_eq_left eq]
    exact Prod.ext rfl eq
  exact False.elim (ne rfl)
lemma earlier (h : s i = (b,1)) : 1 < i ∧ s (i - 1) = (b,0) := by
  have hi : 1 < i := by
    by_contra! tiny
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [v.path.start] at h
      simp at h
    rw [v.first] at h
    simp at h
  have q := v.path.step (i - 1)
  rw [show i - 1 + 1 = i by omega,h,move] at q
  split at q
  · simp at q
  split at q
  · simp at q
  simp only [Prod.mk.injEq] at q
  exact ⟨hi,Prod.ext q.1.symm (by omega)⟩
lemma readStep (a i : ℕ) (entry : i = 0 → a ≠ y) :
    let x := roll z s a
    (x i ≠ x (i + 1) ∧ (r (x (i + 1)) ∨ x (i + 1) = z) ∧ x (i + 2) = z) ∨
    (x i = z ∧ x (i + 1) = t ∧ x (i + 2) = y ∧ ∃ b, r b ∧ g b = t) ∨
    (1 < i ∧ x i = z ∧ x (i + 1) = z ∧ r (x (i - 1)) ∧ x (i + 2) = g (x (i - 1))) := by
  dsimp only
  by_cases start : i = 0
  · subst i
    rw [(v.introWord a).1,(v.introWord a).2]
    exact Or.inl ⟨entry rfl,Or.inl v.target,rfl⟩
  rw [roll_eq (Nat.pos_of_ne_zero start),roll_eq (i := i + 1) (by omega),
    roll_eq (i := i + 2) (by omega),v.path.step (i + 1),v.path.step i]
  rcases v.status i with st|⟨b,h,st|st|st⟩
  · left
    rw [st]
    simpa [move,label,v.toRoute.diff v.target] using
      (show t ≠ y ∧ (r y ∨ y = z) ∧ z = z from ⟨v.lt.ne,Or.inl v.target,rfl⟩)
  · left
    rw [st]
    simp [move,label,v.toRoute.diff h,(v.toRoute.bound _ h).ne]
  · obtain ⟨lt,back⟩ := v.earlier st
    right
    right
    rw [roll_eq (i := i - 1) (by omega),back,st]
    simp [move,label,v.toRoute.diff h,lt,h]
  rw [st]
  rcases v.toRoute.out _ h with good|hit
  · left
    simp [move,label,v.toRoute.diff h,v.toRoute.diff good,good,(v.toRoute.bound _ good).ne']
  right
  left
  refine ⟨rfl,?_,?_,b,h,hit⟩
  · simp [move,label,v.toRoute.diff h,hit]
  simp [move,label,v.toRoute.diff h,hit]
lemma lastPair (a : ℕ) :
    roll z s a (k - 1) = z ∧
      (roll z s a k = z ∨ (roll z s a k = t ∧ ∃ b, r b ∧ g b = t)) := by
  have sz := v.size
  have d := v.readStep a (k - 1) (by omega)
  dsimp only at d
  rw [show k - 1 + 1 = k by omega,show k - 1 + 2 = 1 + k by omega,
    v.repeats a 1 (by decide),(v.introWord a).1] at d
  rcases d with ⟨_,_,bad⟩|⟨l,m,_,hit⟩|⟨_,l,m,_⟩
  · exact False.elim (v.low.ne bad)
  · exact ⟨l,Or.inr ⟨m,hit⟩⟩
  exact ⟨l,Or.inl m⟩
lemma spelling (stop : n ≤ 3 * k) (change : a ≠ roll z s a k) :
    Spelling (roll z s a) z n k := by
  refine ⟨v.size,stop,by rw [(v.introWord a).1]; exact v.low.ne,change,?_,?_⟩
  · intro i p hi _ ne same
    apply v.path.unique i p hi
    rw [Track.letter i hi ne,Track.letter (a:=a) (z:=z) (s:=s) (i + p) (by omega) (same ▸ ne),same]
  intro i pos _ one two three
  have d := v.readStep a i (by omega)
  dsimp only at d
  rw [one,two,three] at d
  rcases d with ⟨bad,_⟩|⟨_,_,bad,_⟩|⟨_,_,_,h,hit⟩
  · exact bad rfl
  · exact v.low.ne' bad
  rcases v.toRoute.out _ h with regular|irregular
  · exact (v.toRoute.bound _ regular).ne' hit
  have := v.lt.trans v.low
  omega
end Track
end OMA.CurlingLaps

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n q r t y z : ℕ}
structure Atlas (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z t y k : ℕ)
    (g : ℕ → ℕ) (s : ℕ → Place) : Prop where
  spec : Special w C e B M z t y
  route : Track (Reg (weight e) z) g t y z k s
  keys : ∀ b, Reg (weight e) z b →
    OMA.CurlingWords.Pair (weight e) z (g b) ∧ Key w C e B z b (g b)
lemma Atlas.row (v : Atlas w C e B M z t y k g s) : BaseRow w C e B M z z :=
  v.spec.base.toBaseRow
lemma Atlas.entry (v : Atlas w C e B M z t y k g s) (a : ℕ) : roll z s a k = roll z s t k := by
  have := v.route.size
  rw [roll_eq (i := k) (by omega),roll_eq (i := k) (by omega)]
lemma Atlas.test (v : Atlas w C e B M z t y k g s) (stop : n ≤ 3 * k)
    (change : b ≠ roll z s t k) (agree : ∀ i, i < n → x i = roll z s b i)
    (d : Test x n q r) :
    (n = 3 ∧ q = 2 ∧ r = 1 ∧ roll z s b 0 = roll z s b 2) ∨
      (q = k ∧ 3 * k ≤ n + r) := by
  have hit : Test (roll z s b) n q r := by
    refine ⟨d.tag,d.long,d.fits,?_⟩
    intro i l hi
    rw [← agree i (by omega),← agree (i + q) hi]
    exact d.copies _ l hi
  exact hit.window (v.route.spelling stop (by rwa [v.entry b]))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem atlas (v : TopCase w C e B M z) : ∃ t y k g s, Atlas w C e B M z t y k g s := by
  classical
  obtain ⟨t,y,p⟩ := h.special v
  have next (a : ℕ) (r : Reg (weight e) z a) :
      ∃ b, (Reg (weight e) z b ∨ b = t) ∧ OMA.CurlingWords.Pair (weight e) z b ∧
      Key w C e B z a b := by
    obtain ⟨b,l,pair,key⟩ := h.regKey v.toBaseRow r
    exact ⟨b,⟨p.only b l pair,pair,key⟩⟩
  choose! g hg using next
  have route : Route (Reg (weight e) z) g t y z := by
    refine ⟨p.jump.lt,p.jump.target,fun l => p.jump.irr.2 l.2,fun _ l => l.1.2,
      fun i r => (hg i r).1,?_⟩
    intro a b l r eq
    have key := (hg a l).2.2
    rw [eq] at key
    exact h.keyLeft key (hg b r).2.2
  obtain ⟨k,s,walk⟩ := route.track
  exact ⟨t,y,k,g,s,p,walk,fun a r => (hg a r).2⟩
lemma readRoll (v : Atlas w C e B M z t y k g s)
    (u : Chosen w C e B x a n) (seen : Often (weight e) x (n + 1))
    (loc : LocalOnly w C e B (a + n)) (lo : 2 ≤ n) (lead : n = 2 → b ≠ y)
    (agree : ∀ i, i < n → x i = roll z s b i) : x n = roll z s b n := by
  have d := v.route.readStep b (n - 2) (fun eq => lead (by omega))
  dsimp only at d
  rw [show n - 2 + 1 = n - 1 by omega,show n - 2 + 2 = n by omega,
    ← agree (n - 2) (by omega),← agree (n - 1) (by omega)] at d
  rcases d with ⟨diff,reg,eq⟩|⟨one,two,eq,_⟩|⟨fit,one,two,r,eq⟩
  · exact (h.localReg v.spec.base u loc diff reg).trans eq.symm
  · have diff : x (n - 2) ≠ x (n - 1) := by
      rw [one,two]
      exact (v.spec.jump.lt.trans v.route.low).ne'
    exact (h.localJump v.spec.jump u seen (by omega) loc diff two).trans eq.symm
  rw [show n - 2 - 1 = n - 3 by omega,← agree (n - 3) (by omega)] at r eq
  exact (h.keyRight (h.localDouble v.row u loc (by omega) one two) (v.keys _ r).2).trans eq.symm
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p u f : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n q r t y z : ℕ}
lemma Atlas.prior (v : Atlas w C e B M z t y k g s) (b : ℕ) :
    roll z s b (2 * k - 1) = z := by
  have := v.route.size
  rw [show 2 * k - 1 = k - 1 + k by omega,v.route.repeats _ _ (by omega)]
  exact (v.route.lastPair _).1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma topPart (v : BaseRow w C e B M z z)
    (d : F3Trace.Window w C e (a + n) j p u f B q 1) (long : 2 ≤ q)
    (g' : Chosen w C e B x a n) :
    x (n - q) ≠ z ∧ x (n - q + 1) ≠ z := by
  have := g'.fit _ _ _ _ _ _ d
  have left := (h.higher d).trans_le (v.top _)
  have right := (h.after d long).trans_le (v.top _)
  rw [show a + n - q = a + (n - q) by omega,g'.text _ (by omega)] at left
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,g'.text _ (by omega)] at right
  exact ⟨left.ne,right.ne⟩
lemma topWindow (v : Atlas w C e B M z t y k g s)
    (g' : Chosen w C e B x a n) (change : b ≠ roll z s t k)
    (agree : ∀ i, i < n → x i = roll z s b i) (stop : n ≤ 3 * k)
    (d : F3Trace.Window w C e (a + n) j p u f B q r) (long : 2 ≤ q) :
    n = 3 * k ∧ q = k ∧ (r = 1 → roll z s t k ≠ z) := by
  have := v.route.size
  rcases v.test stop change agree (h.chosenTest g' d long) with
    ⟨rfl,rfl,rfl,_⟩|⟨period,low⟩
  · exact False.elim ((h.topPart v.row d long g').2
      ((agree 2 (by decide)).trans (v.route.introWord b).2))
  subst q
  have bit := d.small
  have eq : n = 3 * k := by
    by_contra ne
    have one : r = 1 := by omega
    subst r
    have bad := (h.topPart v.row d long g').1
    rw [agree _ (by omega),show n - k = 2 * k - 1 by omega] at bad
    exact bad (v.prior b)
  refine ⟨eq,rfl,?_⟩
  intro one
  subst r
  have bad := (h.topPart v.row d long g').1
  rw [agree _ (by omega),show n - k = k + k by omega,v.route.repeats b k (by omega),
    v.entry b] at bad
  exact bad
theorem followTurns (v : Atlas w C e B M z t y k g s)
    (seed : Often (weight e) (roll z s b) i) (change : b ≠ roll z s t k)
    (lo : 2 ≤ i) (hi : i ≤ 3 * k) (lead : i = 2 → b ≠ y) :
    Often (weight e) (roll z s b) (3 * k) := by
  obtain ⟨x,word,start,least⟩ := seed.walk h.finite (price w C e B) hi
  apply word.change
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < i
    · exact start _ small
    have before (l : ℕ) (lt : l < n) : x l = roll z s b l := ih l lt (lt.trans hn)
    obtain ⟨a,_,g'⟩ := h.chooseWord (word.shortenWord (k := n + 1) hn) (least n (by omega) hn) 0
    have loc : LocalOnly w C e B (a + n) := by
      intro j p u f q r d
      have := d.pos
      by_contra ne
      exact hn.ne (h.topWindow v g' change before hn.le d (by omega)).1
    exact h.readRoll v g' (word.shortenWord hn) loc (by omega) (fun t => lead (by omega)) before
lemma orderedTurns (v : Atlas w C e B M z t y k g s)
    (o : Often (weight e) (roll z s b) (3 * k)) : b < roll z s t k := by
  obtain ⟨i,_,eq⟩ := o 0
  have pos := v.route.path.pos
  have lt := h.ordered i k pos (by
    intro l low hi
    rw [eq _ (by omega),show i + k + l = i + (l + k) by omega,eq _ (by omega),
      v.route.repeats b l low])
  have start : weight e i = b := eq 0 (by omega)
  rw [start,eq _ (by omega),v.entry b] at lt
  exact lt
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n t y z : ℕ}
lemma seedTwo (v : Atlas w C e B M z t y k g s)
    (p : OMA.CurlingWords.Pair (weight e) b y) : Often (weight e) (roll z s b) 2 := by
  apply (twoOften p).change
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rfl
  exact (v.route.introWord _).1.symm
lemma seedThree (v : Atlas w C e B M z t y k g s)
    (p : Triple (weight e) y y z) : Often (weight e) (roll z s y) 3 := by
  apply (threeOften p).change
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rfl
  · exact (v.route.introWord _).1.symm
  exact (v.route.introWord _).2.symm
lemma Atlas.seam (v : Atlas w C e B M z t y k g s) (last : roll z s t k = z) :
    roll z s t (3 * k - 2) ≠ z ∧ roll z s t (3 * k - 1) = z ∧
      roll z s t (3 * k) = z ∧ roll z s t (2 * k) = z := by
  have := v.route.size
  have d := v.route.readStep t (3 * k - 2) (by omega)
  dsimp only at d
  have two : roll z s t (2 * k) = z := by
    rw [show 2 * k = k + k by omega,v.route.repeats _ _ (by omega),last]
  have three : roll z s t (3 * k) = z := by
    rw [show 3 * k = 2 * k + k by omega,v.route.repeats _ _ (by omega),two]
  have before : roll z s t (3 * k - 1) = z := by
    rw [show 3 * k - 1 = 2 * k - 1 + k by omega,v.route.repeats _ _ (by omega),v.prior]
  refine ⟨?_,before,three,two⟩
  rw [show 3 * k - 2 + 1 = 3 * k - 1 by omega,show 3 * k - 2 + 2 = 3 * k by omega,
    before,three] at d
  rcases d with ⟨diff,_⟩|⟨_,_,bad,_⟩|⟨_,_,_,r,hit⟩
  · exact diff
  · exact False.elim (v.route.low.ne' bad)
  rcases v.route.toRoute.out _ r with reg|eq
  · exact False.elim (reg.1.2.ne' hit)
  have := v.spec.jump.irr.1.2
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma mustBreak (v : Atlas w C e B M z t y k g s) (last : roll z s t k = z)
    (u : Chosen w C e B x a (3 * k)) (agree : ∀ i, i < 3 * k → x i = roll z s t i) :
    weight e (a + 3 * k) ≠ z := by
  intro high
  have text (i : ℕ) (le : i ≤ 3 * k) : weight e (a + i) = roll z s t i := by
    rcases le.eq_or_lt with rfl|lt
    · exact high.trans (v.seam last).2.2.1.symm
    exact (u.text _ le).trans (agree _ lt)
  apply h.cube_free (a + 1) k v.route.path.pos
  intro i hi
  rw [show a + 1 + i = a + (1 + i) by omega,show a + (1 + i) + k = a + (1 + i + k) by omega,
    text _ (by omega),text _ (by omega),v.route.repeats _ _ (by omega)]
theorem seamMixed (v : Atlas w C e B M z t y k g s) : roll z s t k = t ∧
    OMA.CurlingWords.Pair (weight e) z t := by
  rcases (v.route.lastPair t).2 with last|⟨eq,b,reg,hit⟩
  · exfalso
    have sz := v.route.size
    have diff : t ≠ roll z s t k := by rw [last]; exact v.spec.jump.irr.1.2.ne
    have full := h.followTurns v (seedTwo v v.spec.jump.choice.seen)
      diff le_rfl (by omega) (fun _ => v.spec.jump.lt.ne)
    obtain ⟨x,o,agree,least⟩ := full.extend h.finite (price w C e B)
    obtain ⟨a,_,u⟩ := h.chooseWord o least 0
    have high := h.mustBreak v last u agree
    have key : Key w C e B z t (x (3 * k)) := by
      refine ⟨a + 3 * k,⟨high,v.row.sample,u.offers,?_,h.preferredFork v.row.toPreferred high⟩,
        u.text _ le_rfl⟩
      intro j p l f q r d
      obtain ⟨prev,top,_,cmp⟩ := v.seam last
      have long : 2 ≤ q := by
        have := d.pos
        by_contra ne
        have one : q = 1 := by omega
        subst q
        rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
        · have bad := (h.localFull u d).2.1
          rw [agree _ (by omega),agree _ (by omega),top] at bad
          exact prev bad
        have bad := (h.localPart u d).2.1
        rw [agree _ (by omega),top,← u.text _ le_rfl] at bad
        exact bad.not_ge (v.row.top _)
      obtain ⟨_,eq,no⟩ := h.topWindow v u diff agree le_rfl d long
      subst q
      have bit := d.small
      have noOne : r ≠ 1 := fun eq => no eq last
      rw [show a + 3 * k - k = a + (2 * k) by omega,show a + 3 * k - 3 * k = a + 0 by omega,
        u.text (2 * k) (by omega),agree _ (by omega),u.text 0 (by omega),agree 0 (by omega)]
      exact ⟨by omega,cmp,rfl⟩
    exact v.spec.base.deny ⟨t,y,_,1,v.spec.jump.pay.clip,key⟩
  exact ⟨eq,hit ▸ (v.keys b reg).1⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t y z : ℕ}
lemma BaseRow.triple (v : BaseRow w C e B M z m) (i : ℕ) :
    Triple (weight e) (weight e i) (weight e (i + 1)) (weight e (i + 2)) :=
  Often.triple (v.short i (by decide : 3 ≤ 4)) (i := 0) (by decide)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma fromAbove (v : BaseRow w C e B M z m) (p : Present (weight e) y) (low : y < m) :
    ∃ b, y ≤ b ∧ OMA.CurlingWords.Pair (weight e) b y := by
  obtain ⟨j,hit⟩ := v.maxSeen
  obtain ⟨i,_,hi⟩ := p 0
  obtain ⟨a,l,eq⟩ := h.afterLarge (n := 0) (v.short i (by decide)) (by intros; omega)
    (Or.inr ⟨j,show weight e i < weight e j by omega⟩)
  have right : weight e (a + 1) = y := (eq 0 le_rfl).trans hi
  exact ⟨_,hi.ge.trans l,by rw [← right]; exact v.pair _⟩
lemma beforeDouble (v : BaseRow w C e B M z m)
    (p : OMA.CurlingWords.Pair (weight e) y y) :
    ∃ b, b < y ∧ Triple (weight e) b y y := by
  obtain ⟨i,l,h1,h2⟩ := p 1
  have first : weight e (i - 1 + 1) = y := by rwa [show i - 1 + 1 = i by omega]
  have last : weight e (i - 1 + 2) = y := by rwa [show i - 1 + 2 = i + 1 by omega]
  have lt := h.ordered (i - 1) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega]
    exact first.trans last.symm)
  have tr := v.triple (i - 1)
  rw [first,last] at tr
  exact ⟨_,lt_of_lt_of_eq lt first,tr⟩
lemma needsTop (v : BaseRow w C e B M z m) (p : OMA.CurlingWords.Pair (weight e) y m)
    (lo : y < m) (ban : ¬ OMA.CurlingWords.Pair (weight e) m y)
    (len : 1 ≤ n) (short : n ≤ 3) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) (diff : weight e (i + (n - 1)) ≠ y) :
    ∃ a, weight e a = m ∧ ∀ r, r ≤ n → weight e (a + 1 + r) = weight e (i + r) := by
  obtain ⟨j,_,l,r⟩ := p 0
  have small : Skipped (weight e) m j 1 := by
    refine ⟨fun k hk => ?_,r.ge,?_⟩
    · rw [show k = 0 by omega,Nat.add_zero,l]
      exact lo
    intro a ha eq
    have yes := v.pair a
    rw [le_antisymm (v.top a) ha,show weight e (a + 1) = y from (eq 0 (by decide)).trans l] at yes
    exact ban yes
  by_contra bad
  have big : Skipped (weight e) m i n :=
    ⟨first,last.ge,fun a ha eq => bad ⟨a,le_antisymm (v.top a) ha,eq⟩⟩
  obtain ⟨u,hit⟩ := v.maxSeen
  rw [← hit] at big small
  have same := h.chain big small (v.short _ (by omega)) (v.short _ (by decide)) len 0 (by decide)
  exact diff (same.trans l)
lemma mixedBan (v : Atlas w C e B M z t y k g s)
    (p : OMA.CurlingWords.Pair (weight e) b y) (high : t < b) : b = y := by
  have := v.route.size
  have eq := (h.seamMixed v).1
  by_contra ne
  have o := h.followTurns v (seedTwo v p) (by omega) le_rfl (by omega) (fun _ => ne)
  have := h.orderedTurns v o
  omega
lemma mixedTop (v : Atlas w C e B M z t y k g s) :
    ¬ OMA.CurlingWords.Pair (weight e) z y :=
  fun p => v.route.low.ne' (h.mixedBan v p v.spec.jump.irr.1.2)
lemma mixedEnd (v : Atlas w C e B M z t y k g s) : ¬ Triple (weight e) y y z := by
  intro p
  have := v.route.size
  have := v.route.lt
  have eq := (h.seamMixed v).1
  have o := h.followTurns v (seedThree v p) (by omega) (by decide) (by omega) (by omega)
  have := h.orderedTurns v o
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b c i k m n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma onlyRise (v : Atlas w C e B M z t y k g s)
    (p : OMA.CurlingWords.Pair (weight e) a b) (lt : a < b) (low : b < z) : b = y := by
  by_contra ne
  obtain ⟨i,_,i0,i1,i2⟩ := h.increasingPair v.row.toPreferred p lt 0
  have small (r : ℕ) (hr : r < 2) : weight e (i + r) < z := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i0 (lt.trans low)
    exact lt_of_eq_of_lt i1 low
  obtain ⟨j,j0,copy⟩ := h.needsTop v.row v.spec.jump.target.2 v.route.low
    (h.mixedTop v) (by decide) (by decide) small i2 (by
      change weight e (i + 1) ≠ y
      omega)
  have j1 : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have j2 : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := v.row.triple j
  rw [j0,j1,j2] at tr
  have other := (h.jumpPair v.row v.spec.jump (h.seamMixed v).2 v.spec.jump.irr.1.2.ne').1
  exact ne (h.riseEqual v.row tr other lt v.route.lt low v.route.low).2
lemma allButOne (v : Atlas w C e B M z t y k g s) (l : Low (weight e) z a) :
    Reg (weight e) z a ∨ a = t := by
  by_cases yes : OMA.CurlingWords.Pair (weight e) a z
  · exact Or.inl ⟨l,yes⟩
  obtain ⟨b,j⟩ := h.jumpTo v.row (t := a) ⟨l,yes⟩
  have eq := h.onlyRise v j.choice.seen j.lt j.target.1.2
  subst b
  exact Or.inr (h.first_unique j.pay v.spec.jump.pay v.route.low)
lemma lowFirst (v : Atlas w C e B M z t y k g s) (l : Low (weight e) z a) : t ≤ a := by
  rcases h.allButOne v l with reg|eq
  · obtain ⟨b,low,_,key⟩ := h.regKey v.row reg
    exact h.first_key v.spec.jump.pay v.route.low key low.2
  exact eq.ge
lemma mixedStart (v : Atlas w C e B M z t y k g s) : Triple (weight e) t y y := by
  obtain ⟨b,lt,p⟩ := h.fromAbove v.row v.spec.jump.target.1.1 v.route.low
  have eq := h.mixedBan v p (v.route.lt.trans_le lt)
  subst b
  obtain ⟨a,small,tr⟩ := h.beforeDouble v.row p
  have pair := (threeOften tr).pair (i := 0) (by decide)
  change OMA.CurlingWords.Pair (weight e) a y at pair
  have le := h.lowFirst v (a := a) ⟨(threeOften tr).present (i := 0) (by decide),
    small.trans v.route.low⟩
  rcases le.eq_or_lt with same|gt
  · rwa [same]
  exact False.elim (small.ne (h.mixedBan v pair gt))
lemma pickTriple (p : Triple (weight e) a b c) :
    ∃ x i, Often (weight e) x 4 ∧ x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ Chosen w C e B x i 3 := by
  obtain ⟨x,o,g,least⟩ := (threeOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),g 2 (by decide),v⟩
lemma threeLocal (u : Chosen w C e B x a 3) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (a + 3) := by
  intro j p l f q r d
  have := d.pos
  have := u.fit _ _ _ _ _ _ d
  have := d.small
  by_contra diff
  have eq : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest u d (by decide)).copies 0 (by omega) (by decide))
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma mixedRegular (v : Atlas w C e B M z t y k g s) :
    ∃ b, Triple (weight e) y y b ∧ b ≠ y ∧ Reg (weight e) z b := by
  obtain ⟨x,i,o,l,m,r,u⟩ := h.pickTriple (h.mixedStart v)
  have tr := o.triple (i := 1) (by decide)
  change Triple _ (x 1) (x 2) (x 3) at tr
  rw [m,r] at tr
  have ne : x 3 ≠ z := by
    intro eq
    rw [eq] at tr
    exact h.mixedEnd v tr
  have diff : x 3 ≠ y := by
    obtain ⟨a,_,one,two,three⟩ := tr 0
    exact fun eq => h.noThree _ one two (three.trans eq)
  have low : Low (weight e) z (x 3) := by
    have top := v.row.top (i + 3)
    rw [u.text _ le_rfl] at top
    exact ⟨o.present (by decide),lt_of_le_of_ne top ne⟩
  refine ⟨_,tr,diff,?_⟩
  rcases h.allButOne v low with reg|eq
  · exact reg
  have := v.route.lt
  have loc := h.threeLocal u (by omega)
  obtain ⟨_,_,_,_,q,_,d⟩ := h.windowAt v.row.toPreferred u ne
  have one := loc _ _ _ _ _ _ d
  subst q
  have lt := h.forkPrice d.fork
  rw [show i + 3 - 1 = i + 2 by omega,u.text _ (by decide),u.text _ le_rfl,r,eq] at lt
  exact False.elim (lt.not_ge (h.payRise v.spec.jump.pay).2.le)
theorem noMixed (v : Atlas w C e B M z t y k g s) : False := by
  obtain ⟨b,tr,diff,reg⟩ := h.mixedRegular v
  obtain ⟨x,i,_,l,m,r,u⟩ := h.pickTriple tr
  have loc := h.threeLocal u (by omega)
  have last := h.localReg v.spec.base u loc (by change x 1 ≠ x 2; omega)
    (Or.inl (show Reg (weight e) z (x 2) by rwa [r]))
  have i0 : weight e i = y := (u.text 0 (by decide)).trans l
  have i1 : weight e (i + 1) = y := (u.text 1 (by decide)).trans m
  have i2 : weight e (i + 2) = b := (u.text 2 (by decide)).trans r
  have i3 := (u.text 3 le_rfl).trans last
  have small (j : ℕ) (lt : j < 3) : weight e (i + j) < z := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i0 v.route.low
    · exact lt_of_eq_of_lt i1 v.route.low
    exact lt_of_eq_of_lt i2 reg.1.2
  obtain ⟨a,top,copy⟩ := h.needsTop (i := i) (n := 3) v.row v.spec.jump.target.2
    v.route.low (h.mixedTop v) (by decide) le_rfl small i3 (by
      change weight e (i + 2) ≠ y
      omega)
  have pair := v.row.pair a
  rw [top,show weight e (a + 1) = y from (copy 0 (by decide)).trans i0] at pair
  exact h.mixedTop v pair
theorem topJoint (v : BaseRow w C e B M z z) : Joint w C e B z := by
  by_contra bad
  obtain ⟨_,_,_,_,_,d⟩ := h.atlas (z := z) (M := M) ⟨v,bad⟩
  exact h.noMixed d
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {a b i k n q q' r t u x y z : ℕ}
def slotIndex (n q r : ℕ) := if r = 0 then n - 3 * q else second n q
def Slot (e : ℕ → ℤ) (n q r k t a : ℕ) :=
  r = k ∧ weight e (n - q) = t ∧ weight e (slotIndex n q r) = a
def Via (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :=
  ∃ p s f q, F3Trace.Window w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a
structure SelectAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop where
  hit : ∃ j, Via w C e B k t a n j
  unique : ∀ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    price w C e B t ≤ price w C e B (weight e i) → Via w C e B k t a n j
def Selection (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :=
  ∃ n, SelectAt w C e B k t a n ∧ weight e n = y
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectOffset (d : F3Trace.Window w C e n j p s f B q k)
    (d' : F3Trace.Window w C e i j' p' s' f' B q' k)
    (cmp : weight e (n - q) = weight e (i - q'))
    (aux : weight e (slotIndex n q k) = weight e (slotIndex i q' k)) : s = s' := by
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := d.fits
    have := d'.fits
    have src : weight e (n - 3 * q) = weight e (i - 3 * q') := aux
    have eq := h.unique (h.completeLess d) (h.completeLess d') src
      (d.completeFrom h.layout.actual h.good rfl (by omega))
      (d'.completeFrom h.layout.actual h.good rfl (by omega))
    have gap := ((h.literal _ _).mpr cmp).1
    omega
  exact h.clipSame d d' cmp aux
lemma sameOffer (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (l : Via w C e B k t a n j) (r' : Via w C e B k t a i j') : False := by
  obtain ⟨_,s,_,q,g,c1,b1⟩ := l
  obtain ⟨_,s',_,q',g',c2,b2⟩ := r'
  have cmp := c1.trans c2.symm
  have eq := h.selectOffset g g' cmp (b1.trans b2.symm)
  have fork := h.moveFork g'.fork (x := i) (y := n - q) rfl cmp.symm
  rw [← eq] at fork
  rcases g.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (g.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma viaPrice (d : Via w C e B k t a n j) :
    price w C e B t < price w C e B (weight e n) := by
  obtain ⟨_,_,_,_,g,rfl,_⟩ := d
  exact h.forkPrice g.fork
lemma selectPrice (p : Selection w C e B k t a y) :
    price w C e B t < price w C e B y := by
  obtain ⟨_,d,rfl⟩ := p
  exact h.viaPrice (Classical.choose_spec d.hit)
lemma cheapestVia (p : Selection w C e B k t a y) (d : Via w C e B k t a n j) :
    price w C e B y ≤ price w C e B (weight e n) := by
  obtain ⟨i,g,rfl⟩ := p
  by_contra! lt
  obtain ⟨l,fork⟩ := h.priceFork lt
  exact h.sameOffer fork (g.unique _ _ fork (h.viaPrice d).le) d
lemma selected (p : Selection w C e B k t a y) (r' : Selection w C e B k t a x) :
    y = x := by
  obtain ⟨i,g,rfl⟩ := p
  obtain ⟨n,d,rfl⟩ := r'
  obtain ⟨_,v⟩ := g.hit
  obtain ⟨_,u'⟩ := d.hit
  exact h.priceEq (le_antisymm (h.cheapestVia ⟨i,g,rfl⟩ u') (h.cheapestVia ⟨n,d,rfl⟩ v))
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i k n q r t u v y z : ℕ}
lemma via_of_slot (d : F3Trace.Window w C e n j p s f B q r)
    (g : Slot e n q r k t a) : Via w C e B k t a n j := by
  obtain ⟨rfl,cmp,src⟩ := g
  exact ⟨p,s,f,q,d,cmp,src⟩
lemma Chosen.oneSlot (g : Chosen w C e B x i n) (pos : 0 < n) (last : x (n - 1) = t) :
    Slot e (i + n) 1 1 1 t t := by
  have cmp : weight e (i + n - 1) = t := by
    rw [show i + n - 1 = i + (n - 1) by omega,g.text _ (by omega),last]
  exact ⟨rfl,cmp,by simpa [slotIndex,second] using cmp⟩
lemma Selection.present (d : Selection w C e B k t a y) : ∃ i, weight e i = y := by
  obtain ⟨i,_,eq⟩ := d
  exact ⟨i,eq⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma bySlot (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k t a) : Selection w C e B k t a (x n) := by
  obtain ⟨j,_,_,_,_,_,d⟩ := h.windowAt row g ne
  refine ⟨i + n,⟨⟨j,via_of_slot d (only _ _ _ _ _ _ d)⟩,?_⟩,g.text _ le_rfl⟩
  intro l j fork _
  obtain ⟨_,_,_,_,_,u'⟩ := g.offers l j fork
  exact via_of_slot u' (only _ _ _ _ _ _ u')
lemma priceMin (row : Preferred w C e z) (i : ℕ) :
    price w C e B z ≤ price w C e B (weight e i) := by
  by_contra! lt
  obtain ⟨u,hit⟩ := row.sample
  rw [← hit] at lt
  obtain ⟨j,fork⟩ := h.priceFork lt
  exact row.least _ _ _ fork hit
lemma byOther (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (base : Selection w C e B k z a y)
    (options : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k z a ∨ Slot e (i + n) q r c y b) :
    x n = y ∨ Selection w C e B c y b (x n) := by
  obtain ⟨l,d,eq⟩ := base
  subst y
  have le : price w C e B (weight e l) ≤ price w C e B (weight e (i + n)) := by
    obtain ⟨_,_,_,_,_,_,pay⟩ := h.windowAt row g ne
    rcases options _ _ _ _ _ _ pay with left|right
    · exact h.cheapestVia ⟨l,d,rfl⟩ (via_of_slot pay left)
    exact (h.viaPrice (via_of_slot pay right)).le
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl ((g.text _ le_rfl).symm.trans (h.priceEq eq).symm)
  have aux (u : ℕ) (j : ℤ)
      (fork : ForkAt w C (e (i + n)) (e (i + n + 1)) (e u) (e (u + 1)) j)
      (high : price w C e B (weight e l) ≤ price w C e B (weight e u)) :
      Via w C e B c (weight e l) b (i + n) j := by
    obtain ⟨p,s,f,q,r,pay⟩ := g.offers _ _ fork
    rcases options _ _ _ _ _ _ pay with left|right
    · obtain ⟨j',via⟩ := d.hit
      have paid := via_of_slot pay left
      obtain ⟨_,_,_,q',d1,cmp1,src1⟩ := paid
      obtain ⟨_,_,_,q'',d2,cmp2,src2⟩ := via
      have offset := h.selectOffset d1 d2 (cmp1.trans cmp2.symm) (src1.trans src2.symm)
      have ref := h.moveFork d2.fork (x := l) (y := i + n - q') rfl (cmp2.trans cmp1.symm)
      rw [← offset] at ref
      have late := d1.pay.shift
      have lt' : price w C e B (weight e u) < price w C e B (weight e l) := by
        apply h.forkPrice (j := j)
        refine ⟨h.step _,h.step _,fork.nn,by have := ref.bound; omega,fork.before,?_,?_,fork.low⟩
        · intro a lo hi
          exact (ref.common _ lo (hi.trans_le late)).trans
            ((d1.fork.common _ lo (hi.trans_le late)).symm.trans (fork.common _ lo hi))
        rcases late.eq_or_lt with hit|strict
        · rw [hit]
          exact ref.high
        exact (ref.common _ fork.nn strict).trans
          ((d1.fork.common _ fork.nn strict).symm.trans fork.high)
      exact False.elim (lt'.not_ge high)
    exact via_of_slot pay right
  obtain ⟨j',fork⟩ := h.priceFork lt
  exact Or.inr ⟨i + n,⟨⟨j',aux l j' fork le_rfl⟩,aux⟩,g.text _ le_rfl⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingComb F3Trace
variable {w : Line} {A C : Marker} {a b c d B M L : ℤ} {e : ℕ → ℤ} {R S : Row}
lemma literal_code : literalStep w a b = literalStep w c d ↔ SameReturn w a b c d := by
  refine ⟨literal_eq,?_⟩
  rintro ⟨len,cp⟩
  unfold literalStep
  apply Prod.ext len
  funext i
  dsimp only
  rw [← len]
  split
  · exact cp i (by omega) (by omega)
  rfl
lemma from_first (g : BestPair w A C) (hit : A.ends w a) :
    ∃ f, f 0 = a ∧ Coding w A f (fun i => literalStep w (f i) (f (i+1))) := by
  choose r hr using fun t => g.oftenA.next t
  let f : ℕ → ℤ := Nat.rec a (fun _ t => r t)
  have next (i : ℕ) : NextEnd w A (f i) (f (i+1)) := hr _
  refine ⟨f,rfl,⟨?_⟩,g.left,fun _ _ => literal_code⟩
  intro i
  refine ⟨next i,?_⟩
  cases i with
  | zero => exact hit
  | succ i => exact (next i).hit
lemma spell (g : BestPair w A C) (v : LiveSpan w A C (e 0) b)
    (r : Trace w A e) (i : ℕ) (lt : i < depth w A (e 0) b-1) :
    selfList w A C (depth w A (e 0) b) i = literalStep w (e i) (e (i+1)) := by
  have aux (j : ℕ) (hj : j < depth w A (e 0) b) :
      LiveSpan w A C (e j) b ∧ depth w A (e j) b = depth w A (e 0) b-j := by
    induction j with
    | zero => exact ⟨v,rfl⟩
    | succ j ih =>
      obtain ⟨s,dep⟩ := ih (by omega)
      obtain ⟨x,q⟩ := split_depth g.toLivePair.flip s (by omega)
      have eq := q.next.unique (r.step j).toNextEnd
      subst x
      exact ⟨q.piece,by have := depth_step q; omega⟩
  obtain ⟨p,dep⟩ := aux i (by omega)
  have q : Slice w A C (e i) (e (i+1)) b :=
    ⟨p,(r.step i).toNextEnd,(aux (i+1) (by omega)).1.1.later⟩
  have eq := self_step g q
  unfold selfList at eq ⊢
  rwa [Nat.sub_zero,dep] at eq
theorem free_list (g : BestPair w A C) (v : LiveSpan w A C a b)
    (act : Actual w B M) (start : B ≤ a) :
    NoCube (selfList w A C (depth w A a b)) (depth w A a b-1) := by
  obtain ⟨f,rfl,r⟩ := from_first g v.1.fromA
  intro i q pos le cp
  apply r.noCube act start i q pos
  intro j hi
  exact (spell g v r.toTrace (i+j) (by omega)).symm.trans
    ((cp _ (by omega) (by omega)).trans (spell g v r.toTrace (i+j+q) (by omega)))
lemma Stream.free (h : Stream w A C R S B M L e) (i : ℕ) :
    NoCube (selfList w A C (countOf w A C S (weight e i))) (countOf w A C S (weight e i)-1) := by
  rw [h.count_val]
  exact free_list h.layout.best.toBestPair (h.visit i) h.layout.actual
    ((h.good.trans (h.inc.monotone (Nat.zero_le i))).trans
      (h.layout.firstA (h.step i).start (h.late i)).later.le)
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingComb
variable {w : Line} {A C : Marker} {a b c d r t x y j : ℤ}
  {B M L : ℤ} {e : ℕ → ℤ} {R S : Row} {i n : ℕ}
lemma join_block (p : Block w w a c (r-a)) (eq : r-a = t-c)
    (q : Block w w r t (x-r)) : Block w w a c (x-a) := by
  intro k l h
  by_cases lt : k < r-a
  · exact p k l lt
  have z := q (a+k-r) (by omega) (by omega)
  rwa [show r+(a+k-r) = a+k by omega,show t+(a+k-r) = c+k by omega] at z
lemma direct_literal (g : BestPair w A C) (p : Direct w A C a b) (q : Direct w A C c d) :
    literalStep w a b = literalStep w c d := by
  have eq := p.unique g q
  have cp := g.chain p.span q.span eq.le
  have := g.left.pos
  apply literal_code.mpr
  refine ⟨eq,?_⟩
  intro k lo hi
  have h := cp (a+k-b) (by omega) (by omega)
  rwa [show b+(a+k-b) = a+k by omega,show d+(a+k-b) = c+k by omega] at h
theorem read_back {a c : ℤ} (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (lt : depth w A a b < depth w A c d)
    (cp : ∀ i, i < depth w A a b-1 →
      selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i) :
    ∃ x y t, Direct w A C x b ∧ Slice w A C y t d ∧ a ≤ x ∧ x-a = y-c ∧
      Block w w a c (x-a) ∧ selfList w A C (depth w A c d) (depth w A a b-1) =
        literalStep w y t := by
  by_cases long : 2 ≤ depth w A a b
  · obtain ⟨r,p⟩ := split_depth g.toLivePair.flip u long
    obtain ⟨s,q⟩ := split_depth g.toLivePair.flip v (long.trans lt.le)
    have step := cp 0 (by omega)
    rw [self_step g p,self_step g q] at step
    obtain ⟨le,pre⟩ := literal_eq step
    have dep := depth_step p
    have dep' := depth_step q
    have nxt : ∀ i, i < depth w A r b-1 →
        selfList w A C (depth w A r b) i = selfList w A C (depth w A s d) i := by
      intro i hi
      rw [← self_next p,← self_next q]
      exact cp _ (by omega)
    obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ := read_back g p.piece q.piece (by omega) nxt
    have := p.next.later
    refine ⟨x,y,t,f,z,by omega,by omega,join_block pre le both,?_⟩
    rwa [show depth w A a b-1 = depth w A r b-1+1 by omega,self_next q]
  have := depth_pos u
  obtain ⟨t,p⟩ := split_depth g.toLivePair.flip v (by omega)
  refine ⟨a,c,t,⟨⟨u.1,?_⟩,u.2⟩,p,le_rfl,by omega,fun k l h => by omega,?_⟩
  · intro i lo hi hit
    obtain ⟨r,first⟩ := g.oftenA.next a
    have q : Slice w A C a r b := ⟨u,first,(first.first _ lo hit).trans_lt hi⟩
    have := depth_step q
    have := depth_pos q.piece
    omega
  rw [show depth w A a b-1 = 0 by omega,self_step g p]
termination_by depth w A a b
decreasing_by omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma back_edge (lt : weight e i < weight e n)
    (per : HasStep (selfList w A C (countOf w A C S (weight e n)))
      (countOf w A C S (weight e n)-1)
      (countOf w A C S (weight e n)-countOf w A C S (weight e i))) :
    ∃ x y t, LastOn w A C S e i x ∧ Direct w A C x (e (i+1)) ∧
      Slice w A C y t (e (n+1)) ∧ x-e i = y-e n ∧
      Block w w (e i) (e n) (x-e i) ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1) =
        literalStep w y t := by
  have small := (h.count_lt i n).mpr lt
  have pre : ∀ k, k < countOf w A C S (weight e i)-1 →
      selfList w A C (countOf w A C S (weight e i)) k =
        selfList w A C (countOf w A C S (weight e n)) k := by
    intro k l
    exact (self_shift small.le k).trans (per k (by omega)).symm
  rw [h.count_val,h.count_val] at small pre ⊢
  obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ :=
    read_back h.layout.best.toBestPair (h.visit i) (h.visit n) small pre
  have start := h.layout.firstText (h.step i).start (h.step n).start (h.late i) (h.late n)
  refine ⟨x,y,t,⟨lo,f.later,f.fromA,?_⟩,f,z,by omega,?_,finalEq⟩
  · intro a l hit
    exact le_of_not_gt fun r => f.empty _ l r hit
  exact join_block (r:=e i+S.span) (t:=e n+S.span)
    (by rwa [add_sub_cancel_left]) (by omega) both
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j l r : ℤ}
  {e : ℕ → ℤ} {R S : Row} {i n a b : ℕ} {X Y : ℤ × Line}
def StepDiff (X Y : ℤ × Line) (l r : ℤ) : Prop :=
  ∃ j, 0 ≤ j ∧ j < X.1 ∧ j < Y.1 ∧ X.2 j = l ∧ Y.2 j = r ∧
    ∀ u, 0 ≤ u → u < j → X.2 u = Y.2 u
lemma StepDiff.opposite (x : StepDiff X Y 2 3) (y : StepDiff X Y 3 2) : False := by
  obtain ⟨j,nn,_,_,a,b,p⟩ := x
  obtain ⟨k,mm,_,_,c,d,q⟩ := y
  rcases lt_trichotomy j k with u|u|u
  · have := q j nn u
    omega
  · subst k
    omega
  have := p k mm u
  omega
lemma literal_diff {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = l) (high : w (c+j) = r) (pre : Block w w a c j) :
    StepDiff (literalStep w a b) (literalStep w c d) l r := by
  unfold literalStep StepDiff
  dsimp only
  refine ⟨j,nn,by omega,by omega,?_,?_,?_⟩
  · rwa [ite_eq_left (by omega)]
  · rwa [ite_eq_left (by omega)]
  intro u hu eu
  rw [ite_eq_left (by omega),ite_eq_left (by omega),pre _ hu eu]
def InitialList (w : Line) (A C : Marker) (S : Row) (a b : ℕ) : Prop :=
  HasStep (selfList w A C (countOf w A C S b))
    (countOf w A C S b-1) (countOf w A C S b-countOf w A C S a)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_end (lt : weight e i < weight e n) (per : InitialList w A C S (weight e i) (weight e n))
    (nn : 0 ≤ j) (stop : e i+j < e (i+1)) (common : Block w w (e i) (e n) j)
    (lo : w (e i+j) = l) (hi : w (e n+j) = r) (ne : l ≠ r) :
    ∃ x, Direct w A C x (e (i+1)) ∧ x ≤ e i+j ∧
      StepDiff (literalStep w x (e (i+1)))
        (selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1)) l r := by
  obtain ⟨x,y,t,u,d,q,eq,cp,step⟩ := h.back_edge lt per
  have before : x ≤ e i+j := by
    by_contra! bad
    have := cp j nn (by omega)
    exact ne (lo.symm.trans (this.trans hi))
  have past : e n+j < t := by
    by_contra! bad
    have len := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := u.start
    have := q.next.later
    have back := q.next.hit.copy common.tail.flip (by omega) bad
    have := u.last _ (by omega) back
    omega
  refine ⟨x,d,before,?_⟩
  rw [step]
  refine literal_diff (j:=e i+j-x) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rwa [show x+(e i+j-x) = e i+j by omega]
  · rwa [show y+(e i+j-x) = e n+j by omega]
  intro k kl kr
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := u.start
  have lit := common (x-e i+k) (by omega) (by omega)
  rwa [show e i+(x-e i+k) = x+k by omega,show e n+(x-e i+k) = y+k by omega] at lit
lemma terminal_initial (lt : weight e i < weight e n) (fork : ForkAt w C
    (e n) (e (n+1)) (e i) (e (i+1)) j) (late : e (i+1)-C.len ≤ e i+j) :
    InitialList w A C S (weight e i) (weight e n) := by
  obtain ⟨x,t⟩ := h.last_on i
  have cp := (h.read_edge t fork.common.flip fork.bound fork.before (h.last_before t late) lt).1
  have := (h.count_lt _ _).mpr lt
  intro k l
  exact (cp k (by omega)).symm.trans (self_shift this.le k)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingComb OMA.CurlingRotation
variable {w : Line} {A C : Marker} {B M L j p s f : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n q u v a z m y : ℕ}
def TwoSelf (w : Line) (A C : Marker) (S : Row) (m : ℕ) : Prop :=
  ∃ X Y, ∀ i, i < countOf w A C S m-1 →
    selfList w A C (countOf w A C S m) i = X ∨ selfList w A C (countOf w A C S m) i = Y
structure RiseAt (w : Line) (A C : Marker) (S : Row) (z m : ℕ) : Prop where
  pos : 0 < countOf w A C S z
  lt : countOf w A C S z < countOf w A C S m
  per : InitialList w A C S z m
  sign : ∃ x b, Direct w A C x b ∧
    StepDiff (literalStep w x b)
      (selfList w A C (countOf w A C S m) (countOf w A C S z-1)) 2 3
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma rise_at (lt : weight e i < weight e n)
    (g : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (late : e (i+1)-C.len ≤ e i+j) :
    RiseAt w A C S (weight e i) (weight e n) := by
  have per := h.terminal_initial lt g late
  obtain ⟨x,d,_,l⟩ := h.split_end lt per g.nn g.before g.common.flip g.low g.high (by decide)
  exact ⟨h.count_pos i,(h.count_lt _ _).mpr lt,per,x,_,d,l⟩
lemma rise_partial (d : F3Trace.Window w C e n j p s f B q 1) :
    RiseAt w A C S (weight e (n-q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact h.rise_at (h.higher d) d.fork (by omega)
lemma rise_pay (d : FirstPay w C e B z z m) : RiseAt w A C S z m := by
  obtain ⟨_,_,_,_,_,v,rfl,rfl,_⟩ := d.pay
  exact h.rise_partial v
lemma rise_different (r : RiseAt w A C S z (weight e v)) (lt : weight e n < weight e v)
    (fork : ForkAt w C (e n) (e (n+1)) (e v) (e (v+1)) j)
    (per : InitialList w A C S (weight e n) (weight e v)) :
    selfList w A C (countOf w A C S (weight e v)) (countOf w A C S (weight e n)-1) ≠
      selfList w A C (countOf w A C S (weight e v)) (countOf w A C S z-1) := by
  intro same
  obtain ⟨x,b,d,up⟩ := r.sign
  obtain ⟨t,l,_,down⟩ := h.split_end lt per fork.nn fork.bound fork.common fork.high
    fork.low (by decide)
  rw [same,direct_literal h.layout.best.toBestPair l d] at down
  exact up.opposite down
theorem full_rise (r : RiseAt w A C S z m) (d : SplitAt w C e m a n u v j)
    (lt : weight e n < m) :
    countOf w A C S z < countOf w A C S a ∨
    (countOf w A C S z = countOf w A C S a ∧ countOf w A C S z+2 ≤ countOf w A C S m ∧
      TwoSelf w A C S m) := by
  rw [← d.base] at r lt ⊢
  have sm := (h.count_lt _ _).mpr lt
  have inc := r.lt
  have nz := r.pos
  have pos := h.count_pos n
  have eq := d.base
  obtain ⟨short,ag⟩ := h.key_agree d
  rw [← eq] at short ag
  by_cases more : countOf w A C S z < countOf w A C S a
  · exact Or.inl more
  let top := countOf w A C S (weight e v)
  let stride := top-countOf w A C S (weight e n)
  let k := top-countOf w A C S a-2
  let c := selfList w A C top
  have cp : Agree c stride k := fun i l => (ag i l).trans (self_shift sm.le i)
  have reject : HasStep c (top-1) stride → c (top-1-stride) ≠ c (top-1-(top-countOf w A C S z)) := by
    intro per
    rw [show top-1-stride = countOf w A C S (weight e n)-1 by unfold stride top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d.fork per
  by_contra bad
  apply complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=stride) (by unfold stride top; omega) (by unfold stride top; omega)
    cp (by unfold stride k top; omega) (by unfold k top; omega) reject
  intro edge X Y
  by_contra! no
  apply bad
  unfold k top at edge
  exact Or.inr ⟨by omega,by omega,X,Y,fun i h' => or_iff_not_imp_left.mpr (no i h')⟩
theorem payment_rise (r : RiseAt w A C S z m) (sample : ∃ i, weight e i = z)
    (d : F3Trace.Window w C e n j p s f B q 0)
    (atM : weight e (n-q) = m) (lt : weight e n < m) :
    z < weight e (n-3*q) ∨ (z = weight e (n-3*q) ∧
      countOf w A C S z+2 ≤ countOf w A C S m ∧ TwoSelf w A C S m) := by
  obtain ⟨i,rfl⟩ := sample
  have t : SplitAt w C e m (weight e (n-3*q)) n (n-3*q) (n-q) s :=
    ⟨d.fork,rfl,atM,h.completeLess d,
      d.completeFrom h.layout.actual h.good rfl (by have := d.fits; omega)⟩
  have res := h.full_rise r t lt
  rwa [h.count_lt,h.count_eq] at res
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open F3Trace
variable {w : Line} {A C : Marker} {B M L j k : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n a b z m y v : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_price (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (q : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) k) (l : j < k) :
    price w C e B (weight e b) < price w C e B (weight e a) := by
  apply h.forkPrice (j:=j)
  exact ⟨p.left,q.left,p.nn,p.bound,by have := q.bound; omega,
    fun t lt hi => (p.common _ lt hi).trans (q.common _ lt (hi.trans l)).symm,
    p.high,(q.common _ p.nn l).trans p.low⟩
lemma in_last (d : FirstPay w C e B z z v)
    (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (tag : weight e i = z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    e (i+1) < e i + j + C.len := by
  obtain ⟨n,_,_,s,_,win,cmp,rfl,_⟩ := d.pay
  have base := cmp.trans tag.symm
  have f := h.moveFork win.fork (x:=n) (y:=i) rfl base
  have order := le_of_not_gt fun lt => le.not_gt (h.split_price p f lt)
  have := ((h.literal _ _).mpr base).1
  have := win.next
  have := win.back
  have := (win.clip.resolve_left (by omega)).2
  omega
lemma price_above (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (ne : weight e a ≠ z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    z < weight e a ∧ RiseAt w A C S z (weight e a) := by
  obtain ⟨i,j,tag,f⟩ := h.againstPreferred g ne
  have last := h.in_last d f tag le
  have lt := h.clippedHigher f last
  rw [← tag]
  exact ⟨lt,h.rise_at lt f (by omega)⟩
theorem cheaper_high (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (low : weight e a < z) :
    price w C e B v < price w C e B (weight e a) := by
  by_contra! bad
  exact low.not_ge (h.price_above g d low.ne bad).1.le
theorem make_final (g : BaseRow w C e B M z m) (d : FirstPay w C e B z z m)
    (top : ∀ i, z < weight e i → weight e i = m) : FinalPair w C e B M z m := by
  refine ⟨g,top,?_⟩
  intro a b j f mx
  have lt := h.forkPrice f
  rw [mx] at lt
  have tag : weight e b = z := by
    by_contra ne
    have := top _ (h.price_above g.toPreferred d ne lt.le).1
    rw [this] at lt
    exact lt_irrefl _ lt
  exact ⟨tag,h.in_last d f tag (by rw [mx])⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n p t v y z : ℕ}
structure FirstRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop where
  row : BaseRow w C e B M z m
  pay : FirstPay w C e B z z v
  pick : Selection w C e B 1 z z v
  lt : z < v
  le : v ≤ m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordOrder (o : Often (weight e) x n) (i p : ℕ) (pos : 0 < p) (fit : i + 3 * p ≤ n)
    (eq : ∀ r, 0 < r → r < 2 * p → x (i + r) = x (i + p + r)) : x i < x (i + p) := by
  obtain ⟨a,_,g⟩ := o 0
  have lt := h.ordered (a + i) p pos (by
    intro r l hi
    rw [Nat.add_assoc a i r,Nat.add_assoc a i p,Nat.add_assoc a (i + p) r,
      g _ (by omega),g _ (by omega)]
    exact eq _ l hi)
  rwa [Nat.add_assoc a i p,g i (by omega),g _ (by omega)] at lt
lemma wordDouble (g : Chosen w C e B x i n) (len : 2 ≤ n)
    (high : x (n - 1) ≤ x (n - 2)) : x n ≠ x (n - 1) := by
  intro eq
  have lt := h.ordered (i + (n - 2)) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega,show i + (n - 2) + 1 = i + (n - 1) by omega,
      show i + (n - 1) + 1 = i + n by omega,g.text _ (by omega),g.text _ le_rfl,eq])
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,g.text _ (by omega),
    g.text _ (by omega)] at lt
  omega
lemma highBase (row : Preferred w C e z) (l : Present (weight e) a) (gt : z < a) :
    OMA.CurlingWords.Pair (weight e) a z := by
  obtain ⟨b,d,rfl|other⟩ := h.firstFollower row l
  · exact d.seen
  exact False.elim (gt.not_ge (h.first_le other).1)
lemma localBase (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (diff : x (n - 2) ≠ x (n - 1))
    (gt : z < x (n - 1)) : x n = z := by
  by_contra ne
  have pay := h.fromOne row g ne (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  exact gt.not_ge (h.first_le pay).1
lemma localUp (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) :
    FirstPay w C e B z z (x n) ∧ Selection w C e B 1 z z (x n) := by
  have ne : x n ≠ z := by rw [← last]; exact h.wordDouble g len (by omega)
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (i + n) j p s f B q r) : q = 1 ∧ r = 1 :=
    h.onlyClip g loc (by omega) d
  have pay := h.fromOne row g ne only
  rw [last] at pay
  refine ⟨pay,h.bySlot row g ne ?_⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := only j p s f q r d
  exact g.oneSlot (by omega) last
theorem firstRise (row : BaseRow w C e B M z m) (lt : z < m) :
    ∃ v, FirstRise w C e B M z v m := by
  obtain ⟨x,i,_,l,r,g⟩ := h.pickPair (h.highBase row.toPreferred row.maximum lt)
  obtain ⟨pay,sel⟩ := h.localUp row.toPreferred g g.twoLocal le_rfl
    (show z < x 0 by omega) r
  exact ⟨x 2,row,pay,sel,(h.first_le pay).2.1,le_of_eq_of_le (g.text _ le_rfl).symm (row.top _)⟩
lemma nextUp (d : FirstRise w C e B M z v m) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) : x n = v :=
  h.selected (h.localUp d.row.toPreferred g loc len gt last).2 d.pick
theorem highTriple (d : FirstRise w C e B M z v m) (l : Present (weight e) a)
    (gt : z < a) : Triple (weight e) a z v := by
  obtain ⟨x,i,o,left,right,g⟩ := h.pickPair (h.highBase d.row.toPreferred l gt)
  have end_ := h.nextUp d g g.twoLocal le_rfl (show z < x 0 by omega) right
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [left,right,end_] at tr
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j m n r t u v z : ℕ}
structure Interior (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends FirstRise w C e B M z v m where
  below : v < m
lemma NewEnd.copy (p : NewEnd D i n) (hi : D i ≤ D j)
    (same : ∀ r, r ≤ n → D (j + 1 + r) = D (i + 1 + r))
    (seen : Seen D j (n + 2)) : NewEnd D j n := by
  have := p.pos
  refine ⟨p.pos,?_,?_,?_,seen⟩
  · rw [same n le_rfl]
    exact p.high.trans_le hi
  · intro r l
    rw [same r l.le,same n le_rfl]
    exact p.diff r l
  have prior := same (n - 1) (by omega)
  rw [show j + 1 + (n - 1) = j + n by omega,show i + 1 + (n - 1) = i + n by omega] at prior
  rw [prior,same n le_rfl]
  exact p.rise
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma liftFresh (row : BaseRow w C e B M z m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    ∃ j, NewEnd (weight e) j n ∧ weight e j = m ∧
      ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + 1 + r) := by
  obtain ⟨u,hit⟩ := row.maxSeen
  have go (N : ℕ) := h.raiseNew p (u := u) (by rwa [hit]) N
  obtain ⟨j,_,le,same⟩ := go 0
  have eq := le_antisymm (row.top j) (hit.ge.trans le)
  refine ⟨j,p.copy ((row.top i).trans eq.ge) same ?_,eq,same⟩
  intro N
  obtain ⟨a,l,ha,d⟩ := go N
  refine ⟨a,l,?_⟩
  intro r hr
  cases r with
  | zero => exact (le_antisymm (row.top a) (hit.ge.trans ha)).trans eq.symm
  | succ r =>
    change weight e (a + (r + 1)) = weight e (j + (r + 1))
    rw [show a + (r + 1) = a + 1 + r by omega,show j + (r + 1) = j + 1 + r by omega,
      d _ (by omega),same _ (by omega)]
lemma prefixRise (d : Interior w C e B M z v m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    weight e (i + 1) = z ∧ weight e (i + 2) = v := by
  obtain ⟨j,q,top,copy⟩ := h.liftFresh d.row p low
  have := d.lt
  have := d.below
  have := p.pos
  obtain ⟨a,_,a0,a1,a2⟩ := h.highTriple d.toFirstRise d.row.maximum (by omega) 0
  have s : NewEnd (weight e) a 1 :=
    ⟨by decide,show weight e (a + 2) < weight e a by omega,
      fun r l => by rw [show r = 0 by omega]; exact ne_of_lt (show weight e (a + 1) < weight e (a + 2) by omega),
      show weight e (a + 1) < weight e (a + 2) by omega,d.row.short _ (by decide)⟩
  have left (r : ℕ) (l : r ≤ n) : weight e (j + 1 + r) < weight e a := by
    rw [copy r l,a0]
    exact low r l
  have right (r : ℕ) (l : r ≤ 1) : weight e (a + 1 + r) < weight e j := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a1 (by omega)
    exact lt_of_eq_of_lt a2 (by omega)
  have eq := h.sameNew q s left right
  exact ⟨(copy 0 (by omega)).symm.trans ((eq 0 (by omega) (by decide)).trans a1),
    (copy 1 (by omega)).symm.trans ((eq 1 (by omega) le_rfl).trans a2)⟩
lemma onlyValley (d : Interior w C e B M z v m)
    (p : Triple (weight e) a b c) (lo : b < c) (hi : c < a) : b = z ∧ c = v := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  have := d.row.top i
  have path : Ascent (weight e) i 1 := by
    refine ⟨by decide,show weight e (i + 2) < weight e i by omega,?_,d.row.short _ (by decide)⟩
    intro r l
    rw [show r = 0 by omega]
    change weight e (i + 1) < weight e (i + 2)
    omega
  have low (r : ℕ) (l : r ≤ 1) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  have := h.prefixRise d path.newEnd low
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma abovePair (row : Preferred w C e z)
    (p : OMA.CurlingWords.Pair (weight e) a b) (diff : a ≠ b) (high : z < b) :
    Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ := h.localBase row g g.twoLocal (show x 0 ≠ x 1 by omega)
    (show z < x 1 by omega)
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma aboveFour (d : FirstRise w C e B M z v m) (p : OMA.CurlingWords.Pair (weight e) a b)
    (diff : a ≠ b) (high : z < b) (lead : a ≠ z) : Four (weight e) a b z v := by
  obtain ⟨x,i,o,l,r,u,g⟩ := h.pickTriple (h.abovePair d.row.toPreferred p diff high)
  have loc := h.threeLocal g (by omega)
  have last := h.nextUp d g loc (by decide) (show z < x 1 by omega) u
  intro N
  obtain ⟨j,k,eq⟩ := o N
  exact ⟨j,k,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,
    (eq 2 (by decide)).trans u,(eq 3 (by decide)).trans last⟩
theorem descent (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) a b) (high : v < a) (lo : z < b) (lt : b < a) :
    b = v := by
  by_contra ne
  have := d.lt
  obtain ⟨i,_,i0,i1,i2,i3⟩ := h.aboveFour d.toFirstRise p lt.ne' lo (by omega) 0
  have := d.row.top i
  have path : NewEnd (weight e) i 2 := by
    refine ⟨by decide,show weight e (i + 3) < weight e i by omega,?_,
      show weight e (i + 2) < weight e (i + 3) by omega,d.row.short _ le_rfl⟩
    intro r l
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · change weight e (i + 1) ≠ weight e (i + 3)
      omega
    change weight e (i + 2) ≠ weight e (i + 3)
    omega
  have low (r : ℕ) (l : r ≤ 2) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    · exact lt_of_eq_of_lt i2 (by omega)
    exact lt_of_eq_of_lt i3 (by omega)
  have := (h.prefixRise d path low).1
  omega
lemma lowFollowing (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) a b) (high : z < a) (lo : b < z) :
    ∃ y, Triple (weight e) a b y ∧ a ≤ y ∧ FirstPay w C e B z b y := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have ne : x 2 ≠ z := by
    intro eq
    rw [eq] at tr
    exact lo.ne (h.onlyValley d tr lo high).1
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [r] at pay
  refine ⟨_,tr,?_,pay⟩
  by_contra! small
  exact lo.ne (h.onlyValley d tr (h.first_le pay).2.1 small).1
lemma topFromLow (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) m b) (lo : b < z) :
    Triple (weight e) m b m ∧ FirstPay w C e B z b m := by
  obtain ⟨y,tr,le,pay⟩ := h.lowFollowing d p (d.lt.trans d.below) lo
  obtain ⟨i,_,_,_,eq⟩ := tr 0
  have same := le_antisymm (eq.ge.trans (d.row.top _)) le
  rw [same] at tr pay
  exact ⟨tr,pay⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i j k m n r t u v y z : ℕ}
def gapDepth (B M : ℤ) := (cutoff B M).toNat + 8
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem flipUnique (p : FirstPay w C e B z a y) (q : FirstPay w C e B z b y)
    (l : a < z) (r : b < z) (hi : z < y) : a = b := by
  have eq := OMA.CurlingRotation.ForkList.unique (h.clip_flip p.clip l hi) (h.clip_flip q.clip r hi)
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := q.pay
  exact (h.count_eq _ _).mp eq
theorem uniqueLow (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) m a) (q : OMA.CurlingWords.Pair (weight e) m b)
    (l : a < z) (r : b < z) : a = b :=
  h.flipUnique (h.topFromLow d p l).2 (h.topFromLow d q r).2 l r (d.lt.trans d.below)
lemma headTwo (d : Interior w C e B M z v m)
    (p : Triple (weight e) m a b) (q : OMA.CurlingWords.Pair (weight e) m b)
    (l : a < m) (r : b < m) : (a = z ∨ a = v) ∧ a ≠ b := by
  have pair : OMA.CurlingWords.Pair (weight e) m a := (threeOften p).pair (i := 0) (by decide)
  have diff : a ≠ b := by
    obtain ⟨i,_,i0,i1,i2⟩ := p 0
    intro same
    have lt := h.ordered i 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact i1.trans (same.trans i2.symm))
    omega
  refine ⟨?_,diff⟩
  rcases lt_trichotomy a z with low|yes|high
  · rcases lt_or_gt_of_ne diff with up|down
    · exact Or.inl (h.onlyValley d p up r).1
    exact False.elim (diff (h.uniqueLow d pair q low (down.trans low)))
  · exact Or.inl yes
  exact Or.inr (h.descent d pair d.below high l)
lemma afterLong (d : Interior w C e B M z v m)
    (seen : Seen (weight e) i (n + 1)) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) (k : ℕ) (len : k + 2 ≤ n)
    (big : (cutoff B M).toNat < n - k + 1) :
    Triple (weight e) m (weight e (i + k)) (weight e (i + (k + 1))) := by
  have short : Seen (weight e) (i + k) (n - k + 1) := by
    apply (Often.shift seen (i := k) (k := n - k + 1) (by omega)).change
    intro r _
    exact congrArg (weight e) (Nat.add_assoc i k r).symm
  have end_ : weight e (i + k + (n - k)) = m := by
    rwa [show i + k + (n - k) = i + n by omega]
  have low (r : ℕ) (l : r < n - k) :
      weight e (i + k + r) < weight e (i + k + (n - k)) := by
    rw [end_,Nat.add_assoc]
    exact first _ (by omega)
  obtain ⟨j,hi,copy⟩ := h.afterLarge short low (Or.inl big)
  have mx := le_antisymm (d.row.top _) (end_.ge.trans hi)
  have left : weight e (j + 1) = weight e (i + k) := copy 0 (by omega)
  have right : weight e (j + 2) = weight e (i + (k + 1)) :=
    (copy 1 (by omega)).trans (congrArg (weight e) (Nat.add_assoc _ _ _))
  have tr := d.row.triple j
  rwa [mx,left,right] at tr
theorem gapBound (d : Interior w C e B M z v m)
    (seen : Seen (weight e) i (n + 1)) (first : ∀ r, r < n → weight e (i + r) < m)
    (last : weight e (i + n) = m) : n < gapDepth B M := by
  unfold gapDepth
  by_contra! big
  have tr (k : ℕ) (le : k ≤ 6) := h.afterLong d seen first last k (by omega) (by omega)
  have step (k : ℕ) (le : k ≤ 5) :=
    h.headTwo d (tr k (by omega))
      ((threeOften (tr (k + 1) (by omega))).pair (i := 0) (by decide))
      (first k (by omega)) (first (k + 1) (by omega))
  apply h.cube_free i 2 (by decide)
  intro k l
  have := step k (by omega)
  have d1 := step (k + 1) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega] at d1
  have := step (k + 2) (by omega)
  rw [Nat.add_assoc i k 2]
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
def reach (B M : ℤ) := 16 * gapDepth B M + 128
theorem Layout.longReady (h : Layout w A C R S B M L) :
    ∃ e z m, Stream w A C R S B M L e ∧ BaseRow w C e B M z m ∧
      Settled (weight e) (reach B M) := by
  obtain ⟨e,u⟩ := h.stream
  obtain ⟨e',g,steady⟩ := u.settle (reach B M)
  obtain ⟨z,pref⟩ := g.preferred
  obtain ⟨m,seen,top⟩ := g.topLabel
  exact ⟨e',z,m,g,⟨pref,seen,top,fun i => steady.short i (by unfold reach gapDepth; omega)⟩,steady⟩
structure Spaced (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Interior w C e B M z v m where
  fixed : Settled (weight e) (reach B M)
  near : ∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m
lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩
theorem Stream.spaced (h : Stream w A C R S B M L e) (d : Interior w C e B M z v m)
    (fixed : Settled (weight e) (reach B M)) : Spaced w C e B M z v m := by
  refine ⟨d,fixed,?_⟩
  intro i
  obtain ⟨a,l,hit⟩ := d.row.maximum i
  have ex : ∃ n, weight e (i + n) = m := ⟨a - i,by rwa [show i + (a - i) = a by omega]⟩
  obtain ⟨n,last,first⟩ := leastIndex _ ex
  refine ⟨n,?_,last⟩
  by_contra! big
  let k := gapDepth B M
  let j := i + (n - k)
  have nk : k ≤ n := big
  have end_ : weight e (j + k) = m := by
    rwa [show j + k = i + n by unfold j k; omega]
  have low (r : ℕ) (l : r < k) : weight e (j + r) < m := by
    apply lt_of_le_of_ne (d.row.top _)
    rw [show j + r = i + (n - k + r) by unfold j; omega]
    exact first _ (by omega)
  exact (lt_irrefl k) (h.gapBound d (fixed.short j (by unfold reach k; omega)) low end_)
namespace Spaced
variable (d : Spaced w C e B M z v m)
include d
lemma seen (i : ℕ) (len : n ≤ 16 * gapDepth B M + 128) : Seen (weight e) i n :=
  d.fixed.short i len
lemma firstAfter (p : ℕ → Prop) (hit : p m) (i : ℕ) :
    ∃ n, n < gapDepth B M ∧ p (weight e (i + n)) ∧ ∀ r, r < n → ¬ p (weight e (i + r)) := by
  obtain ⟨k,l,top⟩ := d.near i
  obtain ⟨n,yes,no⟩ := leastIndex (fun j => p (weight e (i + j))) ⟨k,by rwa [top]⟩
  have le : n ≤ k := le_of_not_gt fun lt => no k lt (by rwa [top])
  exact ⟨n,by omega,yes,no⟩
lemma before (p : ℕ → Prop) (hit : p m) (late : gapDepth B M ≤ i) :
    ∃ j n, j + 1 + n = i ∧ n < gapDepth B M ∧ p (weight e j) ∧
      ∀ r, r < n → ¬ p (weight e (j + 1 + r)) := by
  obtain ⟨k,l,top⟩ := d.near (i - gapDepth B M)
  let t := gapDepth B M - k - 1
  have yes : p (weight e (i - (t + 1))) := by
    rwa [show i - (t + 1) = i - gapDepth B M + k by unfold t; omega,top]
  obtain ⟨n,ok,no⟩ := leastIndex (fun r => p (weight e (i - (r + 1)))) ⟨t,yes⟩
  have le : n ≤ t := le_of_not_gt fun lt => no t lt yes
  have size : n < gapDepth B M := by unfold t at le; omega
  refine ⟨i - (n + 1),n,by omega,size,ok,?_⟩
  intro r lt
  rw [show i - (n + 1) + 1 + r = i - (n - 1 - r + 1) by omega]
  exact no _ (by omega)
end Spaced
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k m n r t u v y z : ℕ}
structure Crossing (D : ℕ → ℕ) (v m b i n : ℕ) : Prop where
  path : Ascent D i n
  high : D i = m
  last : D (i + 1 + n) = b
  low : ∀ r, r < n → D (i + 1 + r) ≤ v
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma noLowerHigh (d : Spaced w C e B M z v m)
    (l : v < weight e i) (pos : 0 < n) (fit : n < gapDepth B M) (end_ : weight e (i + n) < m)
    (small : ∀ r, r < n → weight e (i + r) < weight e (i + n)) : False := by
  obtain ⟨u,hit⟩ := d.row.maxSeen
  obtain ⟨j,hi,copy⟩ := h.afterLarge (d.seen i (by omega)) small (Or.inr ⟨u,by rwa [hit]⟩)
  have first : weight e (j + 1) = weight e i := copy 0 (by omega)
  have lt : weight e i < weight e j := (small 0 pos).trans_le hi
  have seen := d.row.pair j
  rw [first] at seen
  exact l.ne' (h.descent d.toInterior seen (l.trans lt) (d.lt.trans l) lt)
lemma crossing (d : Spaced w C e B M z v m)
    (p : Present (weight e) b) (l : v < b) (r : b < m) :
    ∃ i n, Crossing (weight e) v m b i n := by
  obtain ⟨a,late,eq⟩ := p (gapDepth B M)
  obtain ⟨i,k,len,room,top,rest⟩ := d.before (fun x => b < x) r late
  obtain ⟨n,last,no⟩ := leastIndex (fun n => weight e (i + 1 + n) = b) ⟨k,by rwa [len]⟩
  have le : n ≤ k := le_of_not_gt (fun lt => no k lt (by rwa [len]))
  have small (j : ℕ) (lt : j < n) : weight e (i + 1 + j) < b :=
    lt_of_le_of_ne (le_of_not_gt (rest j (by omega))) (no j lt)
  have pos : 0 < n := by
    by_contra! zero
    have first : weight e (i + 1) = b := by rwa [show n = 0 by omega,Nat.add_zero] at last
    have pair := d.row.pair i
    rw [first] at pair
    exact l.ne' (h.descent d.toInterior pair (l.trans top) (d.lt.trans l) top)
  have path : Ascent (weight e) i n :=
    ⟨pos,by rwa [last],by rw [last]; exact small,d.seen _ (by omega)⟩
  have low (j : ℕ) (lt : j < n) : weight e (i + 1 + j) ≤ v := by
    by_contra! high
    have toEnd : weight e (i + 1 + j + (n - j)) = b := by
      rwa [show i + 1 + j + (n - j) = i + 1 + n by omega]
    apply h.noLowerHigh d high (n := n - j) (by omega) (by omega) (by rwa [toEnd])
    intro u hu
    rw [toEnd,Nat.add_assoc (i + 1) j u]
    exact small _ (by omega)
  have high (j : ℕ) (lt : j ≤ n) : weight e (i + 1 + j) < m := by
    rcases lt.eq_or_lt with same|less
    · rwa [same,last]
    exact (small j less).trans r
  obtain ⟨u,v',mx,copy⟩ := h.liftFresh d.row path.newEnd high
  have same := (copy _ le_rfl).trans last
  have below (j : ℕ) (lt : j < n) : weight e (u + 1 + j) ≤ v :=
    le_of_eq_of_le (copy j lt.le) (low j lt)
  exact ⟨u,n,⟨pos,v'.high,fun j lt => lt_of_le_of_lt (below _ lt) (by rwa [same]),v'.seen⟩,
    mx,same,below⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open F1Rows
variable {w : Line} {A C E H : Marker} {R S : Row} {B M L N : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k n u t v z : ℕ}
structure Flag (D : ℕ → ℕ) (z v u : ℕ) : Prop where
  lt : z < v
  high : v < D u
  first : D (u + 1) = z
  last : D (u + 2) = v
  seen : Seen D u 3
structure SpanTo (D : ℕ → ℕ) (z v t i k : ℕ) : Prop where
  pos : 0 < k
  start : v < D i
  first : D (i + 1) = v
  low : ∀ r, r < k → D (i + 1 + r) ≤ v
  high : v < t
  last : D (i + 1 + k) = t
  left : D (i + 1 + k + 1) = z
  right : D (i + 1 + k + 2) = v
  seen : Seen D i (k + 2 + 2)
lemma Flag.ascent (p : Flag D z v u) : Ascent D u 1 := by
  refine ⟨by decide,lt_of_eq_of_lt p.last p.high,?_,p.seen⟩
  intro r l
  rw [show r = 0 by omega]
  change D (u + 1) < D (u + 2)
  rw [p.first,p.last]
  exact p.lt
lemma endingLate (h : LateWord w H) (live : E.recurs w) (le : H.len ≤ E.len)
    (final_ : H.ends w E.stop)
    (fits : ∀ t x, N ≤ t → E.ends w t → H.ends w x → x < t → x ≤ t - E.len) :
    OnlyAtEnd w H E N := by
  obtain ⟨K,hard⟩ := h.hard
  have last (t : ℤ) (p : E.ends w t) : H.ends w t := final_.transfer p le
  refine ⟨⟨live,h.pos.trans_le le,?_,max K N,?_⟩,last,fits⟩
  · have eq := final_ (-1) (by have := h.pos; omega) (by omega)
    rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
    exact eq.symm
  intro t l p d sq
  have hit := last t p
  have prior := hit.transfer sq.tail.flip (hard _ (by omega) hit d sq)
  have := sq.1
  have := fits t _ (by omega) p prior (by omega)
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanLive (p : Seen (weight e) i (n + 2)) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + (n + 2) = i + 1 + n + 1 by omega]
  omega
lemma flagBlock (p : Flag (weight e) z v u) (l : weight e (b + 1) = z)
    (r : weight e (b + 2) = v) :
    e (u + 3) - e (u + 1) = e (b + 3) - e (b + 1) ∧
      Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1)) := by
  have left := p.first.trans l.symm
  have right := p.last.trans r.symm
  have a1 := ((h.literal _ _).mpr left).1
  have a2 := ((h.literal _ _).mpr right).1
  change e (u + 2) - e (u + 1) = e (b + 2) - e (b + 1) at a1
  change e (u + 3) - e (u + 2) = e (b + 3) - e (b + 2) at a2
  refine ⟨by omega,?_⟩
  have pair := h.printedCopy (i := u + 1) (j := b + 1) (n := 2) (by
    intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact left
    exact right)
  change Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1) + C.len) at pair
  exact pair.sub (by have := h.layout.best.right.pos; omega)
lemma flagEnd (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v t i k)
    (le : weight e u ≤ t) :
    (crest A S e u 1).len ≤ (crest A S e i (k + 2)).len ∧
    (crest A S e u 1).ends w (crest A S e i (k + 2)).stop := by
  let b := i + 1 + k
  have hi : weight e u ≤ weight e b := le.trans d.last.ge
  have cp := (h.highIff u b).mpr hi
  have room := h.thresholdRoom (i := i + 1) (n := k) hi
  change e (u + 1) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 1)) - e (i + 1) + C.len at room
  rw [show i + 1 + (k + 1) = b + 1 by unfold b; omega] at room
  have left := h.crestSpan i (k + 2)
  change e (i + 1 + (k + 2) + 1) - e (i + 1) + C.len ≤ e (i + 1 + (k + 2) + 1) -
    (e i + S.span) + A.len at left
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega] at left
  obtain ⟨len,tail⟩ := h.flagBlock p (b := b) d.left d.right
  change e (u + 3) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 2) + 1) - (e i + S.span) +
    A.len ∧ Tail w w (e (u + 3)) (e (i + 1 + (k + 2) + 1)) (e (u + 3) - (e u + S.span) + A.len)
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega]
  refine ⟨by omega,?_⟩
  change Tail w w (e (u + 1)) (e (b + 1)) (e (u + 1) - (e u + S.span) + A.len) at cp
  intro j lo up
  by_cases right : e (u + 1) ≤ e (u + 3) + j
  · exact tail j (by omega) up
  have eq := cp (e (u + 3) - e (u + 1) + j) (by omega) (by omega)
  rwa [show e (u + 1) + (e (u + 3) - e (u + 1) + j) = e (u + 3) + j by omega,
    show e (b + 1) + (e (u + 3) - e (u + 1) + j) = e (b + 3) + j by omega] at eq
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {a b c i j k n r u v y z : ℕ}
def flagLimit (A : Marker) (S : Row) (e : ℕ → ℤ) (u i k : ℕ) :=
  e 1 + (crest A S e u 1).len + (crest A S e i (k + 2)).len
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma placedHigh (g : Placed w A S e i n a) (pos : 0 < a) :
    weight e i ≤ weight e (a - 1) := by
  rw [← h.highIff,show a - 1 + 1 = a by omega]
  exact g.start
lemma noEarlierFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (f : Placed w A S e u 1 b) (pb : 0 < b) (lt : b + 2 < a + (k + 2) + 1) :
    b + 2 < a := by
  have ha := d.start.trans_le (h.placedHigh g pa)
  have hb := p.high.trans_le (h.placedHigh f pb)
  have f0 : weight e b = z := (f.steps 0 (by decide)).trans p.first
  have f1 : weight e (b + 1) = v := (f.steps 1 le_rfl).trans p.last
  have g0 : weight e a = v := (g.steps 0 (by omega)).trans d.first
  have := p.lt
  by_contra! bad
  by_cases low : b < a
  · rcases show a - 1 = b ∨ a - 1 = b + 1 by omega with eq|eq
    · rw [eq] at ha
      omega
    rw [eq] at ha
    omega
  by_cases same : b = a
  · subst b
    omega
  have prior := g.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at prior
  have bound := d.low (b - 1 - a) (by omega)
  omega
theorem terminalFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (le : weight e u ≤ y) :
    OnlyAtEnd w (crest A S e u 1) (crest A S e i (k + 2)) (flagLimit A S e u i k) := by
  obtain ⟨room,last⟩ := h.flagEnd p d le
  have flag := h.crestLate p.ascent
  apply endingLate flag (h.spanLive d.seen) room last
  intro t x l cp f lt
  by_contra! bad
  unfold flagLimit at l
  have := flag.pos
  obtain ⟨a,pa,ea,left,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  change e (b + 2) = x at eb
  have early := h.noEarlierFlag p d g pa h' pb (h.inc.lt_iff_lt.mp (by omega))
  have before := h.inc early
  have : e (b+1+1) = e (b+2) := rfl
  have clean := (h.cleanThreshold i).2.2 _ _ g.start (h.step (b + 1)).hit before
  omega
lemma placedLow (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (q : SpanTo (weight e) z v c j n) (f : Placed w A S e j (n + 2) b)
    (end_ : a + (k + 2) + 1 = b + (n + 2) + 1) : a ≤ b := by
  by_contra! bad
  have hi := d.start.trans_le (h.placedHigh g pa)
  have eq := f.steps (a - 1 - b) (by omega)
  rw [show b + (a - 1 - b) = a - 1 by omega] at eq
  have := q.low (a - 1 - b) (by omega)
  omega
theorem sameSpan (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (q : SpanTo (weight e) z v c j n) (l : weight e u ≤ y) (r : weight e u ≤ c) :
    k = n ∧ y = c ∧ ∀ b, b < k → weight e (i + 1 + b) = weight e (j + 1 + b) := by
  obtain ⟨t,lt,rt,cp,f⟩ := OnlyAtEnd.join h.layout.best (h.terminalFlag p d l)
    (h.terminalFlag p q r) (h.crestRoom _ _)
  have := (h.crestLate p.ascent).pos
  unfold flagLimit at lt rt
  obtain ⟨a,pa,ea,_,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  have end_ := h.inc.injective (ea.trans eb.symm)
  have eq := le_antisymm (h.placedLow d g pa q h' end_) (h.placedLow q h' pb d g end_.symm)
  have size : k = n := by omega
  subst n
  subst b
  have same (r : ℕ) (hr : r ≤ k) :
      weight e (i + 1 + r) = weight e (j + 1 + r) :=
    (g.steps r (by omega)).symm.trans (h'.steps r (by omega))
  exact ⟨rfl,d.last.symm.trans ((same k le_rfl).trans q.last),fun b l => same b l.le⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i k m n q r u v z : ℕ}
structure Across (x : ℕ → ℕ) (v n : ℕ) : Prop where
  size : 2 ≤ n
  start : v < x 0
  first : x 1 = v
  low : ∀ r, 0 < r → r < n → x r ≤ v
  high : v < x n
lemma Across.copy (d : Across x v n) (eq : ∀ i, i < n + 1 → y i = x i) : Across y v n := by
  have := d.size
  exact ⟨d.size,by rw [eq 0 (by omega)]; exact d.start,(eq 1 (by omega)).trans d.first,
    fun i l r => le_of_eq_of_le (eq _ (by omega)) (d.low _ l r),
    by rw [eq n (by omega)]; exact d.high⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma shortGap (d : Interior w C e B M z v m)
    (g : Chosen w C e B x a 3) (mid : x 1 = v) (high : v < x 2)
    (pay : F3Trace.Window w C e (a + 3) j p s f B 2 1) : False := by
  have := pay.fits
  have hi := h.after pay (by decide)
  rw [show a + 3 - 2 + 1 = a + 2 by omega,show a + 3 + 1 - 3 * 2 = a - 2 by omega] at hi
  have prev := h.trail pay (i := a - 1) (by omega) (by omega)
  have cmp := h.trail pay (i := a) (by omega) (by omega)
  rw [show a - 1 + 2 = a + 1 by omega,g.text 1 (by decide),mid] at prev
  have tr := d.row.triple (a - 2)
  rw [show a - 2 + 1 = a - 1 by omega,show a - 2 + 2 = a by omega,prev,cmp] at tr
  have up : v < weight e (a + 2) := by rw [g.text 2 (by decide)]; exact high
  exact d.lt.ne' (h.onlyValley d tr up hi).1
lemma afterGap (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 1))
    (gap : Across x v n) : x (n + 1) = z := by
  have sz := gap.size
  have end_ := gap.high
  have prior := gap.low (n - 1) (by omega) (by omega)
  have := d.lt
  refine h.localBase d.row.toPreferred g ?_ (by
    rw [show n + 1 - 2 = n - 1 by omega,show n + 1 - 1 = n by omega]
    omega) (by rw [show n + 1 - 1 = n by omega]; omega)
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases tiny : n = 2
  · subst n
    have two : q = 2 := by omega
    have one : r = 1 := by omega
    subst q
    subst r
    exact h.shortGap d g gap.first gap.high pay
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
lemma afterGapZ (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 2))
    (gap : Across x v n) (last : x (n + 1) = z) : x (n + 2) = v := by
  have sz := gap.size
  have end_ := gap.high
  have := d.lt
  refine h.nextUp d.toFirstRise g ?_ (by omega) (by rw [show n + 2 - 2 = n by omega]; omega)
    (by rwa [show n + 2 - 1 = n + 1 by omega])
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases full : n = q
  · subst q
    have cp := test.copies 1 (by omega) (by omega)
    rw [gap.first,show 1 + n = n + 1 by omega,last] at cp
    omega
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
def GapSeen (D : ℕ → ℕ) (v t k : ℕ) :=
  ∃ x, Often D x (k + 1 + 1) ∧ Across x v (k + 1) ∧ x (k + 1) = t
lemma GapSeen.first (d : GapSeen D v t k) :
    ∃ a, v < a ∧ OMA.CurlingWords.Pair D a v := by
  obtain ⟨x,o,p,_⟩ := d
  have := p.size
  have pair := o.pair (i := 0) (by omega)
  change OMA.CurlingWords.Pair _ (x 0) (x 1) at pair
  rw [p.first] at pair
  exact ⟨_,p.start,pair⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma flagOf (d : FirstRise w C e B M z v m)
    (p : Present (weight e) t) (gt : v < t) :
    ∃ u, Flag (weight e) z v u ∧ weight e u = t := by
  obtain ⟨u,_,hit,l,r⟩ := h.highTriple d p (d.lt.trans gt) 0
  exact ⟨u,⟨d.lt,by omega,l,r,d.row.short _ (by decide)⟩,hit⟩
theorem spanOf (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    ∃ i, SpanTo (weight e) z v t i k := by
  obtain ⟨x,o,u,hit⟩ := p
  have := u.size
  obtain ⟨y,word,copy,least⟩ := o.walk h.finite (price w C e B) (k := k + 2 + 2) (by omega)
  have gap := u.copy copy
  obtain ⟨_,_,g⟩ := h.chooseWord (word.shortenWord (k := k + 1 + 1 + 1) (by omega))
    (least _ le_rfl (by omega)) 0
  have left := h.afterGap d g gap
  obtain ⟨_,_,g'⟩ := h.chooseWord word (least (k + 1 + 2) (by omega) (by omega)) 0
  have right := h.afterGapZ d g' gap left
  obtain ⟨i,_,text⟩ := word 0
  have last := (copy (k + 1) (by omega)).trans hit
  have start : v < weight e i := lt_of_lt_of_eq gap.start (text 0 (by omega)).symm
  refine ⟨i,by omega,start,(text 1 (by omega)).trans gap.first,?_,
    lt_of_lt_of_eq gap.high last,?_,?_,?_,word.change (fun r hr => (text r hr).symm)⟩
  · intro r l
    rw [show i + 1 + r = i + (r + 1) by omega,text _ (by omega)]
    exact gap.low _ (by omega) (by omega)
  · rw [show i + 1 + k = i + (k + 1) by omega,text _ (by omega),last]
  · rw [show i + 1 + k + 1 = i + (k + 1 + 1) by omega,text _ (by omega),left]
  rw [show i + 1 + k + 2 = i + (k + 1 + 2) by omega,text _ (by omega),right]
theorem commonGap (d : Interior w C e B M z v m)
    (p : GapSeen (weight e) v t k) (q : GapSeen (weight e) v y n) :
    k = n ∧ t = y := by
  obtain ⟨i,g⟩ := h.spanOf d p
  obtain ⟨j,f⟩ := h.spanOf d q
  have live : Present (weight e) (min t y) := by
    rcases le_total t y with l|r
    · rw [min_eq_left l,← g.last]
      exact d.row.present _
    rw [min_eq_right r,← f.last]
    exact d.row.present _
  obtain ⟨u,flag,eq⟩ := h.flagOf d.toFirstRise live (lt_min g.high f.high)
  obtain ⟨one,two,_⟩ := h.sameSpan flag g f (by rw [eq]; exact min_le_left _ _)
    (by rw [eq]; exact min_le_right _ _)
  exact ⟨one,two⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
lemma Chosen.bigSlot (g : Chosen w C e B x i n) (long : 2 ≤ q) (fit : q ≤ n)
    (cmp : x (n - q) = a) (next : x (n - q + 1) = b) :
    Slot e (i + n) q 1 1 a b := by
  refine ⟨rfl,?_,?_⟩
  · rw [show i + n - q = i + (n - q) by omega,g.text _ (by omega),cmp]
  have eq : slotIndex (i + n) q 1 = i + (n - q + 1) := by
    simp only [slotIndex,second,ite_eq_right (show q ≠ 1 by omega),ite_eq_right (by decide : 1 ≠ 0)]
    omega
  rw [eq,g.text _ (by omega),next]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectHigher (sel : Selection w C e B 1 a b t) : a < t := by
  obtain ⟨i,d,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,pay,rfl,_⟩ := d.hit
  exact h.higher pay
lemma fourLocal (g : Chosen w C e B x i 4) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (i + 4) := by
  intro _ _ _ _ q _ d
  have := d.pos
  have := d.small
  have := g.fit _ _ _ _ _ _ d
  by_contra bad
  have two : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest g d (by decide)).copies 0 (by omega) (by decide))
lemma fiveLong (g : Chosen w C e B x i 5) (ne : x 0 ≠ x 2) (diff : x 1 ≠ x 4)
    (d : F3Trace.Window w C e (i + 5) j p s f B q r) (long : 2 ≤ q) : q = 2 ∧ r = 1 := by
  have test := h.chosenTest g d long
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · refine ⟨rfl,?_⟩
    by_contra bad
    exact ne (test.copies 0 (by omega) (by decide))
  exact False.elim (diff (test.copies 1 (by omega) (by decide)))
theorem fiveUp (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a v z) (gt : z < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = v ∧ x 2 = z ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = v := c 1 (by decide)
  have h2 : x 2 = z := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide)
    (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨i,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    rw [← h4]
    exact h.wordDouble g (by decide) (show x 4 ≤ x 3 by omega)
  have diff : x 5 ≠ v := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,Or.resolve_left (h.byOther d.row.toPreferred g ne d.pick ?_) diff⟩
  intro j p s f q r pay
  by_cases one : q = 1
  · subst q
    rcases pay.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g pay).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) h4)
  have := pay.pos
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) pay (by omega)
  exact Or.inr (g.bigSlot (by decide) (by decide) h3 h4)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma forcedGap (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) a v) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) ∧ GapSeen (weight e) v (x 5) 4 := by
  obtain ⟨x,o,a0,a1,a2,a3,a4,sel⟩ := h.fiveUp d.toFirstRise
    (h.abovePair d.row.toPreferred p gt.ne' d.lt) (d.lt.trans gt)
  refine ⟨x,o,a3,a4,sel,x,o,⟨by decide,lt_of_lt_of_eq gt a0.symm,a1,?_,h.selectHigher sel⟩,rfl⟩
  intro r lo hi
  have := d.lt
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega with rfl|rfl|rfl|rfl
  all_goals omega
theorem gapFour (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    k = 4 ∧ Selection w C e B 1 v z t ∧ Triple (weight e) v z t := by
  obtain ⟨a,gt,pair⟩ := p.first
  obtain ⟨x,o,l,r,sel,q⟩ := h.forcedGap d pair gt
  obtain ⟨size,last⟩ := h.commonGap d p q
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [l,r] at tr
  rw [last]
  exact ⟨size,sel,tr⟩
lemma intoGap (d : Spaced w C e B M z v m) (first : weight e i = v)
    (low : ∀ r, r < k → weight e (i + r) ≤ v)
    (gt : v < weight e (i + k)) (lt : weight e (i + k) < m) :
    GapSeen (weight e) v (weight e (i + k)) k := by
  have pos : 0 < k := by
    by_contra! zero
    rw [show k = 0 by omega,Nat.add_zero,first] at gt
    omega
  obtain ⟨n,l,hit⟩ := d.near i
  have bound : k ≤ n := by
    by_contra! small
    have := low n small
    omega
  obtain ⟨u,top⟩ := d.row.maxSeen
  obtain ⟨j,high,copy⟩ := h.afterLarge (n := k) (d.seen i (by omega))
    (fun r hr => (low r hr).trans_lt gt) (Or.inr ⟨u,by rwa [top]⟩)
  refine ⟨fun r => weight e (j + r),d.seen j (by omega),⟨by omega,gt.trans_le high,(copy 0 (by omega)).trans first,
    ?_,?_⟩,?_⟩
  · intro r l r'
    rw [show j + r = j + 1 + (r - 1) by omega,copy _ (by omega)]
    exact low _ (by omega)
  · rwa [show j + (k + 1) = j + 1 + k by omega,copy k le_rfl]
  change weight e (j + (k + 1)) = weight e (i + k)
  rw [show j + (k + 1) = j + 1 + k by omega,copy k le_rfl]
theorem gapTop (d : Spaced w C e B M z v m) (p : GapSeen (weight e) v t k) : t = m := by
  obtain ⟨_,sel,tr⟩ := h.gapFour d.toInterior p
  obtain ⟨i,_,i0,i1,i2⟩ := tr 0
  have := d.row.top (i + 2)
  have := h.selectHigher sel
  by_contra ne
  have low (r : ℕ) (l : r < 2) : weight e (i + r) ≤ v := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact i0.le
    exact i1.le.trans d.lt.le
  have shorter := h.intoGap d i0 low (by omega) (by omega)
  have bad := (h.gapFour d.toInterior shorter).1
  omega
theorem noPenult (d : Spaced w C e B M z v m) (p : Present (weight e) t)
    (gt : v < t) (lt : t < m) : False := by
  obtain ⟨i,n,q⟩ := h.crossing d p gt lt
  have := q.path.pos
  have low (r : ℕ) (le : r ≤ n) : weight e (i + 1 + r) < m := by
    rcases le.eq_or_lt with eq|l
    · rwa [eq,q.last]
    exact (q.low r l).trans_lt d.below
  have first := (h.prefixRise d.toInterior q.path.newEnd low).2
  have rest (r : ℕ) (l : r < n - 1) : weight e (i + 2 + r) ≤ v := by
    rw [show i + 2 + r = i + 1 + (r + 1) by omega]
    exact q.low _ (by omega)
  have last : weight e (i + 2 + (n - 1)) = t := by
    rw [show i + 2 + (n - 1) = i + 1 + n by omega,q.last]
  have hit := h.gapTop d (h.intoGap d first rest (by omega) (by omega))
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n q r t u v y z : ℕ}
def LateSplit (w : Line) (C : Marker) (e : ℕ → ℤ) (a b : ℕ) :=
  ∃ i n j, weight e i = a ∧ weight e n = b ∧
    ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j ∧ e (i + 1) < e i + j + C.len
lemma LateSplit.ofWindow (d : F3Trace.Window w C e n j p s f B q 1) :
    LateSplit w C e (weight e (n - q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact ⟨_,_,s,rfl,rfl,d.fork,by omega⟩
lemma Selection.late (d : Selection w C e B 1 a b y) : LateSplit w C e a y := by
  obtain ⟨i,g,rfl⟩ := d
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact LateSplit.ofWindow win
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lateHigher (d : LateSplit w C e a b) : a < b := by
  obtain ⟨_,_,_,rfl,rfl,g,lt⟩ := d
  exact h.clippedHigher g lt
lemma latePrice (d : LateSplit w C e a b) : price w C e B a < price w C e B b := by
  obtain ⟨_,_,_,rfl,rfl,g,_⟩ := d
  exact h.forkPrice g
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
lemma extendLate (l : LateSplit w C e a b) (r' : LateSplit w C e b c) :
    LateSplit w C e a c := by
  obtain ⟨i,u,j,rfl,rfl,g,lt⟩ := l
  obtain ⟨v,n,k,eq,rfl,d,late⟩ := r'
  have cp := h.moveFork d (x := n) (y := u) rfl eq
  have := ((h.literal _ _).mpr eq).1
  have low := h.clippedHigher g lt
  obtain ⟨_,after,room,_⟩ := h.layout.split g.right g.left (h.late i) (h.late u)
    (h.less low) g.common.flip
  have before : j < k := by omega
  refine ⟨i,n,j,rfl,rfl,?_,lt⟩
  refine ⟨h.step n,h.step i,g.nn,by have := cp.bound; omega,g.before,?_,?_,g.low⟩
  · intro t l r
    exact (cp.common _ l (r.trans before)).trans (g.common _ l r)
  exact (cp.common _ g.nn before).trans g.high
lemma lateFloor (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (d : F3Trace.Window w C e n j p s f B q r) : weight e i ≤ weight e (n - q) := by
  have late := h.lateAt l g
  by_contra! low
  have past := d.pay.shift
  have cp : Block w w (e (n - q)) (e i) j := by
    intro t lo hi
    exact (d.fork.common _ lo (hi.trans_le past)).symm.trans (g.common _ lo hi)
  obtain ⟨_,after,room,_⟩ := h.layout.split (h.step (n - q)) (h.step i)
    (h.late _) (h.late _) (h.less low) cp
  omega
lemma noEarlyPay (pay : FirstPay w C e B z t y) (low : t < z)
    (l : LateSplit w C e z y) : False := by
  obtain ⟨n,j,_,_,_,d,rfl,rfl,i,rfl,g⟩ := pay.pay
  exact low.not_ge (h.lateFloor l g d)
lemma fullApart (l : LateSplit w C e (weight e (n - q)) (weight e n))
    (d : F3Trace.Window w C e n j p s f B q 0) : False := by
  have := h.lateAt l d.fork
  have := d.back
  have := d.next
  rcases d.clip with ⟨_,lo⟩|⟨bad,_⟩
  · omega
  omega
lemma selectApart (sel : Selection w C e B 0 a b y) (l : LateSplit w C e a y) : False := by
  obtain ⟨i,g,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact h.fullApart l win
end Stream
end OMA.CurlingProof.Isolated
