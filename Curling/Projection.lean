module

public import Curling.Intermediate

@[expose] public section

/-!
# Projection of rows and the two preferences

Compare the rows as raw digits before recording their preference. A preference is an order comparison, not a free decision by the orbit.

Proof credit: @Qwert-ly.
-/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
structure HighMark (w : Line) (A C D : Marker) (e : ℕ → ℤ) (k : ℕ) : Prop where
  live : D.recurs w
  hard : HardEnd w D
  span : A.len+C.len ≤ D.len
  final_ : A.ends w D.stop
  clean : Clean w A D
  level : ∀ i, D.ends w (e (i+1)) ↔ k ≤ counts w C e i
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t y : ℤ} {i j k m : ℕ}
lemma HighMark.atA (v : HighMark w A C D e k) (hit : D.ends w t) : A.ends w t :=
  v.clean.occurs hit
lemma HighMark.fits (v : HighMark w A C D e k) (u : ReturnTo w A a b)
    (hit : D.ends w b) : D.len ≤ b-a := by
  have := v.clean.2.2 _ _ hit u.start u.later
  omega
lemma HighMark.room (v : HighMark w A C D e k) (u : Trace w A e)
    (hi : k ≤ counts w C e i) : D.len ≤ e (i+1)-e i :=
  v.fits (u.step i) ((v.level i).mpr hi)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchor_present (f : LiveSpan w C A a b) (hit : (piece C a b).ends w (e (i+1))) :
    depth w C a b ≤ counts w C e i := by
  have cp := f.1.transfer h.best.toEndPair.flip hit
  have low : e i < e (i+1)-(b-a) := by
    rcases lt_trichotomy (e i) (e (i+1)-(b-a)) with l|eq|gt
    · exact l
    · have := h.best.apart _ _ (h.step i).start cp.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := cp.first _ gt (h.step i).start
    have := (h.step i).later
    omega
  obtain ⟨j,z,l,eq,le,v⟩ := h.locate cp low
  have same := h.strict.injective eq
  have jj : j = i := by omega
  subst j
  unfold counts
  rw [tour_tally v,depth_le h.best.toBestPair f v.back]
  omega
lemma anchor_level (f : LiveSpan w C A a b) (i : ℕ) :
    (piece C a b).ends w (e (i+1)) ↔ depth w C a b ≤ counts w C e i := by
  refine ⟨h.anchor_present f,?_⟩
  intro le
  obtain ⟨z,v⟩ := h.positive ((depth_pos f).trans_le le)
  unfold counts at le
  rw [tour_tally v,depth_le h.best.toBestPair f v.back] at le
  exact h.best.toBestPair.flip.chain f v.back le
theorem high_mark (pos : 0 < k) (le : k ≤ cap w C S) :
    ∃ D, HighMark w A C D e k := by
  obtain ⟨i,_,eq⟩ := h.realize pos le 0
  obtain ⟨t,v⟩ := h.positive (i := i) (by omega)
  have f := v.back
  have clean := f.1.clean h.best.toEndPair.flip
  have size := f.1.room h.best.toEndPair.flip
  refine ⟨piece C t (e (i+1)),f.2,clean.hardEnd h.best.left,?_,f.1.hit,clean,?_⟩
  · change A.len+C.len ≤ e (i+1)-t+C.len
    omega
  intro j
  unfold counts at eq
  rw [tour_tally v] at eq
  rw [← eq]
  exact h.anchor_level f j
lemma short_return (u : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  have bound : spanLabel e i < spanLabel e j := by
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact h.self_short zero (by omega)
    exact lt_of_not_ge fun ge => (not_le_of_gt u) ((h.label_le (by omega) pos).mp ge)
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel at bound
  omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d f g i j x y z t p : ℤ}
lemma stepped (u : SameReturn w a b c d) (eq : c = a+p)
    (lo : a ≤ i) (hi : i < b) : w i = w (i+p) := by
  have cp := u.2 (i-a) (by omega) (by omega)
  rwa [show a+(i-a) = i by omega,show c+(i-a) = i+p by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma ordered_tail (u : Tour w A C a b x) (v : Tour w A C c d y)
    (late : L ≤ a) (later : L ≤ c) (le : b-x ≥ d-y) :
    Tail w w b d (d-y+C.len+1) := by
  have cp := h.best.toBestPair.flip.chain v.back u.back le
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  have low := u.out.later
  have high := v.out.later
  intro k lo hi
  by_cases more : -(d-y+C.len) ≤ k
  · exact cp.flip _ more hi
  rw [show b+k = b-(d-y)-C.len-1 by omega,show d+k = y-C.len-1 by omega,
    h.flip.prior hit.fromA (by omega),h.flip.prior v.out.hit (by omega)]
theorem ordered (u : Tour w A C a b x) (v : Tour w A C c d y)
    (r : Tour w A C f g z) (exit_ : Direct w A C i t)
    (early : L ≤ a) (_left : b ≤ c) (middle : d ≤ f) (_right : g ≤ i)
    (ge : tally w C c d ≤ tally w C a b) (same : tally w C c d = tally w C f g)
    (gap : SameReturn w b c d f) (end_ : SameReturn w d f g i) : False := by
  have ub := u.back.1.later
  have ux := u.out.later
  have vc := v.out.later
  have vd := v.back.1.later
  have rz := r.out.later
  have rg := r.back.1.later
  have xy := u.out.unique h.best.toBestPair v.out
  have yz := v.out.unique h.best.toBestPair r.out
  have zt := r.out.unique h.best.toBestPair exit_
  have l := gap.1
  have m := end_.1
  have vr := same_tour h.best.toBestPair.flip v r same
  have len := vr.1
  have order := (tour_order h.best.toBestPair v u).mp ge
  have head := h.ordered_tail u v early (by omega) (by omega)
  let lag := z-f-C.len-1
  have lagEq : lag = z-f-C.len-1 := rfl
  have body (k : ℤ) (lo : b ≤ k) (hi : k < f) : w k = w (k+(f-c)) := by
    rcases lt_or_ge k c with lt|lc
    · exact stepped gap (by omega) lo lt
    rcases lt_or_ge k d with lt|ld
    · exact stepped vr (by omega) lc lt
    exact stepped end_ (by omega) ld hi
  have pc := h.best.right.pos
  have cube := buildCube (w := w) (a := b) (b := d) (c := f) (d := i)
    (p := f-c) (s := lag) (by omega) (by omega) (by omega) body
    (head.sub (by omega))
    ((direct_same h.best.toBestPair r.out exit_).2.sub (by omega))
  have bound := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := h.actual.bp
  have := h.base
  have room := exit_.toChange.toUntilEnd.room h.best.toEndPair
  have force := h.actual.force _ _ (by omega) (by omega) cube
  have before := h.flip.prior exit_.hit (by omega)
  rw [show i+lag = t-C.len-1 by omega,before] at force
  omega
end Both
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d f g t u v x y : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma BlockRun.after_switch (p : BlockRun w C A a b i)
    (q : BlockRun w C A c d i) (best : BestPair w A C)
    (first_ : Direct w A C a x) (second : Direct w A C c y) :
    SameReturn w x b y d := by
  have cp := p.literal best.flip q
  have eq := cp.1
  have same := first_.unique best second
  have := first_.later
  refine ⟨by omega,?_⟩
  intro k l r
  have e := cp.2 (x-a+k) (by omega) (by omega)
  rwa [show a+(x-a+k) = x+k by omega,show c+(x-a+k) = y+k by omega] at e
lemma BlockRun.leg (p : BlockRun w C A a b i) (first_ : Direct w A C a x) : x ≤ b := by
  obtain ⟨_,_,v,r,_⟩ := p
  have := v.out.toNextEnd.unique first_.toNextEnd
  have := tour_inside v r
  omega
theorem six_ban (h : Both w A C R S B M L)
    (r0 : BlockRun w A C a b i) (s0 : BlockRun w C A b c j)
    (r1 : BlockRun w A C c d k) (s1 : BlockRun w C A d f j)
    (r2 : BlockRun w A C f g k) (s2 : BlockRun w C A g t j)
    (late : L ≤ a) (le : k ≤ i) : False := by
  obtain ⟨_,_,v0,e0,eq0⟩ := r0
  obtain ⟨_,_,v1,e1,eq1⟩ := r1
  obtain ⟨_,_,v2,e2,eq2⟩ := r2
  obtain ⟨_,o⟩ := s2.right
  exact h.flip.ordered v0 v1 v2 o late (s0.leg e0) (s1.leg e1) (s2.leg e2)
    (by omega) (eq1.trans eq2.symm) (s0.after_switch s1 h.best.toBestPair e0 e1)
    (s1.after_switch s2 h.best.toBestPair e1 e2)
lemma SeenRuns.six (p : SeenRuns w C A (j::k::j::k::j::i::xs))
    (h : Both w A C R S B M L) (le : k ≤ i) : False := by
  obtain ⟨t,late,g,⟨f,⟨d,⟨c,⟨b,⟨a,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩ := p (L+12*B)
  have := r0.span h
  have := r1.span h
  have := r2.span h
  have := s0.span h.flip
  have := s1.span h.flip
  have := s2.span h.flip
  exact six_ban h r0 s0 r1 s1 r2 s2 (by omega) le
lemma BlockRun.sharp (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j) (cp : Tail w w b d t) :
    t < b-a+C.len ∧ t < d-c := by
  obtain ⟨x,y,v,s,eq⟩ := r
  obtain ⟨z,u,p,f,same⟩ := q
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip p v).mpr ge
    omega
  have len := s.unique h.best.toBestPair f
  have base := (direct_same h.best.toBestPair s f).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v p ne (putTail base cp len le_rfl)
  have := p.out.toChange.toUntilEnd.room h.best.toEndPair.flip
  omega
lemma BlockRun.not_same (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (ne : i ≠ j) (cp : Tail w w b d t) :
    t < d-c+C.len := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := (r.sharp q h lt cp).2
    have := h.best.right.pos
    omega
  exact (q.sharp r h gt cp.flip).1
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {i j q r n : ℕ}
lemma moveEnd (cp : Block w w a x s) (hit : C.ends w t)
    (lo : a ≤ t-C.len) (hi : t ≤ a+s) : C.ends w (x+(t-a)) := by
  intro k lk hk
  rw [hit _ lk hk,show t+k = a+(t-a+k) by omega,show x+(t-a)+k = x+(t-a+k) by omega]
  exact cp _ (by omega) (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basic : B ≤ e 0 := by
  have := h.actual.bp
  have := h.base
  have := h.initial
  omega
lemma numeric : spanLabel e i < spanLabel e j ↔
    e (i+1)-e i < e (j+1)-e j := by
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel
  omega
lemma lt_count (z : 0 < counts w C e i) (lt : spanLabel e i < spanLabel e j) :
    counts w C e i < counts w C e j := by
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact (lt.not_ge (h.self_short eq z).le).elim
  exact lt_of_not_ge (fun le => lt.not_ge ((h.label_le gt z).mpr le))
lemma larger_source (z : 0 < counts w C e j)
    (v : Restored w (e (i+1)) (e (j+1)) d)
    (full : e (j+1)-e j ≤ d) (clipped : d < e (j+1)-e j+A.len) :
    counts w C e j < counts w C e i := by
  apply h.lt_count z
  rcases lt_trichotomy (spanLabel e i) (spanLabel e j) with lt|eq|gt
  · obtain ⟨c,tour⟩ := h.positive z
    have size := (h.numeric.mp lt)
    have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) size v.copy
    have := (tour.len h.best.toEndPair).1
    omega
  · have len := ((h.literal.code _ _).mp eq).1
    have := h.matching (h.step i) (h.step j) (h.late i) (h.late j) len v
    omega
  exact gt
lemma later_split (v : Tour w A C (e i) (e (i+1)) c)
    (last : Direct w C A t (e (i+1))) (start : c ≤ t)
    (fo : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s)
    (far : t ≤ e i+s) : counts w C e i < counts w C e j := by
  have size := (v.len h.best.toEndPair).1
  have hit := moveEnd fo.common.flip last.fromA (by omega) far
  have room := fo.bound
  have := v.out.later
  have := h.late j
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have ne := h.literal.different fo
  apply h.lt_count (tour_pos v)
  unfold spanLabel at ne ⊢
  omega
lemma partial_target (v : F3Trace.Window w A e n l p s f B q 1)
    (z : 0 < counts w C e (n-q)) : counts w C e (n-q) < counts w C e n := by
  obtain ⟨c,u⟩ := h.positive z
  obtain ⟨t,le,o⟩ := u.endLeg h.ready (h.late _)
  have lim := o.toChange.toUntilEnd.room h.best.toEndPair.flip
  have cut : f < e n-p+s+A.len := (v.clip.resolve_left (by omega)).2
  rw [v.next,← v.back] at cut
  exact h.later_split u o le v.fork (by omega)
lemma partial_one (v : F3Trace.Window w A e (i+2) l p s f B 1 1)
    (z : 0 < counts w C e (i+1)) : counts w C e (i+1) < counts w C e i := by
  have cp := v.restoreOne h.actual h.basic rfl rfl
  have eq := v.back
  have end_ := v.next
  rw [show i+2-1 = i+1 by omega] at cp eq end_
  have cut : f < e (i+2)-p+s+A.len := (v.clip.resolve_left (by omega)).2
  have := v.pay.inside
  have : e (i+2) = e (i+1+1) := rfl
  apply h.larger_source z cp <;> omega
lemma partial_many (v : F3Trace.Window w A e n l p s f B q 1)
    (big : 2 ≤ q) (z : 0 < counts w C e (n-q+1)) :
    counts w C e (n-q+1) < counts w C e (n+1-3*q) := by
  have cp := v.restoreP h.actual h.basic rfl big
  have := v.fits
  rw [show n+2-3*q = n+1-3*q+1 by omega] at cp
  have cut : f < e n-p+s+A.len := (v.clip.resolve_left (by omega)).2
  have := v.pay.fork.before
  have := v.next
  have : e (n-q+2) = e (n-q+1+1) := rfl
  apply h.larger_source z cp <;> omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.F3Trace
open OMA.CurlingWords
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {D price y : ℕ → ℕ}
  {B M l p s f : ℤ} {i k n t a q r : ℕ}
structure Bid (w : Line) (A : Marker) (e : ℕ → ℤ) (D y : ℕ → ℕ)
    (a t i : ℕ) (l p s f B : ℤ) (q r : ℕ) : Prop where
  agree : ∀ j ≤ t, D (a+j) = y j
  initial : ForkAt w A (e (a+t)) (e (a+t+1)) (e i) (e (i+1)) l
  win : Window w A e (a+t) l p s f B q r
  width : 2*q ≤ t+r
namespace Ranked
variable (h : Ranked w A e D price)
include h
lemma affordable (v : Window w A e (a+t) l p s f B q r)
    (walk : ∀ j ≤ t, D (a+j) = y j)
    (settled : ∀ j, k ≤ j → Often D (fun i => D (j+i)) (t+1))
    (large : 2*(k+t+1) ≤ a) (best : Cheapest D price y t) : 2*q ≤ t+r := by
  by_contra! bad
  have rle := v.small
  have fit := v.fits
  have le : k ≤ a-q := by omega
  have other := (settled _ le).next (i := t) (by omega)
  have same (i : ℕ) (lt : i < t) : D (a-q+i) = y i := by
    have cp := v.matched (i := a-q+i) (by omega) (by omega)
    have eq := (h.code _ _).mpr cp
    rw [show a-q+i+q = a+i by omega] at eq
    exact eq.trans (walk i lt.le)
  have cheap : price (y t) ≤ price (D (a-q+t)) := best _ (other.change same)
  have strict := (h.lower _ _).mpr ⟨s,v.fork⟩
  rw [show a+t-q = a-q+t by omega, walk t le_rfl] at strict
  exact strict.not_ge cheap
theorem bid (finite : FiniteLetters D) (off : Offers w A e B n)
    (live : Often D y (t+1)) (best : Cheapest D price y t)
    (cheap : price (D i) < price (y t)) (N : ℕ) :
    ∃ a l p s f q r, N ≤ a ∧ Bid w A e D y a t i l p s f B q r := by
  obtain ⟨k,settled⟩ := finite.settled (t+1)
  obtain ⟨a,large,copy⟩ := live (max (max N n) (2*(k+t+1)))
  have walk (j : ℕ) (le : j ≤ t) := copy j (by omega)
  obtain ⟨l,init⟩ := (h.lower i (a+t)).mp (by rwa [walk t le_rfl])
  obtain ⟨p,s,f,q,r,v⟩ := off (a+t) (by omega) _ _ init
  exact ⟨a,l,p,s,f,q,r,by omega,walk,init,v,h.affordable v walk settled (by omega) best⟩
end Ranked
namespace Bid
variable (u : Bid w A e D y a t i l p s f B q r)
include u
lemma positive : 0 < q := u.win.pos
lemma tag : r ≤ 1 := u.win.small
lemma copies (h : Coding w A e D) (lo : t+1+r ≤ k+3*q) (hi : k+q < t) :
    y k = y (k+q) := by
  rw [← u.agree k (by omega), ← u.agree (k+q) (by omega), ← Nat.add_assoc]
  exact (h.code _ _).mpr (u.win.matched (by omega) (by omega))
lemma test (h : Coding w A e D) (big : 2 ≤ q) : OMA.CurlingCycle.Test y t q r :=
  ⟨u.tag,big,u.width,fun _ lo hi => u.copies h lo hi⟩
lemma le : q ≤ t := by
  have := u.tag
  have := u.width
  omega
lemma comparator (h : Ranked w A e D price) : price (y (t-q)) < price (y t) := by
  have less := (h.lower _ _).mpr ⟨s,u.win.fork⟩
  have := u.le
  rw [show a+t-q = a+(t-q) by omega, u.agree (t-q) (by omega),
    u.agree t le_rfl] at less
  exact less
lemma sourceC (act : Actual w B M) (base : B ≤ e 0) (c : r = 0) (fit : 3*q ≤ t) :
    Restored w (e (a+(t-3*q)+1)) (e (a+t-q+1))
      (e (a+t-q+1)-e (a+t-q)-s) :=
  u.win.completeFrom act base c (by omega)
end Bid
end OMA.CurlingProof.F3Trace

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def Names (w : Line) (C : Marker) (e : ℕ → ℤ) (Q : ℕ → ℕ) : Prop :=
  ∀ i, 0 < counts w C e i → spanLabel e i = Q (counts w C e i)
structure Book (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) : Prop extends Stream w A C R S B M L e where
  rank : Ranked w A e (spanLabel e) price
  names : Names w C e Q
  prefers : ∀ i j, 0 < counts w C e i → counts w C e j = 0 →
    price (spanLabel e i) < price (spanLabel e j)
  pos : 0 < H
  valid : H ≤ cap w C S
  minimum : ∀ i, price (Q H) ≤ price (spanLabel e i)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n H t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma nameable : ∃ Q, Names w C e Q := by
  classical
  have ex : ∀ n, ∃ u, ∀ i, 0 < n → counts w C e i = n → spanLabel e i = u := by
    intro n
    by_cases ok : 0 < n ∧ n ≤ cap w C S
    · obtain ⟨j,_,eq⟩ := h.realize ok.1 ok.2 0
      have hj : 0 < counts w C e j := by omega
      refine ⟨spanLabel e j,?_⟩
      intro i pos hit
      have hi : 0 < counts w C e i := by omega
      exact le_antisymm ((h.label_le hi hj).mpr (by omega))
        ((h.label_le hj hi).mpr (by omega))
    refine ⟨0,?_⟩
    intro i pos hit
    exact (ok ⟨pos,hit ▸ h.count_bound i⟩).elim
  choose Q hQ using ex
  exact ⟨Q,fun i hi => hQ _ i hi rfl⟩
lemma selfExists (N : ℕ) : ∃ i, N ≤ i ∧ counts w C e i = 0 := by
  obtain ⟨a,late,atA⟩ := h.best.oftenA (e N)
  obtain ⟨c,l,atC⟩ := h.best.oftenC a
  obtain ⟨f,v,eq⟩ := h.toBoth.flip.stream atC ((h.late N).trans (late.trans l))
  obtain ⟨j,_,two⟩ := v.realize (n := 2) (by omega) h.toBoth.flip.cap_two 0
  obtain ⟨x,tour⟩ := v.positive (i := j) (by omega)
  have dep : depth w A x (f (j+1)) = 2 := (tour_tally tour).symm.trans two
  obtain ⟨b,sl⟩ := split_depth h.best.toLivePair.flip tour.back (by omega)
  have r : ReturnTo w A x b := ⟨sl.next,sl.span.1.fromA⟩
  have := v.strict.monotone (Nat.zero_le j)
  have := tour.out.later
  obtain ⟨i,le,fi,gi⟩ := h.atReturn (i := N) r (by omega)
  exact ⟨i,le,by unfold counts; rw [fi,gi]; exact slice_tally sl⟩
lemma available : ∃ N, Offers w A e B N :=
  h.toTrace.offers h.actual h.best.left (h.base.trans h.initial)
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma atCount (eq : counts w C e i = n) (pos : 0 < n) : spanLabel e i = Q n := by
  rw [h.names i (by omega),eq]
lemma counted (pos : 0 < n) (le : n ≤ cap w C S) :
    Present (spanLabel e) (Q n) := by
  intro N
  obtain ⟨i,hi,eq⟩ := h.realize pos le N
  exact ⟨i,hi,h.atCount eq pos⟩
lemma identifies (pos : 0 < n) (le : n ≤ cap w C S) (eq : spanLabel e i = Q n) :
    counts w C e i = n := by
  obtain ⟨j,_,f⟩ := h.realize pos le 0
  exact (h.count_unique (eq.trans (h.atCount f pos).symm)).trans f
lemma order (pi : 0 < i) (ij : i < j) (lim : j ≤ cap w C S) : Q i < Q j := by
  obtain ⟨a,_,x⟩ := h.realize pi (ij.le.trans lim) 0
  obtain ⟨b,_,y⟩ := h.realize (pi.trans ij) lim 0
  rw [← h.atCount x pi, ← h.atCount y (pi.trans ij)]
  exact lt_of_not_ge (fun le => by
    have := (h.label_le (i := b) (j := a) (by omega) (by omega)).mp le
    omega)
lemma head : Present (spanLabel e) (Q H) :=
  h.counted h.pos h.valid
lemma higher (ne : spanLabel e i ≠ Q H) : price (Q H) < price (spanLabel e i) := by
  obtain ⟨j,_,eq⟩ := h.head 0
  refine lt_of_le_of_ne (h.minimum i) ?_
  intro tie
  rw [← eq] at tie
  exact ne ((h.rank.separates i j tie.symm).trans eq)
lemma winner (eq : spanLabel e i = Q H) : counts w C e i = H :=
  h.identifies h.pos h.valid eq
lemma first22 (eq : spanLabel e i = Q H) : w (e i) = 2 ∧ w (e i+1) = 2 := by
  obtain ⟨j,x,y⟩ := h.starts22
  have := h.best.toLivePair.nontrivial
  have := (h.step i).span h.best.left
  have hp := (h.step j).span h.best.left
  by_cases tie : spanLabel e j = Q H
  · have cp := ((h.literal.code i j).mp (eq.trans tie.symm)).2
    exact ⟨by simpa only [add_zero,x] using cp 0 le_rfl (by omega),
      (cp 1 (by omega) (by omega)).trans y⟩
  obtain ⟨s,f⟩ := (h.rank.lower i j).mp (by rw [eq]; exact h.higher tie)
  have nonneg := f.nn
  have high := f.high
  have big : 1 < s := by
    by_contra! le
    rcases eq_or_lt_of_le le with one|zero
    · rw [one,y] at high
      omega
    rw [show s = 0 by omega, add_zero,x] at high
    omega
  exact ⟨by simpa only [add_zero,x] using (f.common 0 le_rfl (by omega)).symm,
    (f.common 1 (by omega) big).symm.trans y⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j k n H J t : ℕ}
structure Greatest (D price : Seq) (J : ℕ) : Prop where
  live : Present D J
  peak : ∀ i, price (D i) ≤ price J
lemma singleton (v : Present D J) : Often D (fun _ => J) 1 := by
  intro N
  obtain ⟨a,late,hit⟩ := v N
  exact ⟨a,late,fun i hi => by rw [show i = 0 by omega,Nat.add_zero]; exact hit⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma final_step (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1)) :
    ∃ c, Slice w A C (e i) (e (i+1)) c ∧ Direct w A C (e (i+1)) c := by
  obtain ⟨c,s⟩ := h.zero self
  obtain ⟨d,p⟩ := h.positive after_
  have eq := s.piece.1.toNextEnd.unique p.out.toChange.toUntilEnd.toNextEnd
  subst d
  exact ⟨c,s,p.out⟩
lemma final_eq (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1))
    (self' : counts w C e j = 0) (after' : 0 < counts w C e (j+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s,u⟩ := h.final_step self after_
  obtain ⟨d,p,v⟩ := h.final_step self' after'
  have len := u.unique h.best.toBestPair v
  have eq : depth w A (e i) c = depth w A (e j) d := by
    rw [depth_step s, depth_step p,depth_one u h.best.toEndPair.flip,
        depth_one v h.best.toEndPair.flip]
  have := (depth_eq h.best.toBestPair.flip s.span p.span).mp eq
  unfold spanLabel
  omega
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
theorem greatest : ∃ J, Greatest (spanLabel e) price J := by
  classical
  obtain ⟨b,ub⟩ := h.finite
  let capP := (Finset.range b).sup price
  have bound (i : ℕ) : price (spanLabel e i) ≤ capP :=
    Finset.le_sup (f := price) (Finset.mem_range.mpr (ub i))
  have ex : ∃ n, ∃ i, price (spanLabel e i) + n = capP :=
    ⟨capP-price (spanLabel e 0),0,by have := bound 0; omega⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨_,h.present i,?_⟩
  intro j
  have := bound j
  have := Nat.find_min' ex (m := capP-price (spanLabel e j)) ⟨j,by omega⟩
  omega
lemma isSelf (g : Greatest (spanLabel e) price J) (eq : spanLabel e i = J) :
    counts w C e i = 0 := by
  by_contra! ne
  obtain ⟨j,_,zero⟩ := h.selfExists 0
  have lt := h.prefers i j (by omega) zero
  rw [eq] at lt
  exact lt.not_ge (g.peak j)
lemma bid (live : Often (spanLabel e) y (t+1))
    (cheap : Cheapest (spanLabel e) price y t) (ne : y t ≠ Q H) (N : ℕ) :
    ∃ a i l p s f q r, N ≤ a ∧ spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B q r := by
  obtain ⟨j,_,target⟩ := live.present (i := t) (by omega) 0
  obtain ⟨i,_,low⟩ := h.head 0
  have strict : price (spanLabel e i) < price (y t) := by
    rw [low,← target]
    exact h.higher (by rwa [target])
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,le,v⟩ := h.rank.bid h.finite off live cheap strict N
  exact ⟨a,i,l,p,s,f,q,r,le,low,v⟩
lemma rise (live : Often (spanLabel e) y 2)
    (cheap : Cheapest (spanLabel e) price y 1) (ne : y 1 ≠ Q H) :
    price (y 0) < price (y 1) := by
  obtain ⟨_,_,_,_,_,_,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.positive
  have := v.le
  have := v.comparator h.rank
  rwa [show 1-q = 0 by omega] at this
lemma first_pair (g : Greatest (spanLabel e) price J) : Pair (spanLabel e) J (Q H) := by
  obtain ⟨y,v,agree,cheap⟩ := (singleton g.live).extend h.finite price
  have x : y 0 = J := agree 0 (by omega)
  have win : y 1 = Q H := by
    by_contra ne
    have u := h.rise v cheap ne
    obtain ⟨i,_,eq⟩ := v.present (i := 1) (by omega) 0
    rw [x,← eq] at u
    exact u.not_ge (g.peak i)
  have p := v.pair (i := 0) (by omega)
  change Pair (spanLabel e) (y 0) (y 1) at p
  rwa [x,win] at p
lemma lastSelf (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0)
    (after_ : 0 < counts w C e (i+1)) : spanLabel e i = J := by
  obtain ⟨j,_,eq,u⟩ := h.first_pair g 0
  have hj := h.winner u
  exact (h.final_eq self after_ (h.isSelf g eq) (by rw [hj]; exact h.pos)).trans eq
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j a q r H J X W Y : ℕ}
def pairSeq (X W : ℕ) : Seq := fun n => if n = 0 then X else W
lemma often_pair (u : Pair D X W) : Often D (pairSeq X W) 2 := by
  intro N
  obtain ⟨a,late,x,z⟩ := u N
  refine ⟨a,late,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with eq|gt
  · subst i
    exact x
  rw [show i = 1 by omega]
  exact z
structure Turn (D price : Seq) (X W Y : ℕ) : Prop where
  word : Four D X W W Y
  least : ∀ v, Four D X W W v → price Y ≤ price v
structure Exit (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop where
  begin_ : spanLabel e a = X
  one : spanLabel e (a+1) = W
  two : spanLabel e (a+2) = W
  next : spanLabel e (a+3) = Y
  fork : ForkAt w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s
  restore : Restored w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s)
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma prefer_short (live : Often (spanLabel e) y 3)
    (cheap : Cheapest (spanLabel e) price y 2) (short : y 0 < Q H) (eq : y 1 = Q H) :
    y 2 = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.width
  have := v.positive
  have := v.tag
  have one : q = 1 := by omega
  subst q
  rcases v.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.copies h.literal (k := 0) (by omega) (by omega)
    exact short.ne (this.trans eq)
  have high := h.winner ((v.agree 1 (by omega)).trans eq)
  have low : spanLabel e a < spanLabel e (a+1) := by
    have t := v.agree 0 (by omega)
    rw [Nat.add_zero] at t
    rwa [t,v.agree 1 (by omega),eq]
  have bigger := h.partial_one v.win (by rw [high]; exact h.pos)
  have := h.pos
  exact low.not_ge ((h.label_le (i := a+1) (j := a) (by omega)
    (by omega)).mpr bigger.le)
lemma double (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    Often (spanLabel e) (pairSeq X (Q H)) 3 := by
  obtain ⟨y,v,eq,least⟩ := (often_pair pair).extend h.finite price
  have next := h.prefer_short v least (by rw [eq 0 (by omega)]; exact short)
    (eq 1 (by omega))
  apply v.change
  intro i hi
  rcases lt_or_ge i 2 with lt|ge
  · exact eq _ lt
  rw [show i = 2 by omega]
  exact next
lemma notTriple (word : Four (spanLabel e) X W W Y) : Y ≠ W := by
  intro eq
  obtain ⟨a,_,_,x,y,z⟩ := word 0
  apply h.literal.noCube h.actual h.basic (a+1) 1 (by omega)
  intro t lt
  rcases Nat.eq_zero_or_pos t with zero|pos
  · subst t
    exact x.trans y.symm
  rw [show t = 1 by omega]
  exact y.trans (z.trans eq).symm
omit h in
lemma turn (live : Often (spanLabel e) y 4) (cheap : Cheapest (spanLabel e) price y 3)
    (x : y 0 = X) (u : y 1 = W) (v : y 2 = W) : Turn (spanLabel e) price X W (y 3) := by
  constructor
  · intro N
    obtain ⟨a,le,eq⟩ := live N
    exact ⟨a,le,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans u,
      (eq 2 (by omega)).trans v,eq 3 (by omega)⟩
  intro c p
  apply cheap
  intro N
  obtain ⟨a,le,f,g,r,s⟩ := p N
  refine ⟨a,le,?_,s⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact f.trans x.symm
  · exact g.trans u.symm
  · exact r.trans v.symm
lemma forced_exit (live : Often (spanLabel e) y 4)
    (cheap : Cheapest (spanLabel e) price y 3) (short : y 0 < Q H)
    (u : y 1 = Q H) (v : y 2 = Q H) (N : ℕ) :
    ∃ a s, N ≤ a ∧ Exit w A e (y 0) (Q H) (y 3) a s := by
  have ne := h.notTriple (turn live cheap rfl u v).word
  obtain ⟨a,i,l,p,s,f,q,r,le,_,d⟩ := h.bid live cheap ne N
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,v] at eq
    exact short.ne eq
  subst q
  have x := (d.agree 1 (by omega)).trans u
  have z := (d.agree 2 (by omega)).trans v
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner z
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨a,s,le,d.agree 0 (by omega),x,z,d.agree 3 (by omega),fo,cp⟩
lemma after_short (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    ∃ Y, Turn (spanLabel e) price X (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e X (Q H) Y a s := by
  obtain ⟨y,v,eq,cheap⟩ := (h.double short pair).extend h.finite price
  have first : y 0 = X := eq 0 (by omega)
  have one : y 1 = Q H := eq 1 (by omega)
  have two : y 2 = Q H := eq 2 (by omega)
  refine ⟨y 3,turn v cheap first one two,?_⟩
  rw [← first]
  exact h.forced_exit v cheap (by rwa [first]) one two
lemma first_exit (g : Greatest (spanLabel e) price J) :
    ∃ Y, Turn (spanLabel e) price J (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e J (Q H) Y a s := by
  have pair := h.first_pair g
  obtain ⟨a,_,x,y⟩ := pair 0
  have hi := h.winner y
  have lt := h.self_short (h.isSelf g x) (j := a+1) (by rw [hi]; exact h.pos)
  rw [x,y] at lt
  exact h.after_short lt pair
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t s : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j n H J Y : ℕ}
lemma copy_count (g : EndPair w A C) (p : ReturnTo w A a b)
    (last : Direct w C A t b) (cp : Block w w a x s)
    (low : t-C.len ≤ a+s) (hi : x+s < y) :
    tally w C a b ≤ tally w C x y + 1 := by
  let F (k : ℕ) : ℕ := if b-k = t then 0 else (y-(x+(b-k-a))).toNat
  have move (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      b-k ≤ t-C.len ∧ a ≤ b-k-C.len ∧ C.ends w (x+(b-k-a)) := by
    obtain ⟨lo,hit⟩ := spot.mp hk
    have start := g.apart _ _ p.start hit
    have stop := g.apart _ _ p.hit hit
    have := g.left.pos
    have := g.right.pos
    have lt : b-k < t := by
      by_contra! bad
      exact last.empty _ (by omega) (by omega) hit
    have := g.right.distance hit last.fromA lt
    exact ⟨by omega,by omega,moveEnd cp hit (by omega) (by omega)⟩
  have eval (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      (F k : ℤ) = y-(x+(b-k-a)) ∧ 0 < F k := by
    have := (move k hk ne).1
    unfold F
    rw [ite_eq_right ne]
    omega
  unfold tally
  refine le_trans (b := (insert 0 (spots w C x y)).card) ?_ (Finset.card_insert_le _ _)
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    change F k ∈ insert 0 (spots w C x y)
    rw [Finset.mem_insert]
    by_cases eq : b-k = t
    · exact Or.inl (ite_eq_left eq)
    right
    have := (spot.mp hk).1
    have tag := (eval k hk eq).1
    rw [spot,show y-↑(F k) = x+(b-k-a) by omega]
    exact ⟨by omega,(move k hk eq).2.2⟩
  intro k hk j hj same
  by_cases u : b-k = t
  · have fk : F k = 0 := ite_eq_left u
    by_cases v : b-j = t
    · omega
    have := (eval j hj v).2
    omega
  have ek := eval k hk u
  by_cases v : b-j = t
  · have fj : F j = 0 := ite_eq_left v
    omega
  have ej := eval j hj v
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma last_lag (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q H) Y i s)
    (last : Direct w C A t (e (i+3))) :
    t-C.len < e (i+2)+s ∧ e (i+2)+s < e (i+3)-A.len := by
  obtain ⟨c,p⟩ := h.zero (h.isSelf g u.begin_)
  have lim := sharpSelf p last h.best h.actual h.ca h.right u.restore.copy
  have := h.atLeast (h.step i).hit (h.step (i+2)).hit
    (h.late (i+1)) (h.late (i+3)) u.restore
  omega
lemma count_move (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q H) Y i s) :
    H ≤ counts w C e (i+3) + 1 := by
  have eq := h.winner u.two
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by rw [eq]; exact h.pos)
  obtain ⟨t,_,last⟩ := v.endLeg h.ready (h.late (i+3))
  have lim := h.last_lag g u last
  rw [← eq]
  exact copy_count h.best.toEndPair (h.step (i+2)) last u.fork.common.flip
    lim.1.le u.fork.bound
lemma pivot (g : Greatest (spanLabel e) price J) (two : 2 ≤ H) :
    ∃ k, 0 < k ∧ k ≤ cap w C S ∧ (k+1 = H ∨ H < k) ∧
      Turn (spanLabel e) price J (Q H) (Q k) ∧
      ∀ N, ∃ i s, N ≤ i ∧ Exit w A e J (Q H) (Q k) i s := by
  obtain ⟨Y,v,o⟩ := h.first_exit g
  obtain ⟨i,s,_,u⟩ := o 0
  have move := h.count_move g u
  have pos : 0 < counts w C e (i+3) := by omega
  have hit := h.names (i+3) pos
  have eq := u.next.symm.trans hit
  have ne : counts w C e (i+3) ≠ H := by
    intro tie
    rw [tie] at eq
    exact h.notTriple v.word eq
  exact ⟨_,pos,h.count_bound _,by omega,eq ▸ v,eq ▸ o⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l : ℕ} {xs : List ℕ}
namespace Turn
section
variable (v : Turn w A C L B xs i j k a b x f y d p s u)
include v
lemma restored (h : Both w A C R S B M L) :
    Restored w (a-2*p) (a-p) (p-s) := by
  have := h.base
  have := h.actual.bp
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have raw := v.pay.raw.endpoint.least.1
  have low := v.pay.raw.fork.low
  rw [show p-s = a-2*p-(a+s-3*p) by omega]
  exact restoreBefore (t := a+s-3*p) h.actual (by omega)
    (p := p) (by rwa [sub_add_cancel])
    (by rwa [show a+s-3*p+2*p = a-p+s by omega])
    (by omega) (by omega) (Or.inl (by omega))
lemma after_end (h : Both w A C R S B M L) (reach : u ≤ a-p+s) : i < k := by
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.pay.raw.fork.bound
  obtain ⟨r,_,last⟩ := v.pay.now.endLeg h.ready.flip (by omega)
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have hit := moveEnd v.pay.raw.fork.common.flip prior.fromA
    (by have := v.first.room h.best.toEndPair; omega) reach
  have len := last.unique h.best.toBestPair prior
  have end_ : a+(u-(a-p)) ≤ r :=
    le_of_not_gt fun gt => last.empty _ gt (by omega) hit
  have le := (tour_order h.best.toBestPair.flip v.pay.prior v.pay.now).mpr
    (by omega)
  have := (v.departure h.best.toEndPair).ne h.best.toBestPair
  have := v.current
  omega
lemma adjacent (h : Both w A C R S B M L) (reach : u-A.len ≤ a-p+s) : i ≤ k+1 := by
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have le := copy_count h.best.toEndPair.flip v.pay.raw.copied prior
    v.pay.raw.fork.common.flip reach v.pay.raw.fork.bound
  rwa [eq,v.current] at le
end
variable (v : Turn w A C L B (j::i::l::xs) i j k a b x f y d p s u)
include v
lemma source (h : Both w A C R S B M L) (mid : 2 ≤ j) :
    ∃ t, Past w A C xs t ∧ BlockRun w C A t (a-2*p) l := by
  obtain ⟨c,⟨b,⟨t,earlier,old⟩,r⟩,q⟩ := v.past
  obtain ⟨r',q'⟩ := v.twice h mid
  rw [(q.same_end q' h.best.toEndPair.flip).1] at r
  rw [(r.same_end r' h.best.toEndPair).1] at old
  exact ⟨_,earlier,old⟩
lemma shorter (h : Both w A C R S B M L) (mid : 2 ≤ j) (lt : l < j) :
    u < a-p+s ∧ i < k := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := (old.sharp (v.replay_last h) h.flip lt (v.restored h).copy).2
  exact ⟨by omega,v.after_end h (by omega)⟩
lemma different (h : Both w A C R S B M L) (mid : 2 ≤ j) (ne : l ≠ j) :
    u-A.len < a-p+s ∧ i ≤ k+1 := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := old.not_same (v.replay_last h) h.flip ne (v.restored h).copy
  exact ⟨by omega,v.adjacent h (by omega)⟩
end Turn
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d e f u t x y s : ℤ}
  {i j k z : ℕ}
lemma BlockRun.longtail (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lo : L ≤ a) (hi : L ≤ c) (le : i ≤ j)
    (first_ : Direct w C A a x) :
    Tail w w b d (b-x+A.len+1) ∧ w (b-(b-x+A.len+1)) = 2 := by
  obtain ⟨x',y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := v.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have cmp := v.out.unique h.best.toBestPair.flip m.out
  have := (tour_order h.best.toBestPair.flip v m).mp (by omega)
  have cp := (h.flip.ordered_tail m v hi lo (by omega)).flip.back
    (k := y-b) (by have := r.later; omega)
  rw [show y-(y-b) = b by omega,show u-(y-b) = d by omega,
    show y-x'+A.len+1-(y-b) = b-x+A.len+1 by omega] at cp
  have := first_.later
  exact ⟨cp,by rw [show b-(b-x+A.len+1) = x-A.len-1 by omega]; exact h.prior first_.hit (by omega)⟩
lemma BlockRun.miss (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j)
    (first_ : Direct w C A c x) (cp : Tail w w b d t) : t < d-x+A.len := by
  obtain ⟨_,y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := m.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip m v).mpr ge
    omega
  have base := (direct_same h.best.toBestPair r g).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v m ne (putTail base cp len le_rfl)
  omega
def Remnant (w : Line) (A C : Marker) (i z : ℕ) (d : ℤ) : Prop :=
  ∃ a b t u x, BlockRun w A C a b i ∧ BlockRun w A C t u z ∧ Direct w C A a x ∧
    b-x+A.len+1 ≤ d ∧ Tail w w b u d
def SplitLeft (w : Line) (A C : Marker) (z k : ℕ) (d : ℤ) : Prop :=
  ∃ a b s, BlockRun w A C a b z ∧ Higher w A C k z s ∧ d = b-a-s
lemma SplitLeft.unique (p : SplitLeft w A C z k d) (q : SplitLeft w A C z k e)
    (g : BestPair w A C) : d = e := by
  obtain ⟨_,_,_,u,r,_⟩ := p
  obtain ⟨_,_,_,v,s,_⟩ := q
  have := (u.literal g v).1
  have := r.unique s g
  omega
lemma Remnant.full (p : Remnant w A C i z d) : A.len+1 ≤ d := by
  obtain ⟨_,_,_,_,_,r,_,f,_,_⟩ := p
  have := r.leg f
  omega
lemma Remnant.smaller (p : Remnant w A C i z d) (q : Remnant w A C j z d)
    (h : Both w A C R S B M L) (lt : i < j) (le : j ≤ z) : False := by
  obtain ⟨a,b,c,u,x,l,r,_,_,cp⟩ := p
  obtain ⟨e,f,g,t,y,m,n,o,_,eq⟩ := q
  have := (l.sharp r h (lt.trans_le le) cp).2
  obtain ⟨same,word⟩ := r.literal h.best.toBestPair n
  have base := word.tail
  rw [show c+(u-c) = u by omega,show g+(u-c) = t by omega] at base
  have := l.miss m h lt o ((cp.trans (base.sub (by omega))).trans eq.flip)
  omega
lemma Remnant.unique (p : Remnant w A C i z d) (q : Remnant w A C j z e)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z)
    (a : SplitLeft w A C z k d) (b : SplitLeft w A C z k e) : i = j := by
  have eq := a.unique b h.best.toBestPair
  subst e
  rcases lt_trichotomy i j with lt|same|gt
  · exact (p.smaller q h lt hi).elim
  · exact same
  exact (q.smaller p h gt le).elim
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma LeastAfter.late_turn (p0 : LeastAfter w A C (Past w C A (j::i::xs)) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z)
    (ne : k ≠ z) (short : ShortOnly (j::i::xs)) :
    ∃ a b x f y d p s u, Turn w A C L B xs i j k a b x f y d p s u ∧
      L + 4*B < a+s-3*p := by
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,earlier,r⟩,q⟩,_,pay,late,lab,miss⟩ :=
    p0.depart h best ne (L+4*B)
  have start : L < a+s-3*p := by omega
  have eq := pay.local_pair h start r q earlier miss short
  subst t
  exact ⟨a,b,x,f,y,d,p,s,u,⟨pay,start,r,q,earlier,lab⟩,by omega⟩
lemma Turn.split (v : Turn w A C L B xs i j k a b x f y d p s u)
    (g : EndPair w A C) : SplitLeft w A C i k (u-(a-p)-s) :=
  ⟨_,_,_,v.first,v.departure g,rfl⟩
lemma Turn.fragment (v : Turn w A C L B (j::i::j::l::xs) i j k a b x f y d p s u)
    (h : Both w A C R S B M L) (mid : 2 ≤ j) (le : l ≤ i)
    (late : L + 4*B < a+s-3*p) : Remnant w A C l i (u-(a-p)-s) := by
  obtain ⟨o,⟨e,_,old⟩,last0⟩ := v.source h mid
  obtain ⟨prior,last1⟩ := v.twice h mid
  obtain ⟨t,r⟩ := old.left
  have := v.pay.raw.inside
  have := last0.span h.flip
  have := old.span h
  have := h.actual.bp
  obtain ⟨cp,low⟩ := old.longtail prior h (by omega) (by omega) le r
  obtain ⟨same,word⟩ := last0.literal h.best.toBestPair.flip last1
  have tail := word.tail
  rw [show o+(a-2*p-o) = a-2*p by omega,
    show u-p+(a-2*p-o) = a-p by omega] at tail
  have := old.leg r
  have := h.best.left.pos
  have hit := (cp.letter (by omega) le_rfl).symm.trans low
  have bound := (v.restored h).le (putTail tail cp same le_rfl)
    (by rw [show a-p-(a-2*p-o+(o-t+A.len+1)) = u-p-(o-t+A.len+1) by omega]; exact hit)
  refine ⟨_,_,_,_,_,old,prior,r,by omega,?_⟩
  have := last0.lt
  have back := (v.restored h).copy.back (k := a-2*p-o) (by omega)
  rwa [show a-2*p-(a-2*p-o) = o by omega,show a-p-(a-2*p-o) = u-p by omega,
    show p-s-(a-2*p-o) = u-(a-p)-s by omega] at back
lemma disjoint_split (p : SplitLeft w A C i k d) (q : SplitLeft w A C i k t)
    (g : BestPair w A C) (small : d < A.len) (big : A.len+1 ≤ t) : False := by
  have := p.unique q g
  omega
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
lemma predecessor (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R) :
    ∃ j, Twins w C A j i := by
  obtain ⟨n,fixed⟩ := stable_choices (fun j => Past2 w C A j i) (cap w C S)
  obtain ⟨e,r,_⟩ := initial_stream h
  obtain ⟨t,u,lo,p⟩ := run_exists h pos le (max n (e 0+1))
  obtain ⟨x,s⟩ := p.left
  obtain ⟨j,y,_,_,_,q⟩ := r.locate s.toChange.toUntilEnd (N := 0) (by omega)
  have v : BlockRun w C A (e j) t (Alternating.tally w C (e j) x) :=
    ⟨y,x,q,s,rfl⟩
  have := p.lt
  exact ⟨_,twins_of_freq h.flip (fixed _ (v.bound h.flip) u (by omega)
    ⟨t,⟨e j,trivial,v⟩,p⟩)⟩
lemma follows (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h (by omega : 0 < i) le
  exact (q.extend h.flip best big).last
lemma follows_two (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (two : cap w C S = 2) (pos : 0 < i) (le : i ≤ cap w A R)
    (high : 2 ≤ z) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h pos le
  obtain ⟨k,r⟩ := continue_run h.flip (P := More w C A Anywhere j) (j := i) q.frequent
  have eq : k = z := by
    rcases LeastAfter.pair (i := j) (j := i) r h.flip best with same|gt
    · exact same
    have := r.often.sizes h.flip
    have := q.sizes h.flip
    have := best.le
    omega
  subst k
  exact (three_of_can h.flip r.often).last
lemma inverse_crown (h : Layout w A C R S B M L e x) :
    OftenBits x (inv (crown (cap w C S))) (cap w C S) := by
  intro n
  obtain ⟨k,lo,s⟩ := h.reverse.maximum n
  refine ⟨k,lo,?_⟩
  intro j le
  have f := congrArg Bool.not (s _ le)
  simpa [inv] using f
lemma meet_top (h : Layout w A C R S B M L e x)
    (p : MatchBits x (a+1) (crown (cap w A R)) (cap w A R))
    (q : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S))
    (lo : a ≤ b) (hi : b+1 ≤ a+1+cap w A R) : b = a+cap w A R := by
  have zero := h.cap_two
  have bit := inv_false.mp (q.head (k := b+1) le_rfl (by omega))
  by_contra ne
  rw [p.head (by omega) (by omega)] at bit
  contradiction
lemma inv_rigid (h : Rigid x k) : Rigid (inv x) k := by
  have eq (a b : ℕ) (e : inv x a = inv x b) : x a = x b := by
    simpa [inv] using congrArg Bool.not e
  exact ⟨fun e => h.mixed (eq _ _ e),
    fun i l cp => h.border i l (fun j r => eq _ _ (cp j r)),
    fun i l a cp => h.square i l a (fun j r => eq _ _ (cp j r))⟩
theorem adjacent (h : Both w A C R S B M L) :
    Twins w A C (cap w A R) (cap w C S) ∨ Twins w C A (cap w C S) (cap w A R) := by
  obtain ⟨e,x,s⟩ := layout h
  by_contra! bad
  obtain ⟨n,none⟩ := not_forall.mp bad.1
  obtain ⟨m,none'⟩ := not_forall.mp bad.2
  obtain ⟨z,late⟩ := s.beyond (max n m)
  have ha := h.flip.cap_two
  have hc := h.cap_two
  obtain ⟨a,b,la,lb,p,q,ab,ba⟩ := s.meet h.best h.actual s.maximum (inverse_crown s)
    (crown_rigid (by omega)) (inv_rigid (crown_rigid (by omega))) (z+1)
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have r : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S) := by
        intro j le
        simpa [inv] using congrArg Bool.not (q j le)
      have pc := s.read (s.full p)
      have rc := s.reverse.read (s.reverse.full r)
      rcases le_total a b with le|le
      · have eq := meet_top s p r le ba
        subst b
        exact none ⟨_,_,_,(le_max_left _ _).trans (late.trans
          (s.strict.monotone (show z ≤ a by omega))),pc,rc⟩
      have eq := meet_top s.reverse r (by rw [inv_inv]; exact p) le ab
      subst a
      exact none' ⟨_,_,_,(le_max_right _ _).trans (late.trans
        (s.strict.monotone (show z ≤ b by omega))),rc,pc⟩
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L N a b c d t : ℤ}
  {i j k z v m : ℕ}
def Single (w : Line) (A C : Marker) (t : ℤ) : Prop :=
  (∃ u, BlockRun w A C t u 1) ∨ (∃ u, BlockRun w C A t u 1)
def Down (w : Line) (A C : Marker) (N : ℤ) : Prop :=
  ∃ a b c d i j, N ≤ a ∧ 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
def Landing (w : Line) (A C : Marker) (m : ℕ) : Prop :=
  ∃ j, 2 ≤ j ∧ Three w A C m j 1
lemma next_single (h : Both w A C R S B M L) (p : BlockRun w C A b c j)
    (q : BlockRun w A C c d k) (extra : 2 ≤ k) (s : Single w A C t)
    (lo : c ≤ t) : d ≤ t := by
  by_contra! early
  rcases s with ⟨u,r⟩|⟨u,r⟩
  · rcases lo.eq_or_lt with eq|lt
    · subst t
      have := (q.unique r).2
      omega
    have hit := r.begins
    obtain ⟨x,y,v,f,_⟩ := q
    have := (v.step h.best.toEndPair.flip).first _ lt hit
    have := f.later
    omega
  obtain ⟨_,v⟩ := r.left
  have := p.before_next q h.best.toEndPair.flip v early
  have := p.lt
  omega
lemma reach (h : Both w A C R S B M L) (p : BlockRun w A C a b i)
    (q : BlockRun w C A b c j) (large : 2 ≤ i) (big : 2 ≤ j)
    (late : L ≤ a) (start : N ≤ a) (s : Single w A C t)
    (lo : c ≤ t) (n : ℕ) (size : t-c < (n:ℤ)) :
    Down w A C N ∨ Down w C A N := by
  induction n generalizing A C R S a b c i j with
  | zero => omega
  | succ n ih =>
    have := p.lt
    have := q.lt
    obtain ⟨d,k,r⟩ := q.next h.flip (by omega)
    have := r.pos
    by_cases one : k = 1
    · subst k
      exact Or.inl ⟨a,b,c,d,i,j,start,large,big,p,q,r⟩
    have small := next_single h q r (by omega) s lo
    have := r.lt
    exact (ih h.flip q r big (by omega) (by omega) (by omega) (Or.symm s)
      small (by omega)).symm
lemma down_late (h : Both w A C R S B M L) (p : Twins w A C i j)
    (large : 2 ≤ i) (big : 2 ≤ j) (N : ℤ) : Down w A C N ∨ Down w C A N := by
  obtain ⟨a,b,c,l,u,v⟩ := p (max L N)
  obtain ⟨t,x,lo,r⟩ := run_exists h (i := 1) (by omega) (by have := h.flip.cap_two; omega) c
  exact reach h u v large big (by omega) (by omega) (Or.inl ⟨x,r⟩) lo
    ((t-c).toNat+1) (by omega)
lemma down_antitone (p : Down w A C a) (l : b ≤ a) : Down w A C b := by
  obtain ⟨x,y,u,v,k,r,e,f⟩ := p
  exact ⟨x,y,u,v,k,r,l.trans e,f⟩
lemma landing_of_down (h : Both w A C R S B M L) (p : ∀ N, Down w A C N) :
    Landing w A C (cap w A R) := by
  let P (i j : ℕ) (a : ℤ) := ∃ b c d, 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
  obtain ⟨N,warm⟩ := stable_choices (fun i a => ∃ j, P i j a) (cap w A R)
  obtain ⟨a,b,c,d,i,j,l,r,s,x,y,z⟩ := p N
  have many := warm i (x.bound h) a l ⟨j,b,c,d,r,s,x,y,z⟩
  obtain ⟨n,steady⟩ := stable_choices (P i) (cap w C S)
  obtain ⟨e,f,k,u,v,t,_,mid,p',q,r'⟩ := many n
  have live := steady k (q.bound h.flip) e f ⟨u,v,t,r,mid,p',q,r'⟩
  have triple : Three w A C i k 1 := by
    intro K
    obtain ⟨a',late,b',c',d',_,_,first_,second,third⟩ := live K
    exact ⟨a',b',c',d',late,first_,second,third⟩
  exact ⟨k,mid,triple.promote h (by omega) mid⟩
theorem landing (h : Both w A C R S B M L) :
    Landing w A C (cap w A R) ∨ Landing w C A (cap w C S) := by
  have both (N : ℤ) : Down w A C N ∨ Down w C A N := by
    rcases adjacent h with p|p
    · exact down_late h p h.flip.cap_two h.cap_two N
    exact (down_late h.flip p h.cap_two h.flip.cap_two N).symm
  by_cases first_ : ∀ N, Down w A C N
  · exact Or.inl (landing_of_down h first_)
  obtain ⟨n,none⟩ := not_forall.mp first_
  apply Or.inr
  apply landing_of_down h.flip
  intro N
  rcases both (max n N) with l|r
  · exact (none (down_antitone l (by omega))).elim
  exact down_antitone r (by omega)
theorem Landing.extreme (p : Landing w A C (cap w A R))
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z) :
    z = 1 ∨ z = cap w A R := by
  obtain ⟨j,big,v⟩ := p
  rcases best.le.eq_or_lt with eq|lt
  · exact Or.inr eq
  have q := v.first.extend h best big
  exact Or.inl (q.unique_descent v h lt big (by have := h.flip.cap_two; omega) big).2
theorem no_both_interior (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) z) (q : Preferred w C A (cap w C S) v)
    (zp : 2 ≤ z) (zl : z < cap w A R) (vp : 2 ≤ v) (vl : v < cap w C S) : False := by
  rcases landing h with a|b
  · have := a.extreme h p
    omega
  have := b.extreme h.flip q
  omega
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l z v : ℕ}
structure Peel (w : Line) (A C : Marker) (i v z k : ℕ) : Prop where
  different : k ≠ z
  seen : SeenRuns w A C [k,v,z,v,z,v,i]
  fragment : ∃ d, SplitLeft w A C z k d ∧ Remnant w A C i z d
lemma Peel.injective (p : Peel w A C i v z k) (q : Peel w A C j v z k)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z) : i = j := by
  obtain ⟨_,u,r⟩ := p.fragment
  obtain ⟨_,s,t⟩ := q.fragment
  exact r.unique t h le hi u s
lemma Peel.full (p : Peel w A C i v z k) :
    ∃ d, SplitLeft w A C z k d ∧ A.len+1 ≤ d := by
  obtain ⟨_,u,r⟩ := p.fragment
  exact ⟨_,u,r.full⟩
theorem Twins.above (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (lt : z < i) :
    ∃ k d, SeenRuns w C A [k,z,v,z,v,i] ∧ k ≠ v ∧ v ≤ k+1 ∧
      SplitLeft w C A v k d ∧ d < C.len := by
  have five := p.first_five h best other mid lt.ne'
  obtain ⟨k,q⟩ := five.choose h.flip
  have ne : k ≠ v := by
    rintro rfl
    exact q.seen.six h lt.le
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne')
  obtain ⟨lag,bound⟩ := turn.different h.flip big lt.ne'
  exact ⟨k,_,q.seen,ne,bound,turn.split h.best.toEndPair.flip,by omega⟩
lemma Twins.sixth (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    SeenRuns w C A [v,z,v,z,v,i] := by
  have five := p.first_five h best other mid lt.ne
  obtain ⟨k,q⟩ := five.choose h.flip
  by_cases ne : k = v
  · subst k
    exact q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne)
  have := (turn.shorter h.flip big lt).2
  have := q.seen.head h.flip
  omega
theorem Twins.below (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    ∃ k, Peel w A C i v z k := by
  have six := p.sixth h best other big mid top lt
  obtain ⟨k,q⟩ := six.choose h
  have ne : k ≠ z := by
    rintro rfl
    exact q.seen.six h.flip le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ := q.late_turn h best ne (short_six lt.ne v)
  exact ⟨k,ne,q.seen,_,turn.split h.best.toEndPair,turn.fragment h mid lt.le late⟩
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l : ℕ}
abbrev TopChoice (w : Line) (A C : Marker) (R : Row) :=
  Preferred w A C (cap w A R) (cap w A R)
lemma Peel.descent (p : Peel w A C i (cap w C S) (cap w A R) k)
    (h : Both w A C R S B M L) :
    Three w A C (cap w A R) (cap w C S) k ∧ k < cap w A R := by
  have := p.seen.head h
  have := p.different
  exact ⟨p.seen.triple h,by omega⟩
lemma Peel.answers (p : Peel w A C i (cap w C S) (cap w A R) k)
    (q : Peel w A C j (cap w C S) (cap w A R) l)
    (h : Both w A C R S B M L) (le : i ≤ cap w A R) (hi : j ≤ cap w A R) : i = j := by
  obtain ⟨x,a⟩ := p.descent h
  obtain ⟨y,b⟩ := q.descent h
  have := (x.unique_descent y h a h.cap_two b h.cap_two).2
  subst l
  exact p.injective q h le hi
section
variable (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S)
include h p q
lemma top_answer (r : Twins w A C i (cap w C S)) (lt : i < cap w A R) :
    ∃ k, Peel w A C i (cap w C S) (cap w A R) k :=
  r.below h p q h.flip.cap_two h.cap_two rfl lt
lemma cap_two_of_one (r : Twins w A C 1 (cap w C S)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,a⟩ := top_answer h p q r (by omega)
  obtain ⟨_,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  have := a.answers b h (by omega) (by omega)
  omega
lemma cap_two_of_landing (a : Landing w A C (cap w A R)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,big,r⟩ := a
  obtain ⟨k,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  obtain ⟨s,lt⟩ := b.descent h
  have eq := (s.unique_descent r h lt h.cap_two (by omega) big).2
  subst k
  exact ne (cap_two_of_one h p q (s.last.extend_top h.flip q).last)
theorem both_caps : cap w A R = 2 ∧ cap w C S = 2 := by
  have := h.flip.cap_two
  have := h.cap_two
  rcases landing h with a|b
  · have eq := cap_two_of_landing h p q a
    exact ⟨eq,cap_two_of_one h.flip q p
      (follows_two h.flip p eq (by omega) (by omega) h.flip.cap_two)⟩
  have eq := cap_two_of_landing h.flip q p b
  exact ⟨cap_two_of_one h p q (follows_two h q eq (by omega) (by omega) h.cap_two),eq⟩
theorem singleton_split :
    cap w A R = 2 ∧ ∃ d, SplitLeft w A C 2 1 d ∧ A.len+1 ≤ d := by
  obtain ⟨left,right⟩ := both_caps h p q
  have twin : Twins w A C 1 (cap w C S) :=
    follows_two h q right (by omega) (by omega) h.cap_two
  obtain ⟨k,s⟩ := top_answer h p q twin (by omega)
  have := s.different
  have := s.seen.head h
  have eq : k = 1 := by omega
  subst k
  have r := s.full
  rw [left] at r
  exact ⟨left,r⟩
end
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating F3Trace
namespace Projection
structure Wire (w : Line) (A C : Marker) (R : Row) (s d : ℤ) : Prop where
  two : cap w A R = 2
  level : Higher w A C 1 2 s
  room : A.len+1 ≤ d
  fixed : ∀ {a b}, BlockRun w A C a b 2 → d = b-a-s
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u : ℤ}
  {i : ℕ}
lemma wire (h : Both w A C R S B M L) (l : TopChoice w A C R) (r : TopChoice w C A S) :
    ∃ s d, Wire w A C R s d := by
  obtain ⟨two,d,⟨a,b,s,z,price,eq⟩,full⟩ := singleton_split h l r
  refine ⟨s,d,two,price,full,?_⟩
  intro c e g
  have := (z.literal h.best.toBestPair g).1
  omega
namespace Wire
variable (v : Wire w A C R s d)
include v
lemma compare (g : BestPair w A C) (single_ : BlockRun w A C a b 1)
    (double_ : BlockRun w A C t u 2) :
    0 ≤ s ∧ Block w w a t s ∧ w (t+s) = 2 := by
  obtain ⟨_,_,h,_,one⟩ := single_
  obtain ⟨_,_,q,_,two⟩ := double_
  have f := v.level.at_tours g h q one two
  exact ⟨f.nn,f.common,f.low⟩
lemma common (g : BestPair w A C) (one : BlockRun w A C a b 1)
    (other : BlockRun w A C t u 1) :
    ∃ k, 0 < k ∧ w (a+s-k) = 2 ∧ Tail w w (a+s) (t+s) k := by
  obtain ⟨x,f,p,_,lo⟩ := one
  obtain ⟨_,_,q,_,hi⟩ := other
  obtain ⟨_,_,_,_,_,_,_,r,_,eq,_⟩ := v.level
  have fork := v.level.at_tours g p r lo eq
  have := fork_after_switch g p r fork
  have := fork.bound
  have := p.out.later
  have same := (same_tour g p q (lo.trans hi.symm)).2
  refine ⟨a+s-x+1,by omega,?_,((same.sub (show s ≤ f-a by omega)).tail.sub (by omega))⟩
  rw [show a+s-(a+s-x+1) = x-1 by omega]
  exact p.out.hit.low g.left
lemma identify (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p t B) (one : Alternating.tally w A a b = 1) :
    t = s ∧ Alternating.tally w A (a-p) f = 2 := by
  have high := q.higher
  rw [one] at high
  have := high.ne h.best.toBestPair
  have := tour_pos q.prior
  have bound := h.flip.upper q.prior.back
  rw [← tour_tally q.prior] at bound
  have := v.two
  have eq : Alternating.tally w A (a-p) f = 2 := by omega
  rw [eq] at high
  exact ⟨high.unique v.level h.best.toBestPair,eq⟩
end Wire
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
def runCode (x : ℕ → Bool) (y : ℕ → ℕ) (i : ℕ) : Bool × Bool :=
  (x i,decide (y i = 1))
def due (e : ℕ → ℤ) (x : ℕ → Bool) (s : Bool → ℤ) (i : ℕ) := e i+s (x i)
def oldCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)
structure Signed (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (y : ℕ → ℕ) (s d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, RunLine w A C L e x y where
  fees : ∀ b, Wire w (tag A C b) (tag C A b) (side R S b) (s b) (d b)
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
lemma signed_line (h : Both w A C R S B M L) (p : TopChoice w A C R) (q : TopChoice w C A S) :
    ∃ e x y s d, Signed w A C R S B M L e x y s d := by
  obtain ⟨e,x,y,r⟩ := run_line h
  obtain ⟨a,b,l⟩ := wire h p q
  obtain ⟨c,f,t⟩ := wire h.flip q p
  refine ⟨e,x,y,side a c,side b f,h,r,?_⟩
  intro v
  cases v
  · exact l
  exact t
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h
lemma number (i : ℕ) : y i = 1 ∨ y i = 2 := by
  have := (h.step i).pos
  have := (h.step i).bound (on_side h.toBoth (x i))
  have := (h.fees (x i)).two
  omega
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.step i).begins.low (on_side h.toBoth (x i)).best.right
lemma spells : Spells w e (runCode x y) := by
  intro a b eq
  have label : x a = x b := congrArg Prod.fst eq
  have bit : decide (y a = 1) = decide (y b = 1) := congrArg Prod.snd eq
  have same : y a = y b := by
    rcases h.number a with l|l <;> rcases h.number b with r|r <;> simp [l,r] at bit ⊢
  have left := h.step a
  rw [same,label] at left
  exact left.literal (on_side h.toBoth (x b)).best.toBestPair (h.step b)
lemma from_one (label : x i = x j) (one : y i = 1) (two : y j = 2) :
    Lower w e (due e x s) i j := by
  have l := h.step i
  have r := h.step j
  rw [one] at l
  rw [two,← label] at r
  obtain ⟨nn,cp,low⟩ := (h.fees _).compare (on_side h.toBoth (x i)).best.toBestPair l r
  have eq : due e x s i-e i = s (x i) := by unfold due; omega
  exact ⟨by omega,by rwa [eq],by rwa [eq]⟩
lemma differs (ip : 0 < i) (jp : 0 < j) (prev : runCode x y (i-1) = runCode x y (j-1))
    (ne : runCode x y i ≠ runCode x y j) :
    (y i = 1 ∧ Lower w e (due e x s) i j) ∨ (y j = 1 ∧ Lower w e (due e x s) j i) := by
  have bits : x (i-1) = x (j-1) := congrArg Prod.fst prev
  have label : x i = x j := by
    have a := h.next (i-1)
    have b := h.next (j-1)
    rw [Nat.sub_add_cancel ip,bits] at a
    rw [Nat.sub_add_cancel jp] at b
    exact a.trans b.symm
  have count : y i ≠ y j := by
    intro eq
    apply ne
    unfold runCode
    rw [label,eq]
  rcases h.number i with l|l
  · exact Or.inl ⟨l,h.from_one label l (by have := h.number j; omega)⟩
  have r : y j = 1 := by have := h.number j; omega
  exact Or.inr ⟨r,h.from_one label.symm r l⟩
lemma common (a : y i = 1) (b : y j = 1) (label : x i = x j) :
    due e x s i-e i = due e x s j-e j ∧
    ∃ k, 0 < k ∧ w (due e x s i-k) = 2 ∧ Tail w w (due e x s i) (due e x s j) k := by
  have l := h.step i
  have r := h.step j
  rw [a] at l
  rw [b,← label] at r
  unfold due
  rw [← label]
  exact ⟨by omega,(h.fees _).common (on_side h.toBoth (x i)).best.toBestPair l r⟩
end Signed
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating F3Trace
namespace Projection
structure Origin (w : Line) (A C : Marker) (B L a s d t : ℤ) : Prop where
  earlier : t < a
  edge : ∃ u, Direct w A C t u
  marked : ∀ {c i}, L ≤ c → BlockRun w A C c t i → i = 1 ∧ c-C.len < t-d
  exit : ∃ p, ExitAt w (a+s) p ∧ 2*B ≤ a+s-3*p ∧ a+s-3*p = t-d
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u N : ℤ}
  {i : ℕ}
namespace Wire
lemma copy_edge (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f) (room : A.len+1 ≤ u-(a-p)-s) :
    Direct w A C (u-2*p) (f-2*p) := by
  have := q.raw.before
  have := q.raw.fork.nn
  have := h.best.left.pos
  have := last.later
  have pat := q.raw.endpoint.least.1.2
  have l := pat.tail (i := f-2*p) (h := f-u+A.len) (by omega) (by omega)
  have r := pat.tail (i := f-p) (h := f-u+A.len) (by omega) (by omega)
  rw [show f-2*p+p = f-p by omega] at l
  rw [sub_add_cancel] at r
  have cp := (l.trans r).flip
  have move := (Edge.of_change last.toChange).copy h.best.toEndPair cp
    (by change f-(f-u+A.len) ≤ u-A.len; omega) le_rfl
  rw [show f-2*p-(f-u) = u-2*p by omega,show f-2*p-(f-f) = f-2*p by omega] at move
  exact move.direct h.ready (by omega)
variable (v : Wire w A C R s d)
include v
lemma origin (h : Both w A C R S B M L) (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f)
    (two : Alternating.tally w A (a-p) f = 2) : Origin w A C B L a s d (u-2*p) := by
  have r : BlockRun w A C (a-p) u 2 := ⟨_,_,q.prior,last,two⟩
  have := h.actual.bp
  have := h.base
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.before
  have := last.later
  have eq := v.fixed r
  have := v.room
  have := h.best.left.pos
  refine ⟨by omega,⟨_,copy_edge h q late last (by omega)⟩,?_,
    p,q.raw.endpoint,by omega,by omega⟩
  intro c i lc old
  have restore : Restored w (u-2*p) u d := by
    have raw := q.raw.endpoint.least.1
    have low := q.raw.fork.low
    rw [show d = u-2*p-(a+s-3*p) by omega]
    exact restoreBefore (t := a+s-3*p) h.actual (by omega)
      (p := p) (by rwa [sub_add_cancel])
      (by rwa [show a+s-3*p+2*p = a-p+s by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have one : i = 1 := by
    have := old.pos
    by_contra ne
    obtain ⟨cp,lo⟩ := r.longtail old h (by omega) lc (by omega) q.prior.out
    have := restore.le cp.flip lo
    have := q.now.out.unique h.best.toBestPair.flip q.prior.out
    have := fork_after_switch h.best.toBestPair q.now q.prior q.raw.fork
    omega
  have := (old.sharp r h (by omega) restore.copy).1
  exact ⟨one,by omega⟩
theorem supply (h : Both w A C R S B M L) (N : ℤ) :
    ∃ T, ∀ {a u}, T ≤ a → BlockRun w A C a u 1 →
      ∃ t, N < t-d ∧ Origin w A C B L a s d t := by
  obtain ⟨T,give⟩ := run_pay h N
  refine ⟨T,?_⟩
  rintro a u late ⟨x,b,r,_,one⟩
  obtain ⟨f,y,p,j,q,hi⟩ := give late r one (by decide) v.two.ge v.level
  obtain ⟨same,two⟩ := v.identify h q one
  subst j
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.copied.later
  obtain ⟨z,_,last⟩ := q.prior.endLeg h.ready.flip (by omega)
  have eq := v.fixed (a := a-p) (b := z) ⟨_,_,q.prior,last,two⟩
  exact ⟨_,by omega,v.origin h q (by omega) last two⟩
end Wire
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open OMA.F1.EventWidth
variable {α β : Type} {w : Line} {e t src : ℕ → ℤ} {x : ℕ → α}
  {pay : ℕ → Prop} {kind : ℕ → β} {B M : ℤ} {n : ℕ}
lemma Spells.no_cube (h : Spells w e x) (act : Actual w B M)
    (step : StrictMono e) (start : B ≤ e 0)
    (low : ∀ i, w (e i-1) = 2) (N : ℕ) : NoCube x N := by
  intro a _ p pos same
  have span (r : ℕ) (le : r ≤ 2*p) :
      e (a+r)-e a = e (a+r+p)-e (a+p) ∧
      Tail w w (e (a+r)) (e (a+r+p)) (e (a+r)-e a) := by
    have old : PastEq x (a+r) (a+r+p) r := by
      intro i hi
      rw [show a+r-(i+1) = a+(r-(i+1)) by omega,
        show a+r+p-(i+1) = a+(r-(i+1))+p by omega]
      exact same _ (by omega)
    have pair := h.past (by omega) (by omega) old
    rwa [show a+r-r = a by omega,show a+r+p-r = a+p by omega] at pair
  obtain ⟨both,cp⟩ := span (2*p) le_rfl
  have one := (span p (by omega)).1
  rw [show a+p+p = a+2*p by omega] at one
  have := step (show a < a+p by omega)
  have := step.monotone (Nat.zero_le a)
  have := act.bp
  have cube : CuAt w (e (a+2*p+p)-1) (e (a+p)-e a) := by
    refine ⟨by omega,?_⟩
    intro j l r
    by_cases first_ : j = e a-1
    · rw [first_,show e a-1+(e (a+p)-e a) = e (a+p)-1 by omega,low,low]
    have eq := cp (j-e (a+2*p)) (by omega) (by omega)
    rwa [show e (a+2*p)+(j-e (a+2*p)) = j by omega,
      show e (a+2*p+p)+(j-e (a+2*p)) = j+(e (a+p)-e a) by omega] at eq
  have := act.force _ _ (by omega) (by omega) cube
  have := low (a+2*p+p)
  omega
structure Ledger (w : Line) (e t src : ℕ → ℤ) (x : ℕ → α) (kind : ℕ → β)
    (pay : ℕ → Prop) (B : ℤ) (n : ℕ) : Prop where
  step : StrictMono e
  start : B ≤ e 0
  spell : Spells w e x
  low : ∀ i, w (e i-1) = 2
  issue : ∀ a ≥ n, pay a → ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i
  differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
    (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)
  same : ∀ a b, n ≤ a → n ≤ b → pay a → pay b → kind a = kind b →
    t a-e a = t b-e b ∧ ∃ d, 0 < d ∧ w (t a-d) = 2 ∧ Tail w w (t a) (t b) d
theorem Ledger.impossible [Fintype α] (h : Ledger w e t src x kind pay B n)
    (v : Actual w B M) : False := by
  classical
  have one (a : ℕ) (lower : n ≤ a) (hit : pay a) :
      ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i := by
    exact h.issue _ lower hit
  choose! f bill using one
  apply OMA.F1.EventWidth.paid (f := f) (h.spell.no_cube v h.step h.start h.low n) pay
  · intro a ha pa
    have u := (bill a ha pa).2
    exact ⟨u.prior,u.occupied⟩
  · intro a ha b hb pa pb eq
    obtain ⟨left,u⟩ := bill a ha pa
    obtain ⟨right,z⟩ := bill b hb pb
    rw [eq] at left u
    obtain ⟨len,d,lo,low,same⟩ := h.same a b ha hb pa pb (left.trans right.symm)
    obtain ⟨p,r,late,start⟩ := u.exit
    obtain ⟨q,g,_,other⟩ := z.exit
    have := r.same_tail g v late (start.trans other.symm) lo low same
    exact h.step.injective (by omega)
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  by_contra ne
  have prev : x (a-1) = x (b-1) := past 0 (by omega)
  rcases h.differs a b (by omega) (by omega) prev ne with ⟨pa,l⟩|⟨pb,l⟩
  · exact (bill a (by omega) pa).2.conflict v h.step h.start h.spell past
      (by omega) (by omega) (sa pa) l
  exact (bill b (by omega) pb).2.conflict v h.step h.start h.spell past.symm
    (by omega) (by omega) (sb pb) l
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def RunAt (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n : ℕ) : Prop :=
  ∃ c, LiveSpan w A C (e i) c ∧ depth w A (e i) c = n+1
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {i j k n m t : ℕ}
lemma RunAt.unique (x : RunAt w A C e i n) (y : RunAt w A C e i m) : n = m := by
  obtain ⟨c,u,h⟩ := x
  obtain ⟨d,v,k⟩ := y
  have eq := u.1.toNextEnd.unique v.1.toNextEnd
  subst d
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run (i : ℕ) : ∃ n, RunAt w A C e i n := by
  obtain ⟨c,q⟩ := h.best.oftenC.next (e i)
  have u : LiveSpan w A C (e i) c :=
    h.ready.ac ((h.late i).trans q.later.le) ⟨q,(h.step i).start⟩
  have := depth_pos u
  exact ⟨depth w A (e i) c - 1,c,u,by omega⟩
lemma run_bound (p : RunAt w A C e i n) : n < cap w A R := by
  obtain ⟨_,u,dep⟩ := p
  have := h.toBoth.flip.upper u
  omega
lemma run_zero : RunAt w A C e i 0 ↔ 0 < counts w C e i := by
  constructor
  · rintro ⟨c,u,eq⟩
    by_contra! bad
    obtain ⟨d,s⟩ := h.zero (i := i) (by omega)
    have : d = c := s.span.1.toNextEnd.unique u.1.toNextEnd
    subst d
    have := depth_pos s.piece
    have := depth_step s
    omega
  intro positive
  obtain ⟨c,v⟩ := h.positive positive
  exact ⟨c,v.out.span,depth_one v.out h.best.toEndPair.flip⟩
lemma run_step : RunAt w A C e i (n+1) ↔
    counts w C e i = 0 ∧ RunAt w A C e (i+1) n := by
  constructor
  · intro p
    have z : counts w C e i = 0 := by
      by_contra! bad
      have := p.unique (h.run_zero.mpr (by omega))
      omega
    obtain ⟨c,s⟩ := h.zero z
    obtain ⟨d,u,eq⟩ := p
    have : d = c := u.1.toNextEnd.unique s.span.1.toNextEnd
    subst d
    have := depth_step s
    exact ⟨z,c,s.piece,by omega⟩
  rintro ⟨z,d,u,eq⟩
  obtain ⟨c,s⟩ := h.zero z
  have : d = c := u.1.toNextEnd.unique s.piece.1.toNextEnd
  subst d
  have := depth_step s
  exact ⟨c,s.span,by omega⟩
lemma run_tail (p : RunAt w A C e i n) (le : k ≤ n) :
    RunAt w A C e (i+k) (n-k) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    have v := ih (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at v
    exact (h.run_step.mp v).2
lemma run_full (allSelf : ∀ j, j < n → counts w C e (i+j) = 0)
    (end_ : RunAt w A C e (i+n) m) : RunAt w A C e i (m+n) := by
  induction n generalizing m with
  | zero => exact end_
  | succ n ih =>
    have v := (h.run_step (i := i+n) (n := m)).mpr ⟨allSelf n (by omega),end_⟩
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (fun j hj => allSelf j (by omega)) v
lemma run_label (x : RunAt w A C e i (n+1)) (y : RunAt w A C e j (n+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s⟩ := h.zero (h.run_step.mp x).1
  obtain ⟨d,v⟩ := h.zero (h.run_step.mp y).1
  obtain ⟨a,p,dp⟩ := x
  obtain ⟨b,q,dq⟩ := y
  have : a = c := p.1.toNextEnd.unique s.span.1.toNextEnd
  subst a
  have : b = d := q.1.toNextEnd.unique v.span.1.toNextEnd
  subst b
  have := depth_step s
  have := depth_step v
  have front := (depth_eq h.best.toBestPair.flip s.span v.span).mp (by omega)
  have back := (depth_eq h.best.toBestPair.flip s.piece v.piece).mp (by omega)
  unfold spanLabel
  omega
lemma run_again (p : RunAt w A C e i n) (N : ℕ) :
    ∃ j, N ≤ j ∧ RunAt w A C e j n := by
  obtain ⟨c,u,dep⟩ := p
  obtain ⟨d,late,cp⟩ := u.2 (e N+(c-e i))
  have v := u.1.transfer h.best.toEndPair cp
  obtain ⟨j,le,eq⟩ := h.locateA (i := N) v.fromA (by omega)
  have := u.1.later
  have := h.late N
  have s := h.ready.ac (by omega) v
  rw [← eq] at s
  exact ⟨j,le,d,s,((depth_eq h.best.toBestPair.flip s u).mpr (by omega)).trans dep⟩
lemma repeat_self (z : ∀ j, j < n → counts w C e (i+j) = 0) :
    Often (spanLabel e) (fun j => spanLabel e (i+j)) n := by
  obtain ⟨m,end_⟩ := h.run (i+n)
  have x := h.run_full z end_
  intro N
  obtain ⟨a,le,y⟩ := h.run_again x N
  refine ⟨a,le,?_⟩
  intro j lt
  have u := h.run_tail y (k := j) (by omega)
  have v := h.run_tail x (k := j) (by omega)
  rw [show m+n-j = m+n-j-1+1 by omega] at u v
  exact h.run_label u v
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t u : ℤ} {i j k m n z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run_count (p : BlockRun w C A (e i) t m) : counts w C e i = m := by
  obtain ⟨c,d,v,_,eq⟩ := p
  have stop := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  unfold counts
  rwa [stop]
lemma run_span (p : BlockRun w C A (e i) t m) (q : BlockRun w A C t u n) :
    e (i+n) = u ∧ ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨a,b,v,first_,_⟩ := p
  obtain ⟨x,y,s,last,len⟩ := q
  have atB := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  have eq := first_.toNextEnd.unique s.out.toNextEnd
  subst x
  subst b
  have le := tour_inside s last
  obtain ⟨j,lo,atJ⟩ := h.locateA last.fromA le
  have self (k : ℕ) (lk : i+1 ≤ k) (kj : k < j) : counts w C e k = 0 := by
    by_contra! bad
    obtain ⟨d,r⟩ := h.positive (i := k) (by omega)
    have sub := h.strict.monotone lk
    have high := h.strict kj
    have step := r.out.later
    have before := s.back.1.first _ (by omega) r.out.hit
    have := last.later
    exact r.out.empty u (by omega) (by omega) last.fromA
  have run : RunAt w A C e (i+1) (n-1) := by
    rw [tour_tally s] at len
    exact ⟨y,s.back,by have := depth_pos s.back; omega⟩
  have tail : RunAt w A C e j 0 := by
    unfold RunAt
    rw [atJ]
    exact ⟨y,last.span,depth_one last h.best.toEndPair.flip⟩
  have r := h.run_full (i := i+1) (n := j-(i+1)) (m := 0)
    (fun k lk => self _ (by omega) (by omega))
    (by rwa [show i+1+(j-(i+1)) = j by omega])
  have unique := run.unique r
  have := tour_pos s
  have sj : i+n = j := by omega
  rw [sj]
  exact ⟨atJ,fun r l k => self _ (by omega) (by omega)⟩
lemma read_three (p : Three w C A m n z) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = m ∧ counts w C e (i+n) = z ∧
      ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨t,u,a,b,lo,v,r,s⟩ := p (e N)
  obtain ⟨i,hi,eq⟩ := h.locateA v.begins lo
  subst t
  obtain ⟨atA,zero⟩ := h.run_span v r
  subst a
  exact ⟨i,hi,h.run_count v,h.run_count s,zero⟩
end Stream
lemma three_top (h : Both w A C R S B M L) (sw : Switches w A C)
    (best : Preferred w C A (cap w C S) z) (zp : 2 ≤ z) (hi : z < cap w C S) :
    Three w C A (cap w C S) (cap w A R) z := by
  obtain ⟨i,r⟩ := preferred_exists h
  have one := (r.one_iff h).mpr sw
  subst i
  have big := h.flip.cap_two
  have hc := h.cap_two
  rcases adjacent h with p|p
  · have q := follows h best big le_rfl
    have e := (p.extend h r hc).unique_descent (q.extend h r zp) h (by omega) hc (by omega) zp
    omega
  exact p.extend h.flip best big
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v : ℕ} (h : Stream w A C R S B M L e)
include h
lemma before_zero (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) : 0 < counts w C e (i-1) := by
  by_contra! bad
  obtain ⟨n,r⟩ := h.run (i+1)
  have cur := h.run_step.mpr ⟨z,r⟩
  have prev : RunAt w A C e (i-1) (n+1+1) :=
    h.run_step.mpr ⟨by omega,by rwa [Nat.sub_add_cancel ip]⟩
  have := h.run_bound prev
  omega
lemma single_after (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) (p : 0 < counts w C e (i+1))
    (q : 0 < counts w C e (i+2)) :
    ∃ a b, e (i-1) ≤ a ∧ BlockRun w A C a (e (i+1)) 2 ∧
      BlockRun w C A (e (i+1)) b (counts w C e (i+1)) ∧
      BlockRun w A C b (e (i+2)) 1 := by
  obtain ⟨_,before⟩ := h.positive (h.before_zero two ip z)
  rw [Nat.sub_add_cancel ip] at before
  obtain ⟨a,l,first_⟩ := before.endLeg h.ready (h.late _)
  obtain ⟨c,s⟩ := h.zero z
  obtain ⟨x,v⟩ := h.positive p
  obtain ⟨b,_,last⟩ := v.endLeg h.ready (h.late _)
  obtain ⟨y,r⟩ := h.positive q
  have eq := s.piece.1.toNextEnd.unique v.out.toNextEnd
  subst c
  have start : Tour w C A a x (e i) := ⟨first_,s.span⟩
  have final_ : Tour w C A b y (e (i+2)) := ⟨last,r.out.span⟩
  refine ⟨a,b,before.out.later.le.trans l,⟨_,_,start,v.out,?_⟩,⟨_,_,v,last,rfl⟩,
    ⟨_,_,final_,r.out,?_⟩⟩
  · rw [tour_tally start]
    rw [depth_step s,depth_one v.out h.best.toEndPair.flip]
  rw [tour_tally final_]
  exact depth_one r.out h.best.toEndPair.flip
theorem ban_single (two : cap w A R = 2) (ref : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) :
    ∃ N, ∀ i, N ≤ i → counts w C e i = 0 → counts w C e (i+1) = k →
      0 < counts w C e (i+2) → False := by
  by_contra! bad
  have alt : Three w A C 2 k 1 := by
    intro T
    obtain ⟨j,lo⟩ := h.beyond T
    obtain ⟨i,l,z,p,q⟩ := bad (j+1)
    obtain ⟨a,b,u,x,y,r⟩ := h.single_after two (by omega : 0 < i) z (by omega) q.1
    rw [p] at y
    exact ⟨_,_,_,_,lo.trans ((h.strict.monotone (by omega)).trans u),x,y,r⟩
  have := alt.unique_descent ref h.toBoth (by decide) (by omega) (by decide) vp
  omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
def segment (D : Marker) (e : ℕ → ℤ) (i n : ℕ) : Marker :=
  ⟨e (i+n),e (i+n)-e i+D.len⟩
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t : ℤ} {i j k m n r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma interval_length (i n : ℕ) : e (i+n)-e i ≤ ↑n*(2*B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (h.bounds (h.step (i+n)) (h.late _)).2
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    omega
lemma live_segment (D : Marker) (n : ℕ) :
    ∃ N, ∀ i, N ≤ i → (segment D e i n).recurs w := by
  obtain ⟨m,supply⟩ := h.actual.recurrent_tail (↑n*(2*B)+D.len)
  obtain ⟨N,l⟩ := h.beyond m
  refine ⟨N,?_⟩
  intro i lo
  have := h.interval_length i n
  exact supply (e (i+n)) (l.trans (h.strict.monotone (by omega)))
    (e (i+n)-e i+D.len) (by omega)
lemma segment_step (span : A.len ≤ D.len) (cp : (segment D e i n).ends w t) (lt : r < n) :
    ReturnTo w A (t-(e (i+n)-e (i+r))) (t-(e (i+n)-e (i+(r+1)))) := by
  have lo := h.strict.monotone (show i ≤ i+r by omega)
  have hi := h.strict.monotone (show i+r+1 ≤ i+n by omega)
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at cp
  have sub := cp.back (k := e (i+n)-e (i+r+1)) (by omega)
  rw [show e (i+n)-(e (i+n)-e (i+r+1)) = e (i+r+1) by omega] at sub
  have turn := returnCopy (h.step (i+r)) (sub.sub (by omega))
  rw [show t-(e (i+n)-e (i+r+1))-(e (i+r+1)-e (i+r)) = t-(e (i+n)-e (i+r)) by omega,
    Nat.add_assoc i r 1] at turn
  exact turn
theorem read_segment (span : A.len ≤ D.len) (start : D.ends w (e i))
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ e j = t-(e (i+n)-e i) ∧ D.ends w (e j) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  have le := h.strict.monotone (show i ≤ i+n by omega)
  have len := h.best.left.pos
  have first_ := cp
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at first_
  change e 1+(e (i+n)-e i+D.len) ≤ t at late
  have mark := start.copy first_ (by omega) le
  have hit := (h.step i).start.copy first_ (by omega) le
  obtain ⟨j,lo,eq⟩ := h.locateA hit (i := 1) (by omega)
  have match_ (k : ℕ) (small : k ≤ n) :
      e (j+k) = t-(e (i+n)-e (i+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have u := (h.step (j+k)).toNextEnd
      rw [ih (by omega)] at u
      exact u.unique (h.segment_step span cp small).toNextEnd
  refine ⟨j,by omega,by simpa using match_ n le_rfl,eq,by rwa [eq],?_⟩
  intro r hi
  have back := match_ r hi.le
  have next := match_ (r+1) hi
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  apply h.count_unique
  unfold spanLabel
  omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u : ℤ} {i j k m n : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma return_mark (hit : E.ends w (e i)) (clean : Clean w A E)
    (v : HighMark w A C D e k) (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (pos : e i-E.len < t) (stop : t < e (i+n)) (atT : D.ends w t) : t = e i := by
  rcases lt_trichotomy t (e i) with lt|eq|gt
  · exact False.elim <| (not_le_of_gt pos) (clean.2.2 _ _ hit (v.atA atT) lt)
  · exact eq
  obtain ⟨j,lo,atJ⟩ := h.index (v.atA atT) gt
  have short := h.strict.lt_iff_lt.mp (atJ.trans_lt stop)
  have high := (v.level j).mp (by rwa [atJ])
  have := low (j-i) (by omega)
  rw [show i+(j-i) = j by omega] at this
  omega
lemma return_hard (v : HighMark w A C D e k) (pos : 0 < n)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      ¬ D.ends w (e j)) : LateWord w (segment A e i n) := by
  have end_ : i+(n-1)+1 = i+n := by omega
  have len := v.room h.toTrace term.ge
  rw [end_] at len
  have le := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have pa := h.best.left.pos
  refine late_clean v.hard live (by change D.len ≤ e (i+n)-e i+A.len; omega)
    (by change D.ends w (e (i+n)); rw [← end_]; exact (v.level _).mpr term.ge)
    (e 1+(segment A e i n).len) ?_
  intro t u late cp hit lt
  by_contra! bad
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start cp late
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab r (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at bad
  have atU := h.return_mark first_ h.best.left.clean v lo (by omega) (by omega) hit
  exact ban j l lab (by rwa [← atU])
theorem return_crest (pos : 0 < n) (kp : 0 < k)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      counts w C e (j-1) < k) : k = cap w C S := by
  have bound : k ≤ cap w C S := term ▸ h.count_bound (i+(n-1))
  obtain ⟨D,v⟩ := h.high_mark kp bound
  have base (j : ℕ) (jp : 0 < j)
      (lab : ∀ r < n, counts w C e (j+r) = counts w C e (i+r)) : ¬ D.ends w (e j) := by
    intro hit
    have low' := ban j jp lab
    exact (not_le_of_gt low') ((v.level _).mp (by rwa [Nat.sub_add_cancel jp]))
  have hard := h.return_hard v pos term live low base
  obtain ⟨E,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  have span := p.span
  have ppos := hard.pos
  obtain ⟨t,u,lt,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e 1+(segment A e i n).len)
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start raw lt
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have end_ : j+(n-1)+1 = j+n := by omega
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by rwa [end_,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < cap w C S := by
    intro r small
    rw [lab _ (by omega)]
    exact (low _ small).trans_le bound
  change t-(e (i+n)-e i+A.len) < u at ut
  have atJ := h.return_mark first_ h.best.left.clean p lo (by omega) (by omega) atU
  have high := (p.level (j-1)).mp (by rwa [Nat.sub_add_cancel l,← atJ])
  have := ban j l lab
  omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
structure Valley (w : Line) (C D : Marker) (e : ℕ → ℤ) (i n k : ℕ) : Prop where
  length : 2 ≤ n
  live : (segment D e i n).recurs w
  head : D.ends w (e i)
  peak : counts w C e (i+(n-1)) = k
  dip : ∀ r, r+1 < n → counts w C e (i+r) < k
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u p : ℤ} {i j k m n d a b r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma valley_read (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ t-(segment D e i n).len = e j-D.len ∧
      D.ends w (e j) ∧ counts w C e (j-1) = cap w C S ∧
      counts w C e (j+(n-1)) = k ∧
      (∀ r, r+1 < n → counts w C e (j+r) < k) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  obtain ⟨j,pos,eq,start,hit,lab⟩ := h.read_segment v.clean.1 q.head cp late
  have := q.length
  have top := (v.level (j-1)).mp (by rwa [Nat.sub_add_cancel pos])
  refine ⟨j,pos,eq,?_,hit,le_antisymm (h.count_bound _) top,
    (lab _ (by omega)).trans q.peak,?_,lab⟩
  · change t-(e (i+n)-e i+D.len) = e j-D.len
    omega
  intro r l
  rw [lab r (by omega)]
  exact q.dip _ l
lemma valley_mid (jp : 0 < j) (pn : 2 ≤ n)
    (high : counts w C e (j+(n-1)) < counts w C e (j-1))
    (sq : SqAt w (e (j+n)) p) (eq : e (j+n)-p = e j) : False := by
  have short := h.short_return high
  rw [Nat.sub_add_cancel jp,show j+(n-1)+1 = j+n by omega] at short
  have lt := h.strict (show j < j+(n-1) by omega)
  have room := h.best.left.distance (h.step j).start (h.step (j+(n-1))).start lt
  have cp := sq.tail.flip
  rw [eq] at cp
  have hit := (h.step (j+(n-1))).start.copy cp (by omega) (h.strict.monotone (by omega))
  have order := h.strict (show j+(n-1) < j+n by omega)
  have bad := (h.step (j-1)).first _ (by omega) hit
  rw [Nat.sub_add_cancel jp] at bad
  omega
theorem valley_hard (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kp : 0 < k) (kl : k < cap w C S) : LateWord w (segment D e i n) := by
  obtain ⟨E,r⟩ := h.high_mark kp kl.le
  have pn := q.length
  have last := q.peak
  have suffix_ := r.room h.toTrace last.ge
  rw [show i+(n-1)+1 = i+n by omega] at suffix_
  have := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have := v.hard.pos
  have size : E.len ≤ (segment D e i n).len := by
    change E.len ≤ e (i+n)-e i+D.len
    omega
  have final_ : E.ends w (segment D e i n).stop := by
    change E.ends w (e (i+n))
    rw [show i+n = i+(n-1)+1 by omega]
    exact (r.level _).mpr last.ge
  refine ⟨q.live,r.hard.pos.trans_le size,final_.low r.hard,e 1+(segment D e i n).len,?_⟩
  intro t hi cp p sq
  by_contra! bad
  obtain ⟨j,jp,eq,origin,atJ,top,term,low,_⟩ := h.valley_read v q cp hi
  obtain ⟨_,prior⟩ := (final_.transfer cp size).square r.hard sq
  have := sq.1
  have middle := h.return_mark atJ v.clean r low (by omega) (by omega) prior
  subst t
  exact h.valley_mid jp pn (by rwa [term,top]) sq middle
lemma valley_front (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kl : k < cap w C S) (cp : (segment D e i n).ends w t)
    (late : e 1+(segment D e i n).len ≤ t) (atU : D.ends w u)
    (l : t-(segment D e i n).len < u) (s : u-D.len < t) :
    ∃ j, e j = u ∧ counts w C e j = counts w C e i := by
  obtain ⟨j,_,eq,origin,atJ,_,term,low,lab⟩ := h.valley_read v q cp late
  have pn := q.length
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have lt : u < t := by
    rcases lt_trichotomy u t with lt|same|gt
    · exact lt
    · have high := (v.level (j+(n-1))).mp (by
        rw [show j+(n-1)+1 = j+n by omega,eq,← same]
        exact atU)
      omega
    exact ((not_le_of_gt s) (v.clean.2.2 _ _ atU atT gt)).elim
  have at_ := h.return_mark atJ v.clean v (n := n)
    (fun r hr => (low r hr).trans kl) (by omega) (by omega) atU
  exact ⟨j,at_.symm,lab 0 (by omega)⟩
theorem valley_agree (v : HighMark w A C D e (cap w C S))
    (q : Valley w C D e i n k) (r : Valley w C D e j d m)
    (kp : 0 < k) (kl : k < cap w C S) (mp : 0 < m) (ml : m < cap w C S) :
    counts w C e i = counts w C e j := by
  have qh := h.valley_hard v q kp kl
  have rh := h.valley_hard v r mp ml
  have long : A.len+C.len < (segment D e i n).len+(segment D e j d).len := by
    have := v.span
    have := h.strict.monotone (show i ≤ i+n by omega)
    have := rh.pos
    change A.len+C.len < e (i+n)-e i+D.len+(segment D e j d).len
    omega
  obtain ⟨t,u,lt,lu,p,s,tu,ut⟩ := F1Rows.meet h.best qh rh long
    (e 1+max (segment D e i n).len (segment D e j d).len)
  obtain ⟨a,_,_,lo,atA,_,_,_,left⟩ := h.valley_read v q p (by omega)
  obtain ⟨b,_,_,hi,atB,_,_,_,right⟩ := h.valley_read v r s (by omega)
  have := q.length
  have := r.length
  have := v.hard.pos
  rcases le_total (e a) (e b) with le|le
  · obtain ⟨c,eq,lab⟩ := h.valley_front v q kl p (by omega) atB (by omega) (by omega)
    have := h.strict.injective eq
    subst c
    exact lab.symm.trans (right 0 (by omega))
  obtain ⟨c,eq,lab⟩ := h.valley_front v r ml s (by omega) atA (by omega) (by omega)
  have := h.strict.injective eq
  subst c
  exact (left 0 (by omega)).symm.trans lab
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {H i k d : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma reference_valley (v : HighMark w A C D e (cap w C S))
    (abc : Three w C A (cap w C S) (cap w A R) H) (hp : 0 < H) :
    ∃ i, Valley w C D e i (cap w A R) H ∧ counts w C e i = 0 := by
  obtain ⟨N,stable⟩ := h.live_segment D (cap w A R)
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three abc N
  have size := h.toBoth.flip.cap_two
  refine ⟨j+1,⟨size,stable _ (by omega),(v.level j).mpr head.ge,?_,?_⟩,
    zero 1 (by omega) (by omega)⟩
  · rwa [show j+1+(cap w A R-1) = j+cap w A R by omega]
  intro r le
  rw [Nat.add_assoc,zero _ (by omega) (by omega)]
  exact hp
theorem extended (abc : Three w C A (cap w C S) (cap w A R) H)
    (hp : 0 < H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,v⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,p,zero⟩ := h.reference_valley v abc hp
  obtain ⟨N,stable⟩ := h.live_segment D d
  obtain ⟨i,late,head,next,stop,low⟩ := live N
  have le := h.count_bound (i+d)
  by_contra ne
  have q : Valley w C D e (i+1) d k := by
    refine ⟨size,stable _ (by omega),(v.level i).mpr head.ge,?_,?_⟩
    · rwa [show i+1+(d-1) = i+d by omega]
    intro r small
    rw [Nat.add_assoc]
    exact (low _ (by omega) (by omega)).trans_lt high
  have := h.valley_agree v q p (by omega) (by omega) hp (by omega)
  omega
theorem valley (best : Preferred w C A (cap w C S) H) (sw : Switches w A C)
    (two : 2 ≤ H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  obtain ⟨i,_,_,_,stop,_⟩ := live 0
  have := h.count_bound (i+d)
  exact h.extended (three_top h.toBoth sw best two (by omega)) (by omega) high size live
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L p t : ℤ} {i j k v N : ℕ} (h : Stream w A C R S B M L e)
include h
lemma copy_last_pair (cp : (segment A e i 5).ends w t)
    (sq : SqAt w t p) (eq : t-p = e j) (start : e j = t-(e (i+5)-e i))
    (late : e (N+1)+2*(segment A e i 5).len ≤ t) :
    ∃ r, N ≤ r ∧ r+2 = j ∧ counts w C e r = counts w C e (i+3) ∧
      counts w C e (r+1) = counts w C e (i+4) := by
  have room := h.best.left.distance (h.step i).start (h.step (i+3)).start
    (h.strict (by omega))
  have := h.best.left.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  change e (N+1)+2*(e (i+5)-e i+A.len) ≤ t at late
  have short : (segment A e (i+3) 2).ends w (e j) := by
    change Tail w w (e (i+5)) t (e (i+5)-e i+A.len) at cp
    change Tail w w (e (i+5)) (e j) (e (i+5)-e (i+3)+A.len)
    rw [← eq]
    exact (cp.sub (by omega)).trans (sq.tail.flip.sub (by omega))
  obtain ⟨r,_,end_,origin,_,lab⟩ := h.read_segment le_rfl (h.step (i+3)).start short
    (by change e 1+(e (i+5)-e (i+3)+A.len) ≤ e j; omega)
  change e r = e j-(e (i+5)-e (i+3)) at origin
  have := h.strict.monotone (show N ≤ N+1 by omega)
  exact ⟨r,h.strict.le_iff_le.mp (by omega),h.strict.injective end_,
    lab 0 (by decide),lab 1 (by decide)⟩
theorem strict_five (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) :
    LateWord w (segment A e i 5) := by
  obtain ⟨N,ban⟩ := h.ban_single two down vp gt
  obtain ⟨D,v⟩ := h.high_mark (k := k) (by omega) (last ▸ h.count_bound (i+4))
  have room := v.room h.toTrace last.ge
  have := h.strict.monotone (show i ≤ i+4 by omega)
  have := h.best.left.pos
  have size : D.len ≤ (segment A e i 5).len := by
    change D.len ≤ e (i+5)-e i+A.len
    have : e (i+4+1) = e (i+5) := rfl
    omega
  have end_ : D.ends w (segment A e i 5).stop := (v.level (i+4)).mpr last.ge
  refine ⟨live,v.hard.pos.trans_le size,end_.low v.hard,e (N+1)+2*(segment A e i 5).len,?_⟩
  intro t late cp p sq
  by_contra! bad
  have := v.hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨j,_,endJ,start,hit,lab⟩ :=
    h.read_segment le_rfl (h.step i).start cp (by omega)
  obtain ⟨_,prior⟩ := (end_.transfer cp size).square v.hard sq
  have := sq.1
  have lo : ∀ r, r+1 < 5 → counts w C e (j+r) < k := by
    intro r l
    rw [lab _ (by omega)]
    exact low _ l
  change p < e (i+5)-e i+A.len at bad
  have mid := h.return_mark hit h.best.left.clean v lo (by omega) (by omega) prior
  obtain ⟨r,bound,eq,z,m⟩ := h.copy_last_pair cp sq mid start late
  have next : counts w C e j = counts w C e i := lab 0 (by decide)
  exact ban _ bound (z.trans zero) (m.trans last) (by rw [eq,next]; exact first_)
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
structure Middle (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (v : ℕ) extends Both w A C R S B M L where
  two : cap w A R = 2
  bestA : Preferred w A C (cap w A R) 2
  bestC : Preferred w C A (cap w C S) v
  high : 2 ≤ v
  short : v < cap w C S
  downA : Three w A C 2 v 1
  downC : Three w C A (cap w C S) 2 v
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}
theorem middle (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    Middle w A C R S B M L v := by
  have land : Landing w A C (cap w A R) := by
    rcases landing h with a|b
    · exact a
    have := b.extreme h.flip q
    omega
  obtain ⟨j,mid,down⟩ := land
  have edge := follows h.flip p h.cap_two le_rfl
  have other := edge.extend h.flip q h.flip.cap_two
  obtain ⟨k,_,seen,ne,bound,_,_⟩ :=
    edge.above h.flip q p big h.flip.cap_two lt
  have := seen.head h
  have := h.flip.cap_two
  have eq := (seen.triple h).unique_descent down h (by omega) big (by omega) mid
  have two : cap w A R = 2 := by omega
  have left : Preferred w A C (cap w A R) 2 := two ▸ p
  have first_ := seen.triple h
  rw [two,eq.2] at first_
  rw [two] at other
  exact ⟨h,two,left,q,big,lt,first_,other⟩
namespace Middle
variable (h : Middle w A C R S B M L v)
include h
lemma above (lt : v < i) (le : i ≤ cap w C S) :
    SeenRuns w A C [1,v,2,v,2,i] ∧ ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len := by
  have := h.high
  have p := follows h.toBoth.flip h.bestA (by omega : 2 ≤ i) le
  obtain ⟨k,d,seen,ne,_,s,small⟩ :=
    p.above h.toBoth.flip h.bestC h.bestA h.high le_rfl lt
  have := seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  exact ⟨seen,d,s,small⟩
lemma below (pos : 0 < i) (lt : i < v) : ∃ k, v < k ∧ Peel w C A i 2 v k := by
  have := h.short
  have p := follows_two h.toBoth.flip h.bestA h.two pos (by omega) le_rfl
  obtain ⟨k,r⟩ := p.below h.toBoth.flip h.bestC h.bestA h.high le_rfl h.two.symm lt
  refine ⟨k,?_,r⟩
  have ne := r.different
  by_contra! le
  have := (r.seen.triple h.toBoth.flip).unique_descent h.downC h.toBoth.flip
    (by omega) le_rfl h.short le_rfl
  omega
end Middle
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v m : ℕ} (h : Stream w A C R S B M L e)
include h
lemma same_self (a : counts w C e i = 0) (b : 0 < counts w C e (i+1))
    (c : counts w C e j = 0) (d : 0 < counts w C e (j+1)) :
    SameReturn w (e i) (e (i+1)) (e j) (e (j+1)) :=
  (h.literal.code _ _).mp (h.run_label (n := 0)
    (h.run_step.mpr ⟨a,h.run_zero.mpr b⟩) (h.run_step.mpr ⟨c,h.run_zero.mpr d⟩))
lemma before_double (ip : 0 < i) (vp : 0 < v)
    (a : counts w C e i = 0) (b : counts w C e (i+1) = v)
    (c : counts w C e (i+2) = 0) (d : counts w C e (i+3) = v)
    (r : counts w C e (i+4) = 0) (s : 0 < counts w C e (i+5)) :
    counts w C e (i-1) < v := by
  by_contra! ge
  have bp : 0 < counts w C e (i+1) := by omega
  have dp : 0 < counts w C e (i+3) := by omega
  obtain ⟨_,u⟩ := h.positive (vp.trans_le ge)
  obtain ⟨_,m⟩ := h.positive bp
  obtain ⟨_,n⟩ := h.positive dp
  obtain ⟨_,o⟩ := h.positive s
  have xy := h.same_self a bp c dp
  have yz := h.same_self c dp r s
  unfold counts at ge b d
  rw [Nat.sub_add_cancel ip] at u ge
  exact h.toBoth.ordered u m n o.out (h.late _) (h.strict (Nat.lt_succ_self _)).le
    (h.strict (Nat.lt_succ_self _)).le (h.strict (Nat.lt_succ_self _)).le
    (by omega) (by omega) xy yz
lemma read_double (seen : SeenRuns w C A [k,2,v,2,v,2,m]) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 0 ∧ counts w C e (i+1) = v ∧
      counts w C e (i+2) = 0 ∧ counts w C e (i+3) = v ∧
      counts w C e (i+4) = 0 ∧ counts w C e (i+5) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,⟨a,⟨o,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ :=
    seen (e N+14*B)
  have := r0.span h.toBoth.flip
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s0.span h.toBoth
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r0.begins (by omega)
  subst o
  obtain ⟨q0,z0⟩ := h.run_span r0 s0
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i+1,by omega,z0 1 (by omega) (by omega),h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩
theorem double_max (seen : SeenRuns w C A [k,2,v,2,v,2,m])
    (vp : 0 < v) (high : v < k) : k = cap w C S := by
  obtain ⟨N,stable⟩ := h.live_segment A 6
  obtain ⟨i,lo,a,b,c,d,r,s⟩ := h.read_double seen N
  refine h.return_crest (n := 6) (i := i) (by omega) (by omega : 0 < k) s
    (stable _ lo) ?_ ?_
  · intro x small
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact a.trans_lt (by omega)
    · exact b.trans_lt high
    · exact c.trans_lt (by omega)
    · exact d.trans_lt high
    exact r.trans_lt (by omega)
  intro j jp lab
  have kp := (lab 5 (by omega)).trans s
  exact (h.before_double jp vp ((lab 0 (by omega)).trans a) ((lab 1 (by omega)).trans b)
    ((lab 2 (by omega)).trans c) ((lab 3 (by omega)).trans d) ((lab 4 (by omega)).trans r)
    (by omega)).trans high
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {m : ℕ}
lemma prefix_6 (m : ℕ) : ShortOnly [1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 6 := r.proper
  rcases (show q = 4 by omega) with rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_7 (gt : 2 < m) : ShortOnly [2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 7 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_8 (gt : 2 < m) : ShortOnly [2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 8 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_9 (gt : 2 < m) : ShortOnly [2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 9 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_10 (gt : 2 < m) : ShortOnly [2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 10 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_11 (gt : 2 < m) : ShortOnly [2,2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 11 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 by omega) with rfl|rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 4 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}
namespace Middle
lemma to_max (h : Middle w A C R S B M L v) (pos : 0 < i) (lt : i < v) :
    Peel w C A i 2 v (cap w C S) := by
  obtain ⟨k,gt,p⟩ := h.below pos lt
  obtain ⟨_,stream,_⟩ := initial_stream h.toBoth
  have := h.high
  have eq := stream.double_max p.seen (by omega) gt
  subst k
  exact p
theorem interior_two (h : Middle w A C R S B M L v) : v = 2 := by
  have := h.high
  by_contra ne
  have one := h.to_max (i := 1) (by omega) (by omega)
  have two := h.to_max (i := 2) (by omega) (by omega)
  have := one.injective two h.toBoth.flip (by omega) (by omega)
  omega
variable (h : Middle w A C R S B M L 2)
include h
lemma first_split : ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len :=
  (h.above h.short le_rfl).2
lemma forced_ten : SeenRuns w A C [2,2,2,2,1,2,2,2,2,cap w C S] := by
  have a := (h.above h.short le_rfl).1
  have b := a.force_one h.toBoth.flip h.bestC (by decide) (prefix_6 _)
  have c := b.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_7 h.short)
  have d := c.force_one h.toBoth.flip h.bestC (by decide) (prefix_8 h.short)
  exact d.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_9 h.short)
lemma no_eleventh_double
    (p : SeenRuns w C A [2,2,2,2,2,1,2,2,2,2,cap w C S]) : False := by
  obtain ⟨k,q⟩ := p.choose h.toBoth
  have ne : k ≠ 2 := by
    rintro rfl
    exact q.seen.six h.toBoth.flip le_rfl
  have := q.seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ :=
    q.late_turn h.toBoth h.bestA ne (prefix_11 h.short)
  obtain ⟨d,u,small⟩ := h.first_split
  have full := (turn.fragment h.toBoth le_rfl (by decide) late).full
  exact disjoint_split u (turn.split h.best.toEndPair) h.best.toBestPair small full
theorem second_split :
    ∃ k, 2 < k ∧ k < cap w C S ∧ SeenRuns w C A [k,2,2,2,2,1,2,2,2,2,cap w C S] := by
  obtain ⟨k,q⟩ := h.forced_ten.choose h.toBoth.flip
  have ne : k ≠ 2 := by
    rintro rfl
    exact h.no_eleventh_double q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.toBoth.flip h.bestC ne (prefix_10 h.short)
  obtain ⟨lag,gt⟩ := turn.shorter h.toBoth.flip le_rfl (by decide)
  refine ⟨k,gt,?_,q.seen⟩
  apply lt_of_le_of_ne (q.seen.head h.toBoth.flip).2
  intro eq
  subst k
  obtain ⟨_,u,full⟩ := (h.to_max (i := 1) (by decide) (by decide)).full
  have := h.best.right.pos
  exact disjoint_split (turn.split h.best.toEndPair.flip) u h.best.toBestPair.flip
    (by omega) full
end Middle
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v n : ℕ} {xs : List ℕ}
  (h : Stream w A C R S B M L e)
include h
lemma attach_max (p : HighMark w A C D e (cap w C S))
    (hard : LateWord w (segment A e i n)) (pn : 2 ≤ n)
    (term : counts w C e (i+(n-1)) = k) (lt : k < cap w C S)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k) :
    ∃ j, Valley w C D e j n k ∧ counts w C e j = counts w C e i := by
  obtain ⟨N,stable⟩ := h.live_segment D n
  have := p.span
  have := hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨t,u,l,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e (N+1)+(segment A e i n).len)
  obtain ⟨j,_,eq,start,first_,lab⟩ :=
    h.read_segment le_rfl (h.step i).start raw (by omega)
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by
      rwa [show j+(n-1)+1 = j+n by omega,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab _ (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at ut
  change e (N+1)+(e (i+n)-e i+A.len) ≤ t at l
  have atJ := h.return_mark first_ h.best.left.clean p (n := n)
    (fun r f => (lo r f).trans lt) (by omega) (by omega) atU
  have := h.strict.monotone (show N ≤ N+1 by omega)
  have := h.best.left.pos
  have late : N ≤ j := h.strict.le_iff_le.mp (by omega)
  exact ⟨j,⟨pn,stable _ late,by rwa [← atJ],(lab _ (by omega)).trans term,lo⟩,
    lab 0 (by omega)⟩
lemma five_impossible (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (other : Three w C A (cap w C S) 2 v)
    (vp : 2 ≤ v) (gt : v < k) (lt : k < cap w C S)
    (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) : False := by
  have hard := h.strict_five two down vp gt live first_ zero last low
  obtain ⟨D,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,q,f⟩ := h.attach_max p hard (by decide) last lt low
  have other' : Three w C A (cap w C S) (cap w A R) v := by rwa [two]
  obtain ⟨a,r,z⟩ := h.reference_valley p other' (by omega)
  have := h.valley_agree p q r (by omega) lt (by omega) (by omega)
  omega
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
  {i j k v : ℕ} {xs : List ℕ}
lemma SeenRuns.at_five (p : SeenRuns w C A (k::2::v::2::v::xs))
    (h : Stream w A C R S B M L e) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = v ∧ counts w C e (i+1) = 0 ∧
      counts w C e (i+2) = v ∧ counts w C e (i+3) = 0 ∧ counts w C e (i+4) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,_,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ := p (e N+10*B)
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r1.begins (by omega)
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i,le,h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩
theorem Middle.impossible (h : Middle w A C R S B M L v) : False := by
  have eq := h.interior_two
  subst v
  obtain ⟨k,gt,lt,p⟩ := h.second_split
  obtain ⟨e,s,_⟩ := initial_stream h.toBoth
  obtain ⟨N,stable⟩ := s.live_segment A 5
  obtain ⟨i,lo,a,b,c,d,f⟩ := p.at_five s N
  apply s.five_impossible h.two h.downA h.downC le_rfl gt lt (stable i lo) (by omega) d f
  intro r small
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact a.trans_lt gt
  · exact b.trans_lt (by omega)
  · exact c.trans_lt gt
  exact d.trans_lt (by omega)
theorem no_mixed (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    False := (middle h p q big lt).impossible
theorem both_top (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : TopChoice w A C R ∧ TopChoice w C A S := by
  rcases p.le.eq_or_lt with eq|lt
  · subst i
    rcases q.le.eq_or_lt with eq|lt
    · subst j
      exact ⟨p,q⟩
    exact (no_mixed h p q jp lt).elim
  rcases q.le.eq_or_lt with eq|lt'
  · subst j
    exact (no_mixed h.flip q p ip lt).elim
  exact (no_both_interior h p q ip lt jp lt').elim
end Projection
end F1Rows
end OMA.CurlingProof
