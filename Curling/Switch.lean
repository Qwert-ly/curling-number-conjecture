module

public import Curling.Projection

@[expose] public section

/-!
# Why at least one station must prefer a switch

Compare end-aligned copies and force the structures used by the mixed preference case.

Proof credit: @Qwert-ly.
-/

/- At least one direction must prefer a switch -/

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h
lemma previous_room (ip : 0 < i) : (tag C A (x i)).len ≤ e i-e (i-1) := by
  have room := (h.step (i-1)).room (on_side h.toBoth (x (i-1))).best.toEndPair
  have eq := h.next (i-1)
  rw [Nat.sub_add_cancel ip] at room eq
  rw [eq]
  cases v : x (i-1) <;> rw [v] at room <;> exact room
lemma record (late : e 0 < t-d (x i))
    (o : Origin w (tag A C (x i)) (tag C A (x i)) B L (e i) (s (x i)) (d (x i)) t) :
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have := (h.fees (x i)).room
  have := (on_side h.toBoth (x i)).best.left.pos
  obtain ⟨_,edge⟩ := o.edge
  obtain ⟨j,eq,label⟩ := h.toRunLine.cover h.best.toEndPair edge (by omega)
  have old := h.step j
  rw [label,eq] at old
  obtain ⟨one,bound⟩ := o.marked (h.toRunLine.late j) old
  have start : oldCut e x d j = t-d (x i) := by unfold oldCut; rw [eq,label]
  have earlier := o.earlier
  have before := h.toRunLine.strict.lt_iff_lt.mp (eq.trans_lt earlier)
  refine ⟨j,label.symm,by omega,one,?_,?_⟩
  · rcases Nat.eq_zero_or_pos j with zero|pos
    · rw [start,zero]
      exact late.le
    have room := h.previous_room pos
    rw [label] at room
    omega
  rw [start]
  exact o.exit
lemma issues : ∃ n, ∀ i ≥ n, y i = 1 →
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have give (b : Bool) := (h.fees b).supply (on_side h.toBoth b) (e 0)
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi one
  have l := h.toRunLine.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  have q := h.step i
  rw [one] at q
  obtain ⟨_,bound,o⟩ := ready _ late q
  exact h.record bound o
theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.issues
  have := h.base
  have := h.start
  have := h.actual.bp
  have ledger : Ledger w e (due e x s) (oldCut e x d) (runCode x y) x
      (fun i => y i = 1) B n :=
    ⟨h.toRunLine.strict,by omega,h.spells,h.start_low,pay,
      fun _ _ a b => h.differs (by omega) (by omega),fun _ _ _ _ => h.common⟩
  exact ledger.impossible h.actual
end Signed
theorem no_both_top (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S) : False := by
  obtain ⟨_,_,_,_,_,v⟩ := signed_line h p q
  exact v.impossible
theorem no_both_self (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : False := by
  obtain ⟨l,r⟩ := both_top h p q ip jp
  exact no_both_top h l r
theorem one_switch (h : Both w A C R S B M L) : Switches w A C ∨ Switches w C A := by
  obtain ⟨i,p⟩ := preferred_exists h
  obtain ⟨j,q⟩ := preferred_exists h.flip
  have := p.pos
  have := q.pos
  by_cases a : i = 1
  · exact Or.inl ((p.one_iff h).mp a)
  by_cases b : j = 1
  · exact Or.inr ((q.one_iff h.flip).mp b)
  exact (no_both_self h p q (by omega) (by omega)).elim
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma direct_copy (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C x z) :
    Block w w a x (c-a) := by
  have eq := u.unique g v
  have cp := (g.chain u.span v.span eq.le).sub
    (show c-a ≤ c-a+A.len by have := g.left.pos; omega)
  apply Tail.block
  rwa [show a+(c-a) = c by omega,show x+(c-a) = z by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma first_after : ∃ i c, Tour w A C (e i) (e (i+1)) c ∧ w c = 2 := by
  obtain ⟨t,late,atT,low,_⟩ := h.actual.double_follower h.best.right h.best.oftenC L
  obtain ⟨a,next⟩ := h.best.oftenA.next t
  have u := h.ready.ca (late.trans next.later.le)
    (show UntilEnd w C A t a from ⟨next,atT⟩)
  obtain ⟨i,_,eq⟩ := h.realize (depth_pos u) (h.upper u) 0
  have pos := depth_pos u
  obtain ⟨c,v⟩ := h.positive (i := i) (by omega)
  have len := (depth_eq h.best.toBestPair v.back u).mp ((tour_tally v).symm.trans eq)
  have cp := h.best.toBestPair.flip.chain v.back u len.le
  have := v.back.1.later
  have := h.best.right.pos
  have same := cp (c-e (i+1)) (by omega) (by omega)
  rw [show e (i+1)+(c-e (i+1)) = c by omega,
    show a+(c-e (i+1)) = t by omega] at same
  exact ⟨i,c,v,same.trans low⟩
lemma same_first (u : Tour w A C (e i) (e (i+1)) c)
    (v : Tour w A C (e j) (e (j+1)) d) : w (e i) = w (e j) := by
  have := u.out.later
  simpa only [add_zero] using
    (direct_copy h.best.toBestPair u.out v.out) 0 le_rfl (by omega)
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma lowTour (pos : 0 < counts w C e i) : w (e i) = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have high := h.winner eq
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨d,v⟩ := h.positive (i := j) (by rw [high]; exact h.pos)
  exact (h.same_first u v).trans (h.first22 eq).1
lemma lowFirst (eq : spanLabel e i = Q H)
    (u : Tour w A C (e i) (e (i+1)) c) : w c = 2 := by
  obtain ⟨j,d,v,low⟩ := h.first_after
  have := h.base
  have := h.late i
  have := h.actual.bp
  have := u.out.later
  rcases h.actual.after_two (i := c) (by omega) (u.out.hit.low h.best.right) with ok|hi
  · exact ok
  have len := u.out.unique h.best.toBestPair v.out
  have := u.back.1.later
  have := v.back.1.later
  have fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (c-e i) :=
    ⟨h.step i,h.step j,by omega,by omega,by omega,
      direct_copy h.best.toBestPair u.out v.out,
      by rwa [show e i+(c-e i) = c by omega],by rwa [show e j+(c-e i) = d by omega]⟩
  have lt := (h.rank.lower j i).mpr ⟨_,fork⟩
  rw [eq] at lt
  exact (lt.not_ge (h.minimum j)).elim
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n m H J t : ℕ}
structure FinalCopy (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n a : ℕ) : Prop where
  run : RunAt w A C e a (n+1)
  copy : ∀ r, r ≤ n → spanLabel e (a+r) = spanLabel e (i+r)
structure Rise (w : Line) (A C : Marker) (e : ℕ → ℤ) (price : Seq) (J i n : ℕ) : Prop where
  self : ∀ k, k ≤ n → counts w C e (i+k) = 0
  last : spanLabel e (i+n) = J
  inc : ∀ k, k < n → price (spanLabel e (i+k)) < price (spanLabel e (i+k+1))
  suffix : ∃ a, FinalCopy w A C e i n a
lemma Rise.lt (v : Rise w A C e price J i n) (pos : 0 < k) (le : k ≤ n) :
    price (spanLabel e i) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have next := v.inc k (by omega)
    rcases Nat.eq_zero_or_pos k with eq|gt
    · subst k
      exact next
    exact (ih gt (by omega)).trans next
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfRise (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    counts w C e (i+1) = 0 ∧ price (spanLabel e i) < price (spanLabel e (i+1)) := by
  have next : counts w C e (i+1) = 0 := by
    by_contra! pos
    exact ne (h.lastSelf g self (by omega))
  refine ⟨next,?_⟩
  have freq := h.repeat_self (i := i) (n := 2) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with eq|gt
    · subst j
      exact self
    rw [show j = 1 by omega]
    exact next)
  obtain ⟨y,live,agree,least⟩ := (singleton (h.present i)).extend h.finite price
  have x : y 0 = spanLabel e i := agree 0 (by omega)
  have diff : y 1 ≠ Q H := by
    intro same
    obtain ⟨a,_,left,right⟩ := live.pair (i := 0) (by omega) 0
    rw [x] at left
    have step := h.winner (i := a+1) (right.trans same)
    have a0 := (h.count_unique left).trans self
    exact ne (left.symm.trans (h.lastSelf g a0 (by rw [step]; exact h.pos)))
  have lt := h.rise live least diff
  rw [x] at lt
  refine lt.trans_le (least _ ?_)
  apply (freq.next (i := 1) (by omega)).change
  intro j hj
  rw [show j = 0 by omega,Nat.add_zero,x]
lemma afterJ (g : Greatest (spanLabel e) price J)
    (freq : Often (spanLabel e) y (n+1)) (last : y n = J)
    (prior : ∀ j, j+2 ≤ n → y j ≠ J) :
    Next (spanLabel e) y (n+1) (Q H) := by
  obtain ⟨x,live,eq,least⟩ := freq.extend h.finite price
  have same : x n = J := (eq n (by omega)).trans last
  have win : x (n+1) = Q H := by
    by_contra ne
    obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live least ne 0
    have tag := v.tag
    have pos := v.positive
    have room := v.width
    by_cases one : q = 1
    · have lt := v.comparator h.rank
      rw [one,show n+1-1 = n by omega,same] at lt
      obtain ⟨b,_,hp⟩ := live.present (i := n+1) (by omega) 0
      rw [← hp] at lt
      exact lt.not_ge (g.peak b)
    have match_ := v.copies h.literal (k := n-q) (by omega) (by omega)
    rw [show n-q+q = n by omega,same,eq _ (by omega)] at match_
    exact prior _ (by omega) match_
  rw [← win]
  exact (live.next (i := n+1) (by omega)).change eq
lemma finish (g : Greatest (spanLabel e) price J)
    (z : ∀ k, k ≤ n → counts w C e (i+k) = 0) (last : spanLabel e (i+n) = J)
    (prior : ∀ j, j+2 ≤ n → spanLabel e (i+j) ≠ J) (N : ℕ) :
    ∃ a, N ≤ a ∧ FinalCopy w A C e i n a ∧ spanLabel e (a+(n+1)) = Q H := by
  have freq := h.repeat_self (i := i) (n := n+1) (fun k lt => z k (by omega))
  obtain ⟨a,le,copy,win⟩ := h.afterJ g freq last prior N
  refine ⟨a,le,⟨?_,fun j l => copy _ (by omega)⟩,win⟩
  have tr := h.winner win
  have end_ := (h.run_zero (i := a+(n+1))).mpr (by rw [tr]; exact h.pos)
  have self (j : ℕ) (lt : j < n+1) : counts w C e (a+j) = 0 :=
    (h.count_unique (copy _ lt)).trans (z j (by omega))
  simpa only [Nat.zero_add] using h.run_full self end_
lemma block (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0) :
    ∃ n, Rise w A C e price J i n := by
  classical
  have ex : ∃ n, spanLabel e (i+n) = J := by
    obtain ⟨j,le,eq⟩ := g.live i
    exact ⟨j-i,by rwa [show i+(j-i) = j by omega]⟩
  let n := Nat.find ex
  have last : spanLabel e (i+n) = J := Nat.find_spec ex
  have earlier (j : ℕ) (lt : j < n) : spanLabel e (i+j) ≠ J :=
    Nat.find_min ex lt
  have zeros (j : ℕ) (le : j ≤ n) : counts w C e (i+j) = 0 := by
    induction j with
    | zero => exact self
    | succ j ih => exact (h.selfRise g (ih (by omega)) (earlier j (by omega))).1
  obtain ⟨a,_,v,_⟩ := h.finish g zeros last (fun j l => earlier j (by omega)) 0
  exact ⟨n,zeros,last,fun j l => (h.selfRise g (zeros j l.le) (earlier j l)).2,a,v⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j a b k n m H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copy_suffix (x : FinalCopy w A C e i n a) (y : FinalCopy w A C e j m b)
    (ik : k ≤ n) (jm : k ≤ m) :
    spanLabel e (i+(n-k)) = spanLabel e (j+(m-k)) := by
  rw [← x.copy (n-k) (by omega), ← y.copy (m-k) (by omega)]
  have first := h.run_tail x.run (k := n-k) (by omega)
  have second := h.run_tail y.run (k := m-k) (by omega)
  rw [show n+1-(n-k) = k+1 by omega] at first
  rw [show m+1-(m-k) = k+1 by omega] at second
  exact h.run_label first second
lemma rise_le (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n ≤ m := by
  by_contra! lt
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := m) lt.le le_rfl
  rw [Nat.sub_self,Nat.add_zero,← eq] at tie
  have := x.lt (k := n-m) (by omega) (by omega)
  rw [tie] at this
  exact lt_irrefl _ this
lemma rise_eq (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n = m :=
  le_antisymm (h.rise_le x y eq) (h.rise_le y x eq.symm)
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma unique_next (g : Greatest (spanLabel e) price J) (z : counts w C e i = 0)
    (ne : spanLabel e i ≠ J) (eq : spanLabel e i = spanLabel e j) :
    spanLabel e (i+1) = spanLabel e (j+1) := by
  obtain ⟨n,x⟩ := h.block g z
  obtain ⟨m,y⟩ := h.block g ((h.count_unique eq).symm.trans z)
  have same := h.rise_eq x y eq
  subst m
  have pos : 0 < n := by
    by_contra! bad
    have := x.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := n-1) (by omega) (by omega)
  rwa [show n-(n-1) = 1 by omega] at tie
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j k q r H J : ℕ}
lemma sameEnd (v : ReturnTo w A a c) (u : ReturnTo w A b c) : a = b := by
  rcases lt_trichotomy a b with lt|eq|lt
  · exact (u.later.not_ge (v.first b lt u.start)).elim
  · exact eq
  exact (v.later.not_ge (u.first a lt v.start)).elim
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copyOne (v : F3Trace.Window w A e (i+1) l p s f B q r) (one : q = 1)
    (nn : 0 ≤ l) (fits : l + A.len ≤ p) :
    spanLabel e i = spanLabel e (i-1) := by
  have back := v.back
  rw [one,show i+1-1 = i by omega] at back
  have := v.fits
  have := v.small
  have cp : Tail w w (e (i+1)-p) (e (i+1)) (2*p-l) := by
    have m := v.pay.witness.1.2.tail (i := e (i+1)-p) (h := 2*p-l)
      (by omega) (by omega)
    rwa [sub_add_cancel] at m
  have prior := returnCopy (h.step i)
    (t := e i) (by rw [back]; exact cp.flip.sub (by omega))
  have past := h.step (i-1)
  rw [show i-1+1 = i by omega] at past
  have eq := sameEnd prior past
  unfold spanLabel
  rw [show i-1+1 = i by omega]
  omega
lemma begins (eq : spanLabel e i = spanLabel e j) : w (e i) = w (e j) := by
  have cp := ((h.literal.code i j).mp eq).2
  have := (h.step i).later
  simpa only [add_zero] using cp 0 le_rfl (by omega)
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma local_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (v : F3Trace.Window w A e (i+1) l p s f B q r) (nn : 0 ≤ l) :
    q = 1 ∧ r = 1 ∧ p < l+A.len := by
  have pos := v.pos
  have tag := v.small
  have fit := v.fits
  have diff := h.literal.different v.fork
  have bad : ¬ 1+r ≤ q := by
    intro le
    have same := (h.literal.code _ _).mpr (v.matched (i := i-q) (by omega) (by omega))
    rw [show i-q+q = i by omega] at same
    apply diff
    rw [show i+1-q = i-q+1 by omega]
    exact h.unique_next g z ne same.symm
  have one : q = 1 := by omega
  refine ⟨one,by omega,?_⟩
  by_contra! fail
  have eq := h.copyOne v one nn fail
  apply diff
  rw [show i+1-q = i-1+1 by omega]
  exact h.unique_next g z ne eq
lemma cheaperTour (self : counts w C e i = 0) :
    ∃ j l, spanLabel e j = Q H ∧ ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have := h.winner eq
  have lower := h.prefers j i (by rw [this]; exact h.pos) self
  obtain ⟨l,fo⟩ := (h.rank.lower j i).mp lower
  exact ⟨j,l,eq,fo⟩
lemma payment (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) (N : ℕ) :
    ∃ a j l p s f, N ≤ a ∧ spanLabel e a = spanLabel e i ∧
      spanLabel e (a+1) = spanLabel e (i+1) ∧ spanLabel e j = Q H ∧
      ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨m,off⟩ := h.available
  obtain ⟨a,late,eq⟩ := h.present i (max m N)
  have az := (h.count_unique eq).trans z
  have an : spanLabel e a ≠ J := fun bad => ne (eq.symm.trans bad)
  have next := h.unique_next g az an eq
  obtain ⟨j,l,win,fork⟩ := h.cheaperTour (h.selfRise g az an).1
  obtain ⟨p,s,f,q,r,v⟩ := off (a+1) (by omega) j l fork
  obtain ⟨rfl,rfl,inside⟩ := h.local_step g az an v fork.nn
  exact ⟨a,j,l,p,s,f,by omega,eq,next,win,fork,v,inside⟩
lemma low_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    w (e i) = 2 ∧ w (e (i+1)) = 2 := by
  obtain ⟨a,j,l,p,s,f,_,eq,next,win,fork,v,inside⟩ := h.payment g z ne 0
  have pp := v.pay.period h.best.left
  have ls := v.pay.shift
  have high : w (e (a+1)) = 2 := by
    have cp := fork.common 0 le_rfl (by omega)
    simpa only [add_zero,(h.first22 win).1] using cp
  have raw := v.fork.common 0 le_rfl (by omega)
  have low : w (e a) = 2 := by
    rw [show a+1-1 = a by omega,add_zero,add_zero,high] at raw
    exact raw.symm
  exact ⟨(h.begins eq).symm.trans low,(h.begins next).symm.trans high⟩
lemma topLow (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (eq : spanLabel e j = J) : w (e j) = 2 := by
  obtain ⟨n,u⟩ := h.block g z
  have pos : 0 < n := by
    by_contra! bad
    have := u.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  have lt := u.inc (n-1) (by omega)
  rw [show i+(n-1)+1 = i+n by omega,u.last] at lt
  have before : spanLabel e (i+(n-1)) ≠ J :=
    fun tie => lt.ne (congrArg price tie)
  have last := (h.low_step g (u.self (n-1) (by omega)) before).2
  rw [show i+(n-1)+1 = i+n by omega] at last
  exact (h.begins (eq.trans u.last.symm)).trans last
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma lift_fork (g : HardEnd w A)
    (u : ReturnTo w A a b) (v : ReturnTo w A x y)
    (cp : Block w w a x l) (low : w (x+l) = 2) (high : w (a+l) = 3)
    (nn : 0 ≤ l) (short : a+l < b) : ForkAt w A a b x y l := by
  refine ⟨u,v,nn,short,?_,cp,high,low⟩
  by_contra! le
  have len := v.span g
  have atY := moveEnd cp.flip v.hit (by omega) le
  have := v.later
  have := u.first _ (by omega) atY
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma cheapest (eq : spanLabel e i = Q H) (p : ReturnTo w A x y)
    (late : e 0 ≤ x) (fo : ForkAt w A (e i) (e (i+1)) x y s) : False := by
  obtain ⟨j,_,u,v⟩ := h.atReturn p late
  rw [← u,← v] at fo
  have lt := (h.rank.lower j i).mpr ⟨_,fo⟩
  rw [eq] at lt
  exact lt.not_ge (h.minimum j)
lemma stay (eq : spanLabel e i = Q H) (ord : e i < d)
    (v : ReturnPayment w C d t l p s f B) (late : e 0 < d+s-3*p)
    (inside : d+l < e (i+1)) : e i < d-p := by
  have u := h.step i
  have earlier := v.copied.start
  have ca := h.best.apart _ _ u.start earlier
  have := h.best.left.pos
  have := h.best.right.pos
  have sp := v.inside
  have nn := v.fork.nn
  by_contra! bad
  have fit : d-p ≤ e i-A.len := by omega
  have atX := u.start.copy v.copy.flip (by omega) ord.le
  rw [show d-p-(d-e i) = e i-p by omega] at atX
  obtain ⟨b,nx⟩ := h.best.oftenA.next (e i-p)
  have q : ReturnTo w A (e i-p) b := ⟨nx,atX⟩
  have last : d+s < e (i+1) := by
    by_contra! no
    exact v.gap (e (i+1)-1) (by omega) (by omega) (u.hit.low h.best.left)
  have cp : Block w w (e i) (e i-p) (d+s-e i) := by
    intro k lk hk
    have r := v.endpoint.least.1.2 (e i-p+k) (by omega) (by omega)
    rwa [show e i-p+k+p = e i+k by omega,eq_comm] at r
  refine h.cheapest eq q (by omega) (lift_fork h.best.left u q cp ?_ ?_ (by omega) (by omega))
  · rw [show e i-p+(d+s-e i) = d-p+s by omega]
    exact v.fork.low
  rw [show e i+(d+s-e i) = d+s by omega]
  exact v.fork.high
lemma pin (eq : spanLabel e i = Q H)
    (u : Tour w A C (e i) (e (i+1)) c)
    (r : Slice w C A c d (e (i+1))) (fo : ForkAt w C d t c d l)
    (v : ReturnPayment w C d t l p s f B) (late : e 0 < d+s-3*p)
    (inside : d+l < e (i+1)) : d-p = c ∧ p = d-c ∧ s = l := by
  have := u.out.later
  have := r.next.later
  have below := h.stay eq (by omega) v late inside
  have le := u.out.first _ below v.copied.start
  have pp := v.endpoint.least.1.1
  have same : d-p = c := by
    by_contra! ne
    have := r.next.first _ (by omega) v.copied.start
    omega
  have old := v.copied.toNextEnd
  have cmp := v.fork
  rw [same] at old cmp
  have later := old.unique r.next
  subst f
  exact ⟨same,by omega,forkUnique cmp fo⟩
lemma insidePay :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H →
    ∀ c d t l, Tour w A C (e i) (e (i+1)) c → Slice w C A c d (e (i+1)) →
      ForkAt w C d t c d l → d+l < e (i+1) →
      Restored w c d (2*(d-c)-l) := by
  obtain ⟨K,_,pay⟩ := h.actual.late_payments (e 0)
  obtain ⟨N,bound⟩ := h.beyond K
  refine ⟨N,?_⟩
  intro i le eq c d t l u r fo inside
  have := h.strict.monotone le
  have := h.base
  have := h.late i
  have := u.out.later
  have := r.next.later
  obtain ⟨p,s,f,v,late⟩ := pay C _ _ _ _ _ (by omega) (by omega)
    h.best.right h.best.oftenC fo
  obtain ⟨prior,_,tie⟩ := h.pin eq u r fo v late inside
  have pos := v.inside
  have raw := v.endpoint.least.1
  have low := v.fork.low
  have := v.fork.nn
  have := h.basic
  rw [show 2*(d-c)-l = c-(d+s-3*p) by omega]
  exact restoreBefore (t := d+s-3*p) h.actual (by omega)
    (p := p) (by rwa [sub_add_cancel])
    (by rwa [show d+s-3*p+2*p = d-p+s by omega])
    (by omega) (by omega) (Or.inl (by omega))
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F1Rows.Projection F3Trace OMA.CurlingWords
structure Twin (w : Line) (A C : Marker) (a b x y c d z β : ℤ) : Prop where
  long : Tour w A C a b c
  self : Slice w C A c d b
  back : Direct w C A d b
  short : Tour w A C x y z
  last : Direct w C A z y
  fo : ForkAt w A x y a b β
  lo : d-C.len < a+β
  hi : a+β < d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J : ℕ}
lemma singleton_depth (u : LiveSpan w C A d b) (g : BestPair w A C)
    (one : depth w C d b = 1) : Direct w C A d b := by
  refine ⟨⟨u.1,?_⟩,u.2⟩
  intro t lo hi hit
  have r := span_inside u lo.le hi hit
  have pos := depth_pos r
  have le := (depth_le g r u).mpr (by omega)
  have := (depth_eq g r u).mp (by omega)
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q 2)
include h
lemma twin (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q 2) (Q 1) i β) :
    ∃ c d z, Twin w A C (e (i+2)) (e (i+3)) (e (i+3)) (e (i+4)) c d z β := by
  have src := h.winner u.two
  have small := h.valid
  have tgt := h.identifies (n := 1) (by omega) (by omega) u.next
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨z,f⟩ := h.positive (i := i+3) (by omega)
  have dep : depth w C c (e (i+2+1)) = 2 := (tour_tally v).symm.trans src
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair v.back dep.ge
  have one : depth w C d (e (i+2+1)) = 1 := by have := depth_step r; omega
  have old : Direct w C A d (e (i+3)) := singleton_depth r.piece h.best.toBestPair one
  have high : e (i+2)+β < d := by
    by_contra! bad
    have := h.later_split v old r.next.later.le u.fork bad
    omega
  exact ⟨c,d,z,v,r,old,f,singleton_exit f tgt,u.fork,(h.last_lag g u old).1,high⟩
end Book
namespace Twin
variable (u : Twin w A C a b x y c d z β)
include u
lemma sizes (g : BestPair w A C) :
    c-a = z-x ∧ b-d = y-z ∧ 0 < d-c ∧ d-c < β ∧ c < a+β := by
  have := u.long.out.unique g u.short.out
  have := u.back.unique g.flip u.last
  have := (u.long.len g.toEndPair).1
  have := (u.self.room g.toEndPair.flip).1
  have := u.self.next.later
  have := u.lo
  omega
lemma inner (best : BestPair w A C) :
    ∃ t, ForkAt w C d t c d (a+β-c) ∧ d+(a+β-c) < b := by
  obtain ⟨t,nx⟩ := best.oftenC.next d
  have last := u.back
  have bf : b ≤ t := le_of_not_gt (fun lt => last.empty _ nx.later lt nx.hit)
  have cp := direct_copy best.flip u.back u.last
  have facts := u.sizes best
  have := u.hi
  have := u.fo.bound
  have := u.long.out.later
  have sd : d+(a+β-c) < b := by omega
  refine ⟨t,⟨⟨nx,u.back.fromA⟩,⟨u.self.next,u.long.out.hit⟩,by omega,
    by omega,by omega,?_,?_,?_⟩,sd⟩
  · intro i lo hi
    have f := u.fo.common (c+i-a) (by omega) (by omega)
    rw [show x+(c+i-a) = z+i by omega,show a+(c+i-a) = c+i by omega] at f
    exact (cp i lo (by omega)).trans f
  · rw [cp _ (by omega) (by omega),show z+(a+β-c) = x+β by omega]
    exact u.fo.high
  rw [show c+(a+β-c) = a+β by omega]
  exact u.fo.low
end Twin
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F3Trace.Restored
variable {w : Line} {a b c d x y k l : ℤ} (u : Restored w a b k)
include u
lemma swapEnds : Restored w b a k := by
  refine ⟨u.pos,u.copy.flip,u.left,?_⟩
  intro j gt cp low
  have := u.pos
  exact u.maximal _ gt cp.flip ((cp.letter (by omega) le_rfl).trans low)
lemma replaceLeft (same : Tail w w a c l) (fit : k ≤ l)
    (bound : ∀ j, k < j → Tail w w c b j → w (b-j) = 2 → j ≤ l) :
    Restored w c b k := by
  refine ⟨u.pos,(same.flip.sub fit).trans u.copy,u.low,?_⟩
  intro j gt cp low
  exact u.maximal _ gt ((same.sub (bound j gt cp low)).trans cp) low
lemma carry (same : Tail w w a c l) (fit : k < l) (low : w (a-l) = 2) :
    Restored w c b k := by
  refine u.replaceLeft same fit.le ?_
  intro j _ cp _
  by_contra! lt
  have := u.pos
  have f := same.trans (cp.sub lt.le)
  exact u.maximal _ fit f ((f.letter (by omega) le_rfl).symm.trans low)
lemma extendRight (same : Tail w w x y (x-a)) (step : x-a = y-b) (nn : 0 ≤ x-a) :
    Restored w x y (x-a+k) := by
  have := u.pos
  refine ⟨by omega,Alternating.putTail same u.copy step le_rfl,?_,?_⟩
  · rw [show y-(x-a+k) = b-k by omega]
    exact u.low
  intro j gt cp low
  have back := cp.back nn
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at back
  apply u.maximal (j-(x-a)) (by omega) back
  rwa [show b-(j-(x-a)) = y-j by omega]
end F3Trace.Restored
namespace Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J : ℕ}
namespace Twin
variable (u : Twin w A C a b x y c d z β)
include u
lemma offset (h : Both w A C R S B M L)
    (v : Restored w c d (2*(d-c)-(a+β-c))) :
    Restored w y b (b-a-(β-(d-c))) := by
  obtain ⟨eq,sz,_⟩ := u.sizes h.best.toBestPair
  have cp := h.best.toBestPair.chain u.long.out.span u.short.out.span eq.le
  have bound := (sharpSelf u.self u.long.out (flipStrong h.best)
    h.actual h.ac h.left v.copy.flip).2
  have mid := v.replaceLeft cp bound.le (by
    intro j _ f _
    have lim := (sharpSelf u.self u.short.out (flipStrong h.best)
      h.actual h.ac h.left f.flip).2
    omega)
  have atEnd := h.best.toBestPair.flip.chain u.last.span u.back.span sz.ge
  have := h.best.right.pos
  have := u.last.later
  rw [show b-a-(β-(d-c)) = y-z+(2*(d-c)-(a+β-c)) by omega]
  exact mid.extendRight (atEnd.sub (by omega)) sz.symm (by omega)
end Twin
end Alternating
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {i j r t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma longer (lt : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · have := h.self_short zero (j := j) (by omega)
    unfold spanLabel at this
    omega
  obtain ⟨_,u⟩ := h.positive pos
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact lt_of_not_ge (fun le => lt.not_ge ((tour_order h.best.toBestPair v u).mpr le))
lemma higherTail (lt : counts w C e i < counts w C e j) :
    Tail w w (e (i+1)) (e (j+1)) (e (i+1)-e i) := by
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact h.suffixToTour (h.step i) v (h.late i) (h.late (j+1)) (h.longer lt).le
lemma exactBoundary (lt : counts w C e i < counts w C e j) :
    ∃ t, LiveSpan w C A t (e (j+1)) ∧ depth w C t (e (j+1)) = counts w C e i + 1 ∧
      ∀ k, Tail w w (e (i+1)) (e (j+1)) k →
        k < e (i+1)-e i+A.len ∧ k < e (j+1)-t+C.len := by
  obtain ⟨z,v⟩ := h.positive (i := j) (by omega)
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · obtain ⟨_,p⟩ := h.zero zero
    obtain ⟨t,_,u⟩ := v.endLeg h.ready (h.late (j+1))
    refine ⟨t,u.span,by rw [depth_one u h.best.toEndPair,zero],?_⟩
    exact fun _ cp => sharpSelf p u h.best h.actual h.ca h.right cp
  obtain ⟨c,p⟩ := h.positive pos
  obtain ⟨t,r,_,u,eq,_⟩ := h.aligned p v (h.longer lt)
  refine ⟨t,u.span,?_,fun _ cp => h.sharpTour p u eq cp⟩
  rw [depth_step u,← (depth_eq h.best.toBestPair p.back u.piece).mpr eq]
  exact congrArg (fun n => n+1) (tour_tally p).symm
lemma replaceLater (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (gt : counts w C e i < counts w C e t) :
    Restored w (e (i+1)) (e (t+1)) d := by
  obtain ⟨a,u,x,m⟩ := h.exactBoundary lt
  obtain ⟨b,v,y,n⟩ := h.exactBoundary gt
  have eq := (depth_eq h.best.toBestPair u v).mp (x.trans y.symm)
  have cp := h.best.toBestPair.flip.chain u v eq.le
  refine (p.swapEnds.replaceLeft cp (m d p.copy).2.le ?_).swapEnds
  intro k _ f _
  have := (n k f.flip).2
  omega
lemma replaceEarlier (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r) :
    Restored w (e (r+1)) (e (j+1)) d := by
  obtain ⟨_,_,_,m⟩ := h.exactBoundary lt
  have eq := h.count_unique same
  obtain ⟨_,_,_,n⟩ := h.exactBoundary (i := r) (j := j) (by omega)
  obtain ⟨len,copy⟩ := (h.literal.code _ _).mp same
  have cp := copy.tail
  rw [show e i+(e (i+1)-e i) = e (i+1) by omega,
      show e r+(e (i+1)-e i) = e (r+1) by omega] at cp
  have full := putTail cp ((h.step i).start.same (h.step r).start) len le_rfl
  refine p.replaceLeft full (m d p.copy).1.le ?_
  intro k _ f _
  have := (n k f).1
  omega
theorem switchK (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r)
    (gt : counts w C e i < counts w C e t) :
    Restored w (e (r+1)) (e (t+1)) d :=
  h.replaceEarlier (h.replaceLater p lt gt) gt same
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i H k : ℕ}
lemma empty_return (w : Line) (i j : ℤ) : SameReturn w i i j j :=
  ⟨by omega,fun _ l r => by omega⟩
variable (h : Stream w A C R S B M L e)
include h
lemma before_two (ip : 0 < i) (hp : 0 < H)
    (a : counts w C e i = H) (b : counts w C e (i+1) = H)
    (c : 0 < counts w C e (i+2)) : counts w C e (i-1) < H := by
  by_contra! ge
  obtain ⟨x,f⟩ := h.positive (hp.trans_le ge)
  obtain ⟨y,g⟩ := h.positive (i := i) (by omega)
  obtain ⟨z,r⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨t,s⟩ := h.positive c
  unfold counts at ge a b
  rw [Nat.sub_add_cancel ip] at f ge
  rw [show i+1+1 = i+2 by omega] at b r
  exact h.toBoth.ordered f g r s.out (h.late _) le_rfl le_rfl le_rfl
    (by omega) (by omega) (empty_return _ _ _) (empty_return _ _ _)
theorem final_max (hp : 0 < H) (high : H < k)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = H ∧ counts w C e (i+1) = H ∧
      counts w C e (i+2) = k) : k = cap w C S := by
  obtain ⟨N,stable⟩ := h.live_segment A 3
  obtain ⟨i,lo,a,b,c⟩ := live N
  refine h.return_crest (n := 3) (i := i) (by omega) (by omega : 0 < k) c
    (stable _ lo) ?_ ?_
  · intro r lt
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · exact a.trans_lt high
    exact b.trans_lt high
  intro j jp lab
  have one : counts w C e j = H := (lab 0 (by omega)).trans a
  have two := (lab 1 (by omega)).trans b
  have last := (lab 2 (by omega)).trans c
  exact (h.before_two jp hp one two (by omega)).trans high
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H J k : ℕ}
lemma forbid_step (act : Actual w B M) (late : B ≤ c) (lt : c < d) (low : w c = 2)
    (old : Tail w w c d (d-c)) (next : Block w w c d (d-c+1)) : False := by
  have start := old (-(d-c)) le_rfl (by omega)
  rw [show d+ -(d-c) = c by omega,low] at start
  have hit := next (d-c) (by omega) (by omega)
  have same := next 0 le_rfl (by omega)
  rw [add_zero,add_zero,low] at same
  rw [show c+(d-c) = d by omega,← same] at hit
  have nn : 0 ≤ c+ -(d-c) := by
    by_contra! bad
    rw [act.pad _ bad] at start
    omega
  have cube : CuAt w (d+(d-c)) (d-c) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    rcases lt_or_ge j c with early|late'
    · have cp := old (j-c) (by omega) (by omega)
      rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
    have cp := next (j-c) (by omega) (by omega)
    rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
  have := act.force _ _ (by omega) (by omega) cube
  omega
lemma first_overlap (g : BestPair w A C)
    (u : Tour w A C a b c) (v : Tour w A C x y z)
    (first : Slice w C A c d b) (size : tally w C a b = tally w C x y + 1)
    (common : Block w w a x s) (fit : x+s < y) (early : d < a+s) :
    Block w w c d (d-c+1) := by
  rw [tour_tally u, tour_tally v, depth_step first] at size
  have len := (depth_eq g first.piece v.back).mp (by omega)
  have cp := g.flip.chain first.piece v.back len.le
  have eq := u.out.unique g v.out
  have := g.right.pos
  have := u.out.later
  intro j lo hi
  have f := common (c+j-a) (by omega) (by omega)
  have t := cp (d+j-b) (by omega) (by omega)
  rw [show a+(c+j-a) = c+j by omega,show x+(c+j-a) = y+(d+j-b) by omega] at f
  rw [show b+(d+j-b) = d+j by omega] at t
  exact f.trans t.symm
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma drop (g : Greatest (spanLabel e) price J) (pos : 0 < k)
    (le : k ≤ cap w C S) (size : k+1 = H)
    (exit_ : Exit w A e J (Q H) (Q k) i s) : H = 2 := by
  by_contra! ne
  have source := h.winner exit_.two
  have target := h.identifies pos le exit_.next
  obtain ⟨c,u⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨z,v⟩ := h.positive (i := i+3) (by omega)
  have low := h.lowFirst exit_.two u
  have dep : depth w C c (e (i+2+1)) = H := (tour_tally u).symm.trans source
  obtain ⟨d,p⟩ := split_depth h.best.toLivePair u.back (by omega)
  have := depth_step p
  obtain ⟨f,r⟩ := split_depth h.best.toLivePair p.piece (by omega)
  obtain ⟨t,ct,last⟩ := u.endLeg h.ready (h.late (i+3))
  have ft : f ≤ t := le_of_not_gt
    (fun lt => last.empty _ lt r.internal r.next.hit)
  have dist := h.best.right.distance p.next.hit last.fromA (r.next.later.trans_le ft)
  have lag := (h.last_lag g exit_ last).1
  have count : tally w C (e (i+2)) (e (i+3)) =
      tally w C (e (i+3)) (e (i+4)) + 1 :=
    source.trans (size.symm.trans (congrArg (fun n => n+1) target.symm))
  have same := first_overlap h.best.toBestPair u v p count
    exit_.fork.common.flip exit_.fork.bound (by omega)
  have earlier := (p.suffix (flipStrong h.best) h.actual h.ac h.left u.out).2.2
  have := h.late (i+2)
  have := u.out.later
  have := h.base
  have := h.actual.bp
  exact forbid_step h.actual (by omega) p.next.later low
    (earlier.flip.sub (le_max_left _ _)) same
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F1Rows.Projection F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma Stream.tourFirst (h : Stream w A C R S B M L e)
    (sw : Switches w A C) (rank : Ranked w A e (spanLabel e) price)
    (i j : ℕ) (pos : 0 < counts w C e i) (zero : counts w C e j = 0) :
    price (spanLabel e i) < price (spanLabel e j) := by
  obtain ⟨a,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.zero zero
  have self := step_of_slice v
  have change_ := Edge.of_change u.out.toChange
  obtain ⟨d,s⟩ := switch_law h.toBoth sw (h.late j) (h.late i) self change_
  exact (rank.lower i j).mpr ⟨d,s.fork self change_ (h.step j) (h.step i)⟩
theorem Stream.book (h : Stream w A C R S B M L e) (sw : Switches w A C)
    (pref : Preferred w C A (cap w C S) H) :
    ∃ price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨price,rank⟩ := h.priced
  obtain ⟨Q,names⟩ := h.nameable
  have low := h.tourFirst sw rank
  refine ⟨price,Q,h,rank,names,low,pref.pos,pref.le,?_⟩
  intro i
  obtain ⟨j,_,hit⟩ := h.realize pref.pos pref.le 0
  have pos : 0 < counts w C e j := by rw [hit]; exact pref.pos
  have eq := names j pos
  rw [hit] at eq
  rw [← eq]
  rcases Nat.eq_zero_or_pos (counts w C e i) with self|tour
  · exact (low j i pos self).le
  by_cases same : counts w C e i = H
  · rw [eq,names i tour,same]
  obtain ⟨_,s⟩ := pref.beats _ tour (h.count_bound i) same
  obtain ⟨x,v⟩ := h.positive tour
  obtain ⟨y,u⟩ := h.positive pos
  have fo := s.at_tours h.best.toBestPair.flip v u rfl hit
  exact ((rank.lower j i).mpr ⟨_,fo⟩).le
theorem Both.book (h : Both w A C R S B M L)
    (sw : Switches w A C) (pref : Preferred w C A (cap w C S) H) :
    ∃ e price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨e,v,_⟩ := initial_stream h
  exact ⟨e,v.book sw pref⟩
theorem Both.one_side (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) :
    ∃ H, 2 ≤ H ∧ Preferred w C A (cap w C S) H ∧
      ∃ e price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨H,pref⟩ := preferred_exists h.flip
  have ne : H ≠ 1 := fun eq => other ((pref.one_iff h.flip).mp eq)
  have := pref.pos
  exact ⟨H,by omega,pref,h.book sw pref⟩
theorem Both.both_sides (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 := by
  obtain ⟨H,pref⟩ := preferred_exists h.flip
  have := (pref.one_iff h.flip).mpr other
  subst H
  exact h.book sw pref
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure BreakAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) : Prop where
  greatest : Greatest (spanLabel e) price J
  turn : Turn (spanLabel e) price J (Q H) (Q k)
  live : ∀ N, ∃ i s, N ≤ i ∧ Exit w A e J (Q H) (Q k) i s
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J H k : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma turns (p : 0 < k) (lim : k ≤ cap w C S) (u : BreakAt w A e price Q J H k) :
    ∀ N, ∃ i, N ≤ i ∧ counts w C e i = H ∧ counts w C e (i+1) = H ∧
      counts w C e (i+2) = k := by
  intro N
  obtain ⟨i,s,late,v⟩ := u.live N
  exact ⟨i+1,by omega,h.winner v.one,h.winner v.two,h.identifies p lim v.next⟩
theorem branches (two : 2 ≤ H) :
    ∃ J, (H = 2 ∧ BreakAt w A e price Q J 2 1) ∨
      (H < cap w C S ∧ BreakAt w A e price Q J H (cap w C S)) := by
  obtain ⟨J,g⟩ := h.greatest
  obtain ⟨k,pos,le,alt,turn,live⟩ := h.pivot g two
  have info : BreakAt w A e price Q J H k := ⟨g,turn,live⟩
  refine ⟨J,?_⟩
  rcases alt with below|above
  · obtain ⟨i,s,_,v⟩ := live 0
    have low := h.drop g pos le below v
    have one : k = 1 := by omega
    rw [low,one] at info
    rw [low]
    exact Or.inl ⟨rfl,info⟩
  have eq := h.final_max h.pos above (h.turns pos le info)
  subst k
  exact Or.inr ⟨above,info⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J U : ℕ}
lemma Stream.labelSize (h : Stream w A C R S B M L e) (eq : spanLabel e i = U) :
    e (i+1)-e i = (U : ℤ) := by
  have := (h.step i).later
  unfold spanLabel at eq
  omega
lemma Twin.commonCut (u : Twin w A C a b x y c d z β)
    (g : BestPair w A C) (v : Restored w c d (2*(d-c)-(a+β-c)))
    (alpha : α = β-(d-c)) :
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (a+α-k) = 2 ∧ Tail w w (a+α) (a+β) k := by
  have facts := u.sizes g
  have := u.hi
  have cp := v.copy.back (k := d-(a+β)) (by omega)
  rw [show c-(d-(a+β)) = a+α by omega,show d-(d-(a+β)) = a+β by omega,
    show 2*(d-c)-(a+β-c)-(d-(a+β)) = d-c by omega] at cp
  rcases le_or_gt (d-c) (α+1) with le|gt
  · refine ⟨d-c,by omega,le,?_,cp⟩
    rw [show a+α-(d-c) = c-(2*(d-c)-(a+β-c)) by omega]
    exact v.left
  refine ⟨α+1,by omega,le_rfl,?_,cp.sub gt.le⟩
  rw [show a+α-(α+1) = a-1 by omega]
  exact u.long.out.fromA.low g.left
structure LowCase (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Book w A C R S B M L e price Q 2 where
  departure : BreakAt w A e price Q J 2 1
  alpha : 0 < α
  beta : α < β
  early : β+A.len < (Q 2 : ℤ)
  span : (Q 1 : ℤ)-α = (Q 2 : ℤ)-β
  sample : ∃ i, Exit w A e J (Q 2) (Q 1) i β ∧
    Restored w (e (i+4)) (e (i+3)) ((Q 2 : ℤ)-α) ∧
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (e (i+2)+α-k) = 2 ∧
      Tail w w (e (i+2)+α) (e (i+2)+β) k
lemma Book.low_case (h : Book w A C R S B M L e price Q 2)
    (g : BreakAt w A e price Q J 2 1) :
    ∃ α β, LowCase w A C R S B M L e price Q J α β := by
  obtain ⟨N,pay⟩ := h.insidePay
  obtain ⟨i,s,late,v⟩ := g.live N
  obtain ⟨c,d,z,u⟩ := h.twin g.greatest v
  obtain ⟨t,fo,fit⟩ := u.inner h.best.toBestPair
  have paid := pay (i+2) (by omega) v.two c d t _ u.long u.self fo fit
  have off := u.offset h.toBoth paid
  have len := h.labelSize v.two
  have short := h.labelSize v.next
  have facts := u.sizes h.best.toBestPair
  have := (h.last_lag g.greatest v u.back).2
  have : e (i+3+1) = e (i+4) := rfl
  have : e (i+2+1) = e (i+3) := rfl
  rw [len] at off
  exact ⟨s-(d-c),s,h,g,by omega,by omega,by omega,by omega,
    i,v,off,u.commonCut h.best.toBestPair paid rfl⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j a n k q r H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma cover_last (pos : 0 < counts w C e i)
    (cp : Block w w (e i) (e j) l)
    (room : e j+l < e (j+1)) (late : e (i+1) ≤ e i+l+A.len) :
    counts w C e i ≤ counts w C e j := by
  obtain ⟨c,v⟩ := h.positive pos
  obtain ⟨t,le,last⟩ := v.endLeg h.ready (h.late _)
  have size := (v.len h.best.toEndPair).1
  have left := last.toChange.toUntilEnd.room h.best.toEndPair.flip
  have hit := moveEnd cp last.fromA (by omega) (by omega)
  have := h.late j
  have := v.out.later
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have longer : spanLabel e i ≤ spanLabel e j := by unfold spanLabel; omega
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact ((h.self_short eq pos).not_ge longer).elim
  exact (h.label_le pos gt).mp longer
lemma count_diff (x : 0 < counts w C e i) (y : 0 < counts w C e j)
    (ne : spanLabel e i ≠ spanLabel e j) : counts w C e i ≠ counts w C e j := by
  intro eq
  exact ne (le_antisymm ((h.label_le x y).mpr eq.le) ((h.label_le y x).mpr eq.ge))
end Stream
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma after_one (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) :
    ∃ a j l p s f, spanLabel e a = y 0 ∧ spanLabel e (a+1) = y 1 ∧
      spanLabel e j = Q H ∧ ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨N,settled⟩ := h.finite.settled 2
  obtain ⟨a,j,l,p,s,f,q,r,large,win,v⟩ := h.bid live least ne (N+1)
  have := v.positive
  have := v.tag
  have := v.width
  have oq : q = 1 := by omega
  have or' : r = 1 := by omega
  subst q
  subst r
  have start : spanLabel e a = y 0 := v.agree 0 (by omega)
  refine ⟨a,j,l,p,s,f,start,v.agree 1 le_rfl,win,v.initial,v.win,?_⟩
  by_contra! early
  have eq := h.copyOne v.win rfl v.initial.nn early
  have less := v.comparator h.rank
  change price (y 0) < price (y 1) at less
  apply less.not_ge
  apply least
  intro m
  obtain ⟨u,late,cp⟩ := settled (a-1) (by omega) m
  refine ⟨u,late,?_,?_⟩
  · intro i hi
    rw [show i = 0 by omega]
    exact (cp 0 (by omega)).trans (eq.symm.trans start)
  refine (cp 1 (by omega)).trans ?_
  change spanLabel e (a-1+1) = y 0
  rw [show a-1+1 = a by omega,start]
lemma step_up (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) (x : y 0 = Q n) (pos : 0 < n) (le : n ≤ cap w C S) :
    n ≤ H ∧ ∃ k, n < k ∧ k ≤ cap w C S ∧ y 1 = Q k ∧ k ≠ H := by
  obtain ⟨a,j,l,p,s,f,start,finish,win,fo,v,lg⟩ := h.after_one live least ne
  have lhs := h.identifies pos le (start.trans x)
  have first : 0 < counts w C e a := by omega
  have back := v.back
  have fork := v.fork
  rw [show a+1-1 = a by omega] at back fork
  have cp := (fork.common.flip.sub v.pay.shift).trans fo.common
  have old := h.cover_last first cp fo.before (by omega)
  rw [h.winner win,lhs] at old
  have lt : counts w C e a < counts w C e (a+1) := h.partial_target v first
  have exact_ := finish.symm.trans (h.names (a+1) (by omega))
  refine ⟨old,_,by rw [← lhs]; exact lt,h.count_bound _,exact_,?_⟩
  intro same
  rw [same] at exact_
  exact ne exact_
lemma choose (pos : 0 < n) (le : n ≤ cap w C S)
    (stop : ∀ k, n ≤ H → n < k → k ≤ cap w C S → k ≠ H → False) :
    Pair (spanLabel e) (Q n) (Q H) := by
  obtain ⟨y,live,start,least⟩ := (singleton (h.counted pos le)).extend h.finite price
  have x : y 0 = Q n := start 0 (by omega)
  have t : y 1 = Q H := by
    by_contra ne
    obtain ⟨small,k,gt,bound,_,diff⟩ := h.step_up live least ne x pos le
    exact stop k small gt bound diff
  intro N
  obtain ⟨a,l,eq⟩ := live N
  exact ⟨a,l,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans t⟩
lemma follows_high (high : H < n) (le : n ≤ cap w C S) :
    Pair (spanLabel e) (Q n) (Q H) :=
  h.choose (h.pos.trans high) le (by intros; omega)
lemma follows_top : Pair (spanLabel e) (Q (cap w C S)) (Q H) :=
  h.choose (h.pos.trans_le h.valid) le_rfl (by intros; omega)
lemma follows_one (two : H = 2) (maximal : cap w C S = 2) :
    Pair (spanLabel e) (Q 1) (Q H) :=
  h.choose (by omega) (by omega) (by intros; omega)
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j r t J X Y : ℕ}
lemma Stream.relocate (h : Stream w A C R S B M L e)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (hi : spanLabel e i = spanLabel e r) (lo : spanLabel e j = spanLabel e t) :
    ForkAt w A (e r) (e (r+1)) (e t) (e (t+1)) s :=
  forkMove fo (h.step r) (h.step t) ((h.literal.code _ _).mp hi)
    ((h.literal.code _ _).mp lo)
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma smallCount (d : spanLabel e i = Q 1) : counts w C e i = 1 :=
  h.identifies (by omega) (by have := h.valid; omega) d
lemma shortGap : Q 1 < Q 2 := h.order (by omega) (by omega) h.valid
lemma dw (d : spanLabel e i = Q 1) (u : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β := by
  obtain ⟨a,v,_⟩ := h.sample
  exact h.relocate v.fork (v.next.trans d.symm) (v.two.trans u.symm)
lemma kD (d : spanLabel e i = Q 1) (gt : 1 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-α) := by
  obtain ⟨a,v,k,_⟩ := h.sample
  have := h.smallCount v.next
  have := h.winner v.two
  exact h.switchK (i := a+3) (j := a+2) k (by omega)
    (v.next.trans d.symm) (by omega)
lemma kJ (g : spanLabel e i = J) (gt : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-β) := by
  obtain ⟨a,v,_⟩ := h.sample
  have := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have cp := v.restore
  rw [h.labelSize v.two] at cp
  exact h.switchK (i := a) (j := a+2) cp (by omega)
    (v.begin_.trans g.symm) (by omega)
lemma location (p : Tour w A C (e i) (e (i+1)) c) :
    c-C.len < e i+α ∧ e i+α < c := by
  obtain ⟨a,v,_⟩ := h.sample
  obtain ⟨u,d,z,twin⟩ := h.twin h.departure.greatest v
  have := twin.sizes h.best.toBestPair
  have := twin.lo
  have := twin.hi
  have := h.labelSize v.two
  have := h.labelSize v.next
  have := h.span
  have : e (a+2+1) = e (a+3) := rfl
  have : e (a+3+1) = e (a+4) := rfl
  have := p.out.unique h.best.toBestPair twin.long.out
  omega
lemma selfAt (d : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  by_contra! ne
  have := h.winner d
  obtain ⟨c,p⟩ := h.positive (i := i) (by omega)
  obtain ⟨b,u⟩ := h.positive (i := j) (by omega)
  have := (h.location p).2
  have cp := direct_copy h.best.toBestPair p.out u.out α h.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
lemma exitD (v : Exit w A e (Q 1) (Q 2) Y i s) :
    s = α ∧ counts w C e (i+3) = 0 := by
  have := h.winner v.two
  have k := h.kD v.begin_ (j := i+2) (by omega)
  have co := k.unique v.restore
  have := h.labelSize v.two
  have : e (i+2+1) = e (i+3) := rfl
  have eq : s = α := by omega
  subst s
  exact ⟨rfl,h.selfAt v.two v.fork⟩
lemma viaD (pair : Pair (spanLabel e) (Q 1) (Q 2)) :
    ∃ Y, Turn (spanLabel e) price (Q 1) (Q 2) Y ∧
      ∀ N, ∃ i, N ≤ i ∧ Exit w A e (Q 1) (Q 2) Y i α ∧ counts w C e (i+3) = 0 := by
  obtain ⟨Y,p,g⟩ := h.after_short h.shortGap pair
  refine ⟨Y,p,?_⟩
  intro N
  obtain ⟨i,s,late,v⟩ := g N
  obtain ⟨rfl,zero⟩ := h.exitD v
  exact ⟨i,late,v,zero⟩
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {i j n N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freeRun (small : n < cap w A R) (N : ℕ) :
    ∃ i, N ≤ i ∧ 0 < counts w C e i ∧ RunAt w A C e (i+1) n := by
  obtain ⟨x,q⟩ := h.best.oftenC.next (e N)
  have late := q.later
  have := h.late N
  obtain ⟨f,k,base⟩ := h.toBoth.flip.stream q.hit (by omega)
  obtain ⟨j,_,v⟩ := k.realize (n := n+1) (by omega) (by omega) 0
  obtain ⟨c,p⟩ := k.positive (i := j) (by omega)
  have := k.strict.monotone (Nat.zero_le j)
  obtain ⟨i,z,le,eq,_,u⟩ := h.locate (N := N) p.out.toChange.toUntilEnd (by omega)
  have dep : depth w A c (f (j+1)) = n+1 := (tour_tally p).symm.trans v
  refine ⟨i,le,?_,?_⟩
  · unfold counts
    rw [eq]
    exact tour_pos u
  unfold RunAt
  rw [eq]
  exact ⟨_,p.back,dep⟩
lemma oneBefore (small : n+1 < cap w A R) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 1 ∧ RunAt w A C e (i+1) n := by
  obtain ⟨a,b,_,sl,dep⟩ := proper_depth h.best.toLivePair.flip h.ac.line
    (n := n+1) (by omega) small
  obtain ⟨_,_,d⟩ := h.toBoth.flip.direct
  obtain ⟨x,y,late,lt,_,u,v,r,_⟩ := sl.doubled h.best h.actual h.ca h.right d (e N+1)
  have := h.late N
  have := r.later
  have direct : Direct w C A x (y-(R.c-b)) :=
    ⟨r,(h.ready.ca (by omega) r.toUntilEnd).2⟩
  have head : Head w C A x := ⟨_,u.fromA,u.toNextEnd⟩
  obtain ⟨i,le,eq,p⟩ := h.atHead (N := N) r.toUntilEnd (by omega) head
  have tail := h.ready.ac (by omega) v
  refine ⟨i,le,?_,?_⟩
  · unfold counts
    rw [eq,tour_tally p]
    exact depth_one direct h.best.toEndPair
  unfold RunAt
  rw [eq]
  exact ⟨y,tail,((depth_eq h.best.toBestPair.flip tail sl.piece).mpr (by omega)).trans dep⟩
lemma freeLabel (self : counts w C e i = 0) (N : ℕ) :
    ∃ j, N ≤ j ∧ 0 < counts w C e j ∧ spanLabel e (j+1) = spanLabel e i := by
  obtain ⟨n,p⟩ := h.run i
  cases n with
  | zero => exact ((h.run_zero.mp p).ne' self).elim
  | succ n =>
    obtain ⟨j,l,gt,v⟩ := h.freeRun (h.run_bound p) N
    exact ⟨j,l,gt,h.run_label v p⟩
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f u α β : ℤ} {e : ℕ → ℤ} {price Q y D : Seq}
  {i j a q r H J X Y W : ℕ}
def KeyAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq) (Y : ℕ) (s : ℤ) : Prop :=
  ∀ i j, spanLabel e i = Y → price (spanLabel e j) < price Y →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
lemma Turn.spell (t : Turn D price X W Y) :
    ∃ x, Often D x 4 ∧ Cheapest D price x 3 ∧
      x 0 = X ∧ x 1 = W ∧ x 2 = W ∧ x 3 = Y := by
  let x : Seq := fun i => if i = 0 then X else if i = 3 then Y else W
  refine ⟨x,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro N
    obtain ⟨a,late,b,c,d,g⟩ := t.word N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact b
    · exact c
    · exact d
    exact g
  intro v freq
  apply t.least
  intro N
  obtain ⟨a,late,copy,next⟩ := freq N
  exact ⟨a,late,copy 0 (by omega),copy 1 (by omega),copy 2 (by omega),next⟩
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma exit_of_bid (d : Bid w A e (spanLabel e) y a 3 i l p s f B q r)
    (short : X < Q H) (b : y 0 = X)
    (c : y 1 = Q H) (z : y 2 = Q H) (last : y 3 = Y) :
    Exit w A e X (Q H) Y a s := by
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,z,b] at eq
    exact short.ne eq
  subst q
  have left := (d.agree 1 (by omega)).trans c
  have right := (d.agree 2 (by omega)).trans z
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner left
    have hi := h.winner right
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨(d.agree 0 (by omega)).trans b,left,right,(d.agree 3 (by omega)).trans last,fo,cp⟩
lemma lag_unique (fo : ForkAt w A (e i) (e (i+1)) (e a) (e (a+1)) s)
    (win : spanLabel e a = Q H)
    (init : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l) (le : l ≤ s) : l = s := by
  by_cases eq : spanLabel e j = Q H
  · exact forkUnique (h.relocate init rfl (eq.trans win.symm)) fo
  obtain ⟨d,fork⟩ := (h.rank.lower a j).mp (by rw [win]; exact h.higher eq)
  have := forkUnique fo (forkChain init fork)
  omega
lemma key_of_turn (t : Turn (spanLabel e) price X (Q H) Y) (short : X < Q H)
    (eq : ∀ i s, Exit w A e X (Q H) Y i s → s = u) :
    KeyAt w A e price Y u := by
  obtain ⟨x,live,cheap,b,c,z,last⟩ := t.spell
  obtain ⟨n,off⟩ := h.available
  intro i j first better
  obtain ⟨a,l,p,s,f,q,r,_,v⟩ := h.rank.bid h.finite off live cheap
    (i := j) (by rwa [last]) 0
  have t' := h.exit_of_bid v short b c z last
  have lag := h.lag_unique t'.fork t'.two v.initial v.win.pay.shift
  rw [← eq _ _ t',← lag]
  exact h.relocate v.initial (t'.next.trans first.symm) rfl
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H J Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfReceipt (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (fo : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) s)
    (pos : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) (2*(e (i+1)-e i)-s) := by
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,large,gt,eq⟩ := h.freeLabel self n
  have az := (h.count_unique eq).trans self
  have an : spanLabel e (a+1) ≠ J := fun e' => ne (eq.symm.trans e')
  have next := h.unique_next g self ne eq.symm
  have init := h.relocate fo next eq.symm
  obtain ⟨p,t,f,q,r,v⟩ := off (a+2) (by omega) _ _ init
  obtain ⟨rfl,rfl,_⟩ := h.local_step g az an v init.nn
  have hit := v.restoreOne h.actual h.basic rfl rfl
  have back := v.back
  have turn := v.fork
  rw [show a+2-1 = a+1 by omega] at hit back turn
  have lag := forkUnique turn init
  have len := ((h.literal.code _ _).mp eq).1
  have : e (a+1+1) = e (a+2) := rfl
  rw [show 2*p-t = 2*(e (i+1)-e i)-s by omega] at hit
  exact h.switchK (i := a+1) (j := a) hit.swapEnds (by omega) eq (by omega)
end Book
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma keyR (turn : Turn (spanLabel e) price (Q 1) (Q 2) Y) :
    KeyAt w A e price Y α :=
  h.key_of_turn turn h.shortGap (fun _ _ u => (h.exitD u).1)
lemma shortJ : J < Q 2 := by
  obtain ⟨a,v,_⟩ := h.sample
  have low := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have lt := h.self_short low (j := a+2) (by omega)
  rwa [v.begin_,v.two] at lt
lemma keyD : KeyAt w A e price (Q 1) β := by
  refine h.key_of_turn h.departure.turn h.shortJ ?_
  intro i s v
  exact forkUnique v.fork (h.dw v.next v.two)
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x y p α β : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j t J : ℕ}
lemma half_impossible (g : HardEnd w A) (one : ReturnTo w A a b)
    (two : ReturnTo w A x y) (size : y-x = 2*(b-a))
    (near : b-a-α < A.len) (front : Block w w a x α)
    (back : Tail w w b y (2*(b-a)-α)) : False := by
  have := one.span g
  have := one.later
  have cp : Block w w a x (b-a) := by
    intro k lo hi
    rcases lt_or_ge k α with lt|ge
    · exact front _ lo lt
    have eq := one.hit.same one.start (k-(b-a)) (by omega) (by omega)
    have other := back (k-2*(b-a)) (by omega) (by omega)
    rw [show b+(k-(b-a)) = a+k by omega,
        show a+(k-(b-a)) = b+(k-2*(b-a)) by omega] at eq
    rw [show y+(k-2*(b-a)) = x+k by omega] at other
    exact eq.trans other
  have mid := moveEnd cp one.hit (by omega) (by omega)
  have := two.first _ (by omega) mid
  omega
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma noPenultimate (turn : Turn (spanLabel e) price (Q 1) (Q 2) J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) (end_ : spanLabel e (i+1) = J)
    (pos : 0 < counts w C e j)
    (paid : Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-β)) : False := by
  have rise := (h.selfRise h.departure.greatest z ne).2
  rw [end_] at rise
  have key := h.keyR turn
  have ft := key (i+1) i end_ rise
  have recpt := h.selfReceipt h.departure.greatest z ne ft pos
  have size := recpt.unique paid
  obtain ⟨a,u,_⟩ := h.sample
  have tiny := h.smallCount u.next
  have xd : 0 < counts w C e (a+3) := by omega
  have recD := h.selfReceipt h.departure.greatest z ne ft xd
  have lo := h.prefers (a+3) (i+1) xd (h.isSelf h.departure.greatest end_)
  rw [end_] at lo
  have fd := key (i+1) (a+3) end_ lo
  have gap := h.span
  have len := h.labelSize u.next
  obtain ⟨_,_,_,bound⟩ := h.exactBoundary (i := i) (j := a+3) (by omega)
  have := (bound _ recD.copy).1
  exact half_impossible h.best.left (h.step i) (h.step (a+3))
    (by omega) (by omega) (ft.common.flip.trans fd.common) recD.copy
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Routine (w : Line) (A : Marker) (e : ℕ → ℤ) (price y : Seq)
    (B : ℤ) (t : ℕ) : Prop where
  live : Often (spanLabel e) y (t+1)
  least : Cheapest (spanLabel e) price y t
  localize : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r → q = 1
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma bidAt (v : Routine w A e price y B t) (seen : Present (spanLabel e) X)
    (lo : price X ≤ price (y t)) (ne : y t ≠ X) :
    ∃ a i l p s f r, spanLabel e i = X ∧ Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨j,_,eq⟩ := v.live.present (i := t) (by omega) 0
  obtain ⟨i,_,hit⟩ := seen 0
  have lt : price (spanLabel e i) < price (y t) := by
    rw [hit]
    refine lt_of_le_of_ne lo ?_
    intro same
    exact ne (eq.symm.trans ((h.rank.separates _ _ (by rw [eq,hit,same])).trans hit))
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ := h.rank.bid h.finite off v.live v.least lt 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma endWinner (v : Routine w A e price y B t) (ne : y t ≠ Q H) :
    ∃ a i l p s f r, spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨a,i,l,p,s,f,q,r,_,hit,d⟩ := h.bid v.live v.least ne 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma nextGreatest (g : Greatest (spanLabel e) price J)
    (v : Routine w A e price y B (t+1)) (last : y t = J) : y (t+1) = Q H := by
  by_contra ne
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := h.endWinner v ne
  have lt := d.comparator h.rank
  obtain ⟨u,_,eq⟩ := v.live.present (i := t+1) (by omega) 0
  rw [Nat.add_sub_cancel,last,← eq] at lt
  exact lt.not_ge (g.peak u)
lemma nextShort (v : Routine w A e price y B (t+2))
    (low : y t < Q H) (last : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact low.ne ((d.copies h.literal (k := t) (by omega) (by omega)).trans last)
  have hit := (d.agree (t+1) (by omega)).trans last
  rw [← Nat.add_assoc] at hit
  have high := h.winner hit
  have gt : 0 < counts w C e (a+t+1) := by rw [high]; exact h.pos
  have win := d.win
  rw [← Nat.add_assoc] at win
  have rise := h.partial_one (i := a+t) win gt
  have le := (h.label_le gt (gt.trans rise)).mpr rise.le
  rw [hit,d.agree t (by omega)] at le
  exact low.not_ge le
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma localExit (d : Bid w A e (spanLabel e) y a (t+3) i l p s f B 1 r)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    Exit w A e X (Q H) (y (t+3)) (a+t) s := by
  have x := (d.agree (t+1) (by omega)).trans c
  have u := (d.agree (t+2) (by omega)).trans z
  have last := d.agree (t+3) le_rfl
  have win := d.win
  rw [← Nat.add_assoc] at x u last win
  have zero : r = 0 := by
    by_contra! bad
    have tag := d.tag
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner u
    have := h.partial_one (i := a+t+1) win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := win.completeFrom h.actual h.basic zero (u := a+t) (by omega)
  have fo := win.fork
  rw [show a+t+3-1 = a+t+2 by omega] at fo cp
  exact ⟨(d.agree t (by omega)).trans b,x,u,last,fo,cp⟩
lemma nextTurn (v : Routine w A e price y B (t+3))
    (turn : Turn (spanLabel e) price X (Q H) Y)
    (fixed : ∀ i s Z, Exit w A e X (Q H) Z i s → s = α)
    (key : KeyAt w A e price Y α)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    y (t+3) = Y := by
  by_contra ne
  have up := turn.least (y (t+3)) (by
    intro N
    obtain ⟨a,le,g⟩ := v.live N
    refine ⟨a+t,by omega,(g t (by omega)).trans b,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans c
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans z
    rw [Nat.add_assoc]
    exact g _ (by omega))
  have seen : Present (spanLabel e) Y := by
    intro N
    obtain ⟨a,le,_,_,_,last⟩ := turn.word N
    exact ⟨a+3,by omega,last⟩
  obtain ⟨a,i,l,p,s,f,r,eq,d⟩ := h.bidAt v seen up ne
  have ex := h.localExit d b c z
  have split := fixed _ _ _ ex
  have init := d.initial
  rw [← Nat.add_assoc] at init
  have tie := h.lag_unique ex.fork ex.two init d.win.pay.shift
  have gt := h.higher (i := i) (by
    intro same
    exact h.notTriple turn.word (eq.symm.trans same))
  have alt := key i (a+t+2) eq (by rwa [ex.two,← eq])
  have low := init.low
  rw [tie,split,alt.high] at low
  omega
end Book
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma nextD (v : Routine w A e price y B (t+3)) (b : y t = J)
    (c : y (t+1) = Q 2) (z : y (t+2) = Q 2) : y (t+3) = Q 1 := by
  refine h.nextTurn v h.departure.turn ?_ h.keyD b c z
  intro i s Z u
  have eq := h.kJ u.begin_ (j := i+2) (by rw [h.winner u.two]; omega)
  have := eq.unique u.restore
  have := h.labelSize u.two
  have : e (i+2+1) = e (i+3) := rfl
  omega
lemma nextR (turn : Turn (spanLabel e) price (Q 1) (Q 2) Y)
    (v : Routine w A e price y B (t+3)) (b : y t = Q 1)
    (c : y (t+1) = Q 2) (z : y (t+2) = Q 2) : y (t+3) = Y :=
  h.nextTurn v turn (fun _ _ _ u => (h.exitD u).1) (h.keyR turn) b c z
lemma afterD (maximal : cap w C S = 2) (v : Routine w A e price y B (t+2))
    (b : y t = Q 2) (c : y (t+1) = Q 1) : y (t+2) = Q 2 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := d.copies h.literal (k := t) (by omega) (by omega)
    exact h.shortGap.ne (c.symm.trans (eq.symm.trans b))
  have gt := (d.agree (t+1) (by omega)).trans c
  have := h.smallCount gt
  have rise := h.partial_target d.win (by rw [show a+(t+2)-1 = a+(t+1) by omega,this]; omega)
  rw [show a+(t+2)-1 = a+(t+1) by omega] at rise
  have := h.count_bound (a+(t+2))
  have eq := h.atCount (i := a+(t+2)) (n := 2) (by omega) (by omega)
  exact ne ((d.agree _ le_rfl).symm.trans eq)
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingWheel
open CurlingWords CurlingCycle
structure Plan (b : Seq) (n δ X W D : ℕ) : Prop where
  seed : (n = 0 ∧ δ = 1 ∧ X ≠ W) ∨ (0 < n ∧ δ = 0 ∧ X = D)
  different : D ≠ W
  away : ∀ i, i ≤ n → b i ≠ W ∧ b i ≠ D
  unique : ∀ i j, i ≤ n → j ≤ n → b i = b j → i = j
def phase (n δ i : ℕ) : ℕ :=
  if i < δ+(n+6) then i-δ else
  if i < δ+2*(n+6) then i-(δ+(n+6)) else i-(δ+2*(n+6))
def face (b : Seq) (n W D i : ℕ) : ℕ :=
  if i ≤ n then b i else if i = n+3 then D else W
def wheel (b : Seq) (n δ X W D : ℕ) : Seq := fun i =>
  if i = 0 then X else face b n W D (phase n δ i)
variable {b : Seq} {n δ X W D i j t q r : ℕ}
lemma phase_size (hi : i < δ+3*(n+6)) : phase n δ i < n+6 := by
  unfold phase
  split_ifs <;> omega
lemma phase_at (lo : δ ≤ i) :
    i = δ+phase n δ i ∨ i = δ+(n+6)+phase n δ i ∨
      i = δ+2*(n+6)+phase n δ i := by
  unfold phase
  split_ifs <;> omega
lemma phase_next (lo : δ ≤ i) (hi : i+1 < δ+3*(n+6)) :
    phase n δ (i+1) = phase n δ i + 1 ∨
      (phase n δ i = n+5 ∧ phase n δ (i+1) = 0) := by
  unfold phase
  split_ifs <;> omega
lemma phase_step (lo : δ ≤ i) (hi : i < δ+2*(n+6)) :
    phase n δ (i+(n+6)) = phase n δ i := by
  unfold phase
  split_ifs <;> omega
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma shift : δ ≤ 1 := by have := h.seed; omega
lemma first : wheel b n δ X W D 1 ≠ W := by
  have := h.seed
  have k : phase n δ 1 ≤ n := by unfold phase; split_ifs <;> omega
  rw [wheel,ite_eq_right (by omega),face,ite_eq_left k]
  exact (h.away _ k).1
lemma changed : wheel b n δ X W D 0 ≠ wheel b n δ X W D (n+6) := by
  change X ≠ _
  rw [wheel,ite_eq_right (by omega),face]
  rcases h.seed with ⟨e,d,x⟩|⟨_,d,x⟩
  · rw [show phase n δ (n+6) = 5 by unfold phase; split_ifs <;> omega,
        ite_eq_right (by omega),ite_eq_right (by omega)]
    exact x
  rw [show phase n δ (n+6) = 0 by unfold phase; split_ifs <;> omega,
      ite_eq_left (by omega),x]
  exact (h.away _ (Nat.zero_le n)).2.symm
lemma two : wheel b n δ X W D 0 ≠ wheel b n δ X W D 2 := by
  change X ≠ _
  rw [wheel,ite_eq_right (by omega),face]
  have := h.shift
  rw [show phase n δ 2 = 2-δ by unfold phase; split_ifs <;> omega]
  rcases h.seed with ⟨e,d,x⟩|⟨_,d,x⟩
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact x
  rw [x]
  split_ifs with lo
  · exact (h.away _ lo).2.symm
  · omega
  exact h.different
lemma same_face (_hi : i ≤ n+5) (_hj : j ≤ n+5)
    (ne : face b n W D i ≠ W) (eq : face b n W D i = face b n W D j) : i = j := by
  unfold face at ne eq
  by_cases li : i ≤ n
  · rw [ite_eq_left li] at eq
    split_ifs at eq with lj
    · exact h.unique i j li lj eq
    · exact ((h.away i li).2 eq).elim
    exact ((h.away i li).1 eq).elim
  rw [ite_eq_right li] at ne eq
  have ix : i = n+3 := by
    by_contra bad
    exact ne (ite_eq_right bad)
  rw [ite_eq_left ix] at eq
  split_ifs at eq with lj
  · exact ((h.away j lj).2 eq.symm).elim
  · omega
  exact (h.different eq).elim
lemma atW (hi : i ≤ n+5) (eq : face b n W D i = W) :
    i = n+1 ∨ i = n+2 ∨ i = n+4 ∨ i = n+5 := by
  unfold face at eq
  split_ifs at eq with lo
  · exact ((h.away _ lo).1 eq).elim
  · exact (h.different eq).elim
  omega
end Plan
end OMA.CurlingWheel

namespace OMA.CurlingWheel
open CurlingWords CurlingCycle
variable {b : Seq} {n δ X W D i j t q r : ℕ}
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma unique_shift (pos : 0 < i) (hi : i+q < 3*(n+6))
    (ne : wheel b n δ X W D i ≠ W)
    (same : wheel b n δ X W D i = wheel b n δ X W D (i+q)) : n+6 ∣ q := by
  unfold wheel at ne same
  rw [ite_eq_right pos.ne'] at ne same
  rw [ite_eq_right (by omega)] at same
  have f : phase n δ i < n+6 := phase_size (by omega)
  have g : phase n δ (i+q) < n+6 := phase_size (by omega)
  have eq := h.same_face (by omega) (by omega) ne same
  have := h.shift
  have := phase_at (n := n) (show δ ≤ i by omega)
  have := phase_at (n := n) (show δ ≤ i+q by omega)
  rcases (show q = 0 ∨ q = n+6 ∨ q = 2*(n+6) by omega) with a|a|a
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩
lemma cannot_run (pos : 0 < i) (hi : i+2 < 3*(n+6))
    (x : wheel b n δ X W D i = W) (y : wheel b n δ X W D (i+1) = W)
    (z : wheel b n δ X W D (i+2) = W) : False := by
  have := h.shift
  have f (k : ℕ) (lo : i ≤ k) (le : k ≤ i+2)
      (eq : wheel b n δ X W D k = W) :
      phase n δ k = n+1 ∨ phase n δ k = n+2 ∨
        phase n δ k = n+4 ∨ phase n δ k = n+5 := by
    rw [wheel,ite_eq_right (by omega)] at eq
    have l : phase n δ k < n+6 := phase_size (by omega)
    exact h.atW (by omega) eq
  have := f i le_rfl (by omega) x
  have := f (i+1) (by omega) (by omega) y
  have := f (i+2) (by omega) le_rfl z
  have := phase_next (n := n) (show δ ≤ i by omega) (by omega)
  have : phase n δ (i+1+1) = phase n δ (i+2) := rfl
  have := phase_next (n := n) (show δ ≤ i+1 by omega) (by omega)
  omega
lemma spelling (stop : t ≤ 3*(n+6)) : Spelling (wheel b n δ X W D) W t (n+6) :=
  ⟨by omega,stop,h.first,h.changed,
    fun _ _ pos hi => h.unique_shift pos (hi.trans_le stop),
    fun _ pos hi => h.cannot_run pos (hi.trans_le stop)⟩
lemma nearEnd (lo : 2*(n+6) ≤ i+1) (hi : i ≤ 2*(n+6))
    (short : i < 2*(n+6)+δ) : wheel b n δ X W D i = W := by
  have := h.shift
  have mid : phase n δ i = n+4 ∨ phase n δ i = n+5 := by
    unfold phase
    split_ifs <;> omega
  rw [wheel,ite_eq_right (by omega),face,ite_eq_right (by omega),ite_eq_right (by omega)]
lemma window (stop : t < δ+3*(n+6)) (test : Test (wheel b n δ X W D) t q r) :
    q = n+6 ∧ 3*q ≤ t+r ∧ wheel b n δ X W D (t-q) = W := by
  have := h.shift
  rcases test.window (h.spelling (by omega)) with ⟨_,_,_,bad⟩|⟨eq,bound⟩
  · exact (h.two bad).elim
  have := test.tag
  exact ⟨eq,by omega,h.nearEnd (by omega) (by omega) (by omega)⟩
lemma repeats (pos : 0 < i) (hi : i < δ+2*(n+6)) :
    wheel b n δ X W D i = wheel b n δ X W D (i+(n+6)) := by
  have := h.shift
  unfold wheel
  rw [ite_eq_right pos.ne',ite_eq_right (by omega),phase_step (by omega) hi]
end Plan
end OMA.CurlingWheel

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
structure Circuit (w : Line) (C : Marker) (e : ℕ → ℤ) (price Q b : Seq)
    (J n δ X : ℕ) : Prop extends Plan b n δ X (Q 2) (Q 1) where
  finish : b n = J
  turn : Turn (spanLabel e) price (Q 1) (Q 2) (b 0)
  path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1)
  self : ∀ i, spanLabel e i = b 0 → counts w C e i = 0
  prior : n = 0 → ∀ i, spanLabel e i = X → counts w C e i = 0 ∧ spanLabel e i ≠ J
  often : Often (spanLabel e) (wheel b n δ X (Q 2) (Q 1)) (δ+n+1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y b : Seq}
  {a i j u n k q r t J δ X : ℕ}
lemma Stream.selfSource (h : Stream w A C R S B M L e)
    (zero : counts w C e u = 0) (pos : 0 < counts w C e j)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Tail w w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) :
    counts w C e j ≤ counts w C e i + 1 := by
  obtain ⟨_,p⟩ := h.zero zero
  obtain ⟨_,v⟩ := h.positive pos
  obtain ⟨_,_,last⟩ := v.endLeg h.ready (h.late (j+1))
  have := sharpSelf p last h.best h.actual h.ca h.right cp
  exact copy_count h.best.toEndPair (h.step j) last fo.common.flip (by omega) fo.bound
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma endOfWheel (maximal : cap w C S = 2)
    (g : Turn (spanLabel e) price (Q 1) (Q 2) J)
    (z : counts w C e u = 0) (ne : spanLabel e u ≠ J) (end_ : spanLabel e (u+1) = J)
    (win : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have two := h.winner win
  have := h.selfSource z (by omega : 0 < counts w C e j) fo cp.copy
  have := h.count_bound i
  have notW := h.literal.different fo
  have one : counts w C e i = 1 := by
    by_contra! bad
    exact notW ((h.atCount (i := i) (n := 2) (by omega) (by omega)).trans win.symm)
  have eq := forkUnique fo (h.dw (h.atCount one (by omega)) win)
  rw [eq,h.labelSize win] at cp
  exact h.noPenultimate g z ne end_ (by omega : 0 < counts w C e j) cp
lemma localWheel (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X)
    (stop : t < δ+3*(n+6)) (prefix_ : ∀ k, k < t → y k = wheel b n δ X (Q 2) (Q 1) k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := v.positive
  have test := v.test h.literal (by omega)
  have obs : OMA.CurlingCycle.Test (wheel b n δ X (Q 2) (Q 1)) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← prefix_ k (by omega),← prefix_ (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨size,bound,mid⟩ := c.toPlan.window stop obs
  have := v.tag
  have atW : spanLabel e (a+t-q) = Q 2 := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega),prefix_ _ (by omega),mid]
  have eq := h.winner atW
  have zero : r = 0 := by
    have tag := v.tag
    by_contra! bad'
    have : r = 1 := by omega
    subst r
    have := h.partial_target v.win (by omega)
    have := h.count_bound (a+t)
    omega
  have := c.toPlan.shift
  have empty : n = 0 := by have := c.seed; omega
  have off : δ = 1 := by have := c.seed; omega
  have first : spanLabel e a = X :=
    (v.agree 0 (by omega)).trans (prefix_ 0 (by omega))
  obtain ⟨z,ne⟩ := c.prior empty _ first
  have last : b 0 = J := by rw [← empty]; exact c.finish
  have next : spanLabel e (a+1) = J := by
    rw [v.agree 1 (by omega),prefix_ 1 (by omega),empty,off]
    exact last
  have turn := c.turn
  rw [last] at turn
  exact h.endOfWheel maximal turn z ne next atW v.win.fork
    (v.win.completeFrom h.actual h.basic zero (by omega))
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingWheel
open CurlingWords
structure Moves (b y : Seq) (n W D t : ℕ) : Prop where
  self : ∀ k, k < n → 1 ≤ t → y (t-1) = b k → y t = b (k+1)
  last : 1 ≤ t → y (t-1) = b n → y t = W
  jw : 2 ≤ t → y (t-2) = b n → y (t-1) = W → y t = W
  dw : 2 ≤ t → y (t-2) = D → y (t-1) = W → y t = W
  wd : 2 ≤ t → y (t-2) = W → y (t-1) = D → y t = W
  jww : 3 ≤ t → y (t-3) = b n → y (t-2) = W → y (t-1) = W → y t = D
  dww : 3 ≤ t → y (t-3) = D → y (t-2) = W → y (t-1) = W → y t = b 0
variable {b y : Seq} {n δ X W D t : ℕ}
/-- Once the preceding letters are known at their phases, the same seven
transitions force the next letter for either initial segment. -/
lemma Moves.readFace (rule : Moves b y n W D t)
    (lo : δ+n+1 ≤ t) (stop : t < δ+3*(n+6)) (seed : 0 < δ+n)
    (seen : ∀ k j : ℕ, 0 < k → k < t → j < n+6 →
      j+k = phase n δ t ∨ j+k = n+6+phase n δ t → y (t-k) = face b n W D j) :
    y t = face b n W D (phase n δ t) := by
  have large := phase_at (n := n) (show δ ≤ t by omega)
  have size := phase_size stop
  have letter (k j : ℕ) (pos : 0 < k) (past : k < t) (small : j ≤ n)
      (hit : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
      y (t-k) = b j := by rw [seen k j pos past (by omega) hit,face,ite_eq_left small]
  have low (k j : ℕ) (pos : 0 < k) (past : k < t)
      (fit : n < j ∧ j < n+6 ∧ j ≠ n+3)
      (hit : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
      y (t-k) = W := by
    rw [seen k j pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_right fit.2.2]
  have middle (k : ℕ) (pos : 0 < k) (past : k < t)
      (hit : n+3+k = phase n δ t ∨ n+3+k = n+6+phase n δ t) :
      y (t-k) = D := by
    rw [seen k (n+3) pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_left rfl]
  rw [face]
  rcases Nat.eq_zero_or_pos (phase n δ t) with z|p
  · rw [ite_eq_left (by omega),z]
    exact rule.dww (by omega) (middle 3 (by omega) (by omega) (by omega))
      (low 2 (n+4) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+5) (by omega) (by omega) (by omega) (by omega))
  by_cases le : phase n δ t ≤ n
  · rw [ite_eq_left le]
    have step := rule.self (phase n δ t-1) (by omega) (by omega)
      (letter 1 _ (by omega) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel p] at step
  rw [ite_eq_right le]
  by_cases hit : phase n δ t = n+3
  · rw [ite_eq_left hit]
    exact rule.jww (by omega) (letter 3 n (by omega) (by omega) le_rfl (by omega))
      (low 2 (n+1) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+2) (by omega) (by omega) (by omega) (by omega))
  rw [ite_eq_right hit]
  rcases (show phase n δ t = n+1 ∨ phase n δ t = n+2 ∨
      phase n δ t = n+4 ∨ phase n δ t = n+5 by omega) with a|a|a|a
  · exact rule.last (by omega) (letter 1 n (by omega) (by omega) le_rfl (by omega))
  · exact rule.jw (by omega) (letter 2 n (by omega) (by omega) le_rfl (by omega))
      (low 1 (n+1) (by omega) (by omega) (by omega) (by omega))
  · exact rule.wd (by omega) (low 2 (n+2) (by omega) (by omega) (by omega) (by omega))
      (middle 1 (by omega) (by omega) (by omega))
  exact rule.dw (by omega) (middle 2 (by omega) (by omega) (by omega))
    (low 1 (n+4) (by omega) (by omega) (by omega) (by omega))
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma look (lo : δ+n+1 ≤ t) (stop : t < δ+3*(n+6))
    (prefix_ : ∀ i, i < t → y i = wheel b n δ X W D i)
    (k j : ℕ) (pos : 0 < k) (past : k < t) (fit : j < n+6)
    (step : j+k = phase n δ t ∨ j+k = n+6+phase n δ t) :
    y (t-k) = face b n W D j := by
  have := h.shift
  have a := phase_at (n := n) (show δ ≤ t-k by omega)
  have u := phase_at (n := n) (show δ ≤ t by omega)
  have s : phase n δ (t-k) < n+6 := phase_size (by omega)
  rw [prefix_ _ (by omega),wheel,ite_eq_right (by omega),
    show phase n δ (t-k) = j by omega]
lemma read (lo : δ+n+1 ≤ t) (stop : t < δ+3*(n+6))
    (prefix_ : ∀ i, i < t → y i = wheel b n δ X W D i)
    (rule : Moves b y n W D t) : y t = wheel b n δ X W D t := by
  rw [wheel,ite_eq_right (by omega)]
  exact rule.readFace lo stop (by have := h.seed; omega) (h.look lo stop prefix_)
end Plan
end OMA.CurlingWheel

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q y b : Seq} {n t J δ X : ℕ}
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
/-- The path and the low-case hypotheses give five moves. Only WD and DWW
depend on the way this path was entered. -/
lemma movesFrom (finish : b n = J)
    (path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1))
    (v : Routine w A e price y B t)
    (wd : ∀ j, t = j+2 → y j = Q 2 → y (j+1) = Q 1 → y (j+2) = Q 2)
    (dww : ∀ j, t = j+3 → y j = Q 1 → y (j+1) = Q 2 → y (j+2) = Q 2 → y (j+3) = b 0) :
    Moves b y n (Q 2) (Q 1) t := by
  have short : b n < Q 2 := by rw [finish]; exact h.shortJ
  constructor
  · intro k lt le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel]
    intro eq
    obtain ⟨a,_,copy⟩ := v.live 0
    have atK := path k lt (a+j) ((copy j (by omega)).trans eq)
    rw [← copy (j+1) (by omega),← Nat.add_assoc]
    exact atK
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel,finish]
    exact h.nextGreatest h.departure.greatest v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact short)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact h.shortGap)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact wd j rfl
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
    rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega,finish]
    exact h.nextD v
  intro le
  obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
  rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega]
  exact dww j rfl
lemma wheelLive (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X) :
    Often (spanLabel e) (wheel b n δ X (Q 2) (Q 1)) (δ+3*(n+6)) := by
  obtain ⟨z,live,start,cheap⟩ := c.often.walk h.finite price (k := δ+3*(n+6)) (by omega)
  apply live.change
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro stop
    by_cases small : t < δ+n+1
    · exact start _ small
    have pre : ∀ i, i < t → z i = wheel b n δ X (Q 2) (Q 1) i :=
      fun i lt => ih i lt (by omega)
    have v : Routine w A e price z B t :=
      ⟨live.shortenWord (by omega),cheap t (by omega) stop,
        fun {_ _ _ _ _ _ _ _} d => h.localWheel maximal c stop pre d⟩
    apply c.toPlan.read (by omega) stop pre
    apply h.movesFrom c.finish c.path v
    · rintro j rfl
      exact h.afterD maximal v
    rintro j rfl
    exact h.nextR c.turn v
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.F1
namespace FourReturns
open EventWidth
inductive Token
  | W | D | N | J
  deriving DecidableEq
open Token
instance : Fintype Token := ⟨{W, D, N, J}, by intro t; cases t <;> simp⟩
variable {x : ℕ → Token} {a b k m q s t cut : ℕ}
structure MatchAt (x : ℕ → Token) (s m : ℕ) : Prop where
  pos : 0 < m
  mid : x (s+m) = W
  shift : ∀ i, 0 < i → i < 2*m → x (s+i) = x (s+i+m)
lemma MatchAt.copy (r : MatchAt x s m) (i : ℕ) (hi : 0 < i) (end_ : i < 2*m) :
    x (s+i) = x (s+m+i) := by
  rw [show s+m+i = s+i+m by omega]
  exact r.shift i hi end_
lemma MatchAt.collision (r : MatchAt x s m) (h : MatchAt x s q)
    (ban : NoCube x 0) (lt : m < q) (different : x (s+3*m) ≠ W) : False := by
  have pos := r.pos
  by_cases le : q ≤ 2*m
  · apply different
    have last := h.copy (3*m-q) (by omega) (by omega)
    rw [show s+q+(3*m-q) = s+3*m by omega] at last
    rw [← last]
    by_cases eq : q = 2*m
    · rw [show 3*m-q = m by omega]
      exact r.mid
    have left := r.copy (2*m-q) (by omega) (by omega)
    have right := h.copy (2*m-q) (by omega) (by omega)
    rw [show s+m+(2*m-q) = s+(3*m-q) by omega] at left
    rw [show s+q+(2*m-q) = s+m+m by omega] at right
    exact left.symm.trans (right.trans ((r.shift m pos (by omega)).symm.trans r.mid))
  · apply ban (s+q) (by omega) m pos
    intro i hi
    have right := h.copy (i+m) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at right
    by_cases zero : i = 0
    · subst i
      simp only [Nat.add_zero] at right ⊢
      exact h.mid.trans (r.mid.symm.trans right)
    exact (h.copy i (by omega) (by omega)).symm.trans
      ((r.shift i (by omega) hi).trans right)
lemma MatchAt.transfer (r : MatchAt x s m) (end_ : a = s+3*m)
    (fits : 3*m ≤ k) (hb : k ≤ b) (same : PastEq x a b k) :
    MatchAt x (b-3*m) m ∧ x (b-3*m) = x s := by
  have pos := r.pos
  have tr (i : ℕ) (hi : i < 3*m) : x (b-3*m+i) = x (s+i) := by
    have e := same (3*m-i-1) (by omega)
    rw [show a-(3*m-i-1+1) = s+i by omega,
        show b-(3*m-i-1+1) = b-3*m+i by omega] at e
    exact e.symm
  refine ⟨⟨pos,(tr m (by omega)).trans r.mid,?_⟩,by simpa using tr 0 (by omega)⟩
  intro i ip ih
  rw [Nat.add_assoc (b-3*m) i m,tr i (by omega),tr (i+m) (by omega),
    ← Nat.add_assoc s i m]
  exact r.shift i ip ih
structure Data (x : ℕ → Token) (cut : ℕ) : Prop where
  ban : NoCube x 0
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  needJ : ∀ t ≥ cut, x t = J → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = N
  needD : ∀ t ≥ cut, x t = D → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = J
  forceJ : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = N → x (s+3*m) = J
  forbidW : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = J → x (s+3*m) ≠ W
def Paid (x : ℕ → Token) (t : ℕ) : Prop := x t = J ∨ x t = D
def Bill (x : ℕ → Token) (t c : ℕ) : Prop :=
  ∃ s m, t = s+3*m ∧ MatchAt x s m ∧
    ((x t = J ∧ x s = N ∧ c = s-1) ∨ (x t = D ∧ x s = J ∧ c = s))
lemma Data.pay (h : Data x cut) (ht : cut ≤ t) (p : Paid x t) :
    ∃ c, Bill x t c := by
  rcases p with e|e
  · obtain ⟨u,v,eq,r,src⟩ := h.needJ t ht e
    exact ⟨u-1,u,v,eq,r,Or.inl ⟨e,src,rfl⟩⟩
  · obtain ⟨u,v,eq,r,src⟩ := h.needD t ht e
    exact ⟨u,u,v,eq,r,Or.inr ⟨e,src,rfl⟩⟩
lemma Bill.back {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    c ≤ t ∧ Paid x c := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,rfl⟩|⟨_,src,rfl⟩
  · exact ⟨by omega,Or.inr ((h.pair u).mp src).2⟩
  · exact ⟨by omega,Or.inl src⟩
lemma Bill.raw {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    ∃ u v, t = u+3*v ∧ MatchAt x u v ∧ x t ≠ W ∧
      u = (if x c = D then c+1 else c) := by
  obtain ⟨u,v,e,r,either⟩ := p
  refine ⟨u,v,e,r,?_⟩
  rcases either with ⟨ans,src,rfl⟩|⟨ans,src,rfl⟩
  · obtain ⟨pos,prev⟩ := (h.pair u).mp src
    rw [ite_eq_left prev]
    exact ⟨by simp [ans],by omega⟩
  · simp [src,ans]
lemma Bill.unique {c : ℕ} (p : Bill x a c) (r : Bill x b c)
    (h : Data x cut) : a = b := by
  obtain ⟨u,v,ea,f,da,eu⟩ := p.raw h
  obtain ⟨y,z,eb,g,db,ey⟩ := r.raw h
  have same := eu.trans ey.symm
  rw [← same] at g eb
  rw [ea] at da
  rw [eb] at db
  rcases lt_trichotomy v z with lt|eq|lt
  · exact (f.collision g h.ban lt da).elim
  · omega
  · exact (g.collision f h.ban lt db).elim
lemma Bill.toJ {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = J) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b = J := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,ec⟩|⟨ans,_,_⟩
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forceJ (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final
  · simp [ans] at eq
lemma Bill.notW {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = D) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b ≠ W := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨ans,_,_⟩|⟨_,src,ec⟩
  · simp [ans] at eq
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forbidW (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final
theorem impossible (h : Data x cut) : False := by
  classical
  have one (t : ℕ) (lower : cut ≤ t) (hit : Paid x t) :
      ∃ c, Bill x t c := by
    exact h.pay lower hit
  choose! f bill using one
  have free : NoCube x cut := fun a _ => h.ban a (Nat.zero_le a)
  apply EventWidth.paid (f := f) free (Paid x)
  · intro t ht pt
    exact (bill t ht pt).back h
  · intro a ha b hb pa pb eq
    have left := bill a ha pa
    rw [eq] at left
    exact left.unique (bill b hb pb) h
  · intro d
    refine ⟨d+1,?_⟩
    intro a b ha hb sa sb same
    have aj (e : x a = J) : x b = J :=
      (bill a (by omega) (Or.inl e)).toJ h e (sa (Or.inl e)) hb same
    have bj (e : x b = J) : x a = J :=
      (bill b (by omega) (Or.inl e)).toJ h e (sb (Or.inl e)) ha same.symm
    have ad (e : x a = D) : x b ≠ W :=
      (bill a (by omega) (Or.inr e)).notW h e (sa (Or.inr e)) hb same
    have bd (e : x b = D) : x a ≠ W :=
      (bill b (by omega) (Or.inr e)).notW h e (sb (Or.inr e)) ha same.symm
    have prev : x (a-1) = x (b-1) := same 0 (by omega)
    have paired : x a = N ↔ x b = N := by
      rw [h.pair a,h.pair b,prev]
      exact ⟨fun e => ⟨by omega,e.2⟩,fun e => ⟨by omega,e.2⟩⟩
    cases ea : x a <;> cases eb : x b <;> simp [ea,eb] at aj bj ad bd paired ⊢
end FourReturns
end OMA.F1

namespace OMA.CurlingProof.F3Trace.Four
open OMA.F1.FourReturns
open OMA.F1.FourReturns.Token
def count : OMA.F1.FourReturns.Token → ℕ
  | J => 0
  | D => 1
  | W => 2
  | N => 3
structure Shape (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → OMA.F1.FourReturns.Token) (δ : ℤ)
    : Prop extends Coding w A e x where
  existsW : ∃ i, x i = W
  existsD : ∃ i, x i = D
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  starts : ∀ i, x i ≠ J → w (e i) = 2
  jump : ∀ i, x i = J → w (e i) = 3
  early : ∀ i, x i = W → δ+A.len ≤ e (i+1)-e i
  dw : ∀ i j, x i = D → x j = W →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ
  nd : ∀ i j, x i = N → x j = D →
    ∃ s, ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
  order : ∀ i j, Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j) → count (x j) ≤ count (x i)
  fullW : ∀ i j, x i = N → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j)
  partW : ∀ i j, x i = J → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ)
  extraD : ∀ i j, 1 < count (x i) → x j = D →
    ∃ k, e (j+1)-e j < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
  extraW : ∀ i j, x i = D → x j = W →
    ∃ k, e (j+1)-e j-δ < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → OMA.F1.FourReturns.Token}
  {i j n q r u cut : ℕ} {B M δ l s p f : ℤ}
lemma matchTrail (m : MatchAt x u q) : Trail x u q := by
  intro i il ih
  have cp := m.shift (i-u) (by omega) (by omega)
  rwa [show u+(i-u) = i by omega] at cp
lemma matchFrom (h : Shape w A e x δ) (v : Window w A e n l p s f B q r)
    (full : r = 0) (atU : n = u+3*q) (mid : x (n-q) = W) : MatchAt x u q := by
  have path := v.trail h.toCoding full atU.symm
  have pos := v.pos
  refine ⟨pos, ?_, ?_⟩
  · rw [path _ (by omega) (by omega), show u+q+q = n-q by omega]
    exact mid
  intro k kl kh
  exact path _ (by omega) (by omega)
namespace Shape
variable (h : Shape w A e x δ)
include h
lemma sourceJ (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j)) :
    x j = W ∧ x i = N := by
  have ne := h.extended cp le_rfl
  have order := h.order i j cp.copy
  have nD : x j ≠ D := by
    intro eq
    have big : 1 < count (x i) := by
      rw [eq] at order ne
      cases he : x i <;> simp [he, count] at order ne ⊢
    obtain ⟨k, gt, m, low⟩ := h.extraD i j big eq
    exact cp.maximal k gt m low
  have nj : x j ≠ J := by
    intro eq
    have hi := h.jump j eq
    have lo := cp.low
    rw [show e (j+1)-(e (j+1)-e j) = e j by omega] at lo
    omega
  cases ei : x i <;> cases ej : x j <;> simp [ei, ej, count] at ne order nD nj ⊢
lemma comparatorD (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (di : x i = D) : x j = W ∧ s = δ := by
  cases ej : x j with
  | W => exact ⟨rfl, forkUnique fork (h.dw i j di ej)⟩
  | D => exact (h.different fork (di.trans ej.symm)).elim
  | N =>
    obtain ⟨t, flip⟩ := h.nd j i ej di
    exact (forkOpposite fork flip).elim
  | J =>
    have flip := h.forkZero (h.jump j ej) (h.starts i (by simp [di]))
    exact (forkOpposite fork flip).elim
lemma sourceD (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ))
    (wj : x j = W) (pos : 0 < δ) : x i = J := by
  cases ei : x i with
  | W => exact (h.extended cp (by omega) (ei.trans wj.symm)).elim
  | D =>
    obtain ⟨k,gt,m,low⟩ := h.extraW i j ei wj
    exact (cp.maximal k gt m low).elim
  | N =>
    have lo := h.starts j (by simp [wj])
    exact (cp.maximal _ (by omega) (h.fullW i j ei wj)
      (by rwa [show e (j+1)-(e (j+1)-e j) = e j by omega])).elim
  | J => rfl
lemma needJ (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (jn : x n = J) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = N := by
  obtain ⟨k,wk⟩ := h.existsW
  have hi := h.jump n jn
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k 0
    (h.forkZero hi (h.starts k (by simp [wk])))
  have less : x (n-q) ≠ J := fun eq => h.different v.fork (jn.trans eq.symm)
  have zero := forkUnique v.fork (h.forkZero hi (h.starts _ less))
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have := v.pay.copied.span h.hard
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [zero, sub_zero] at cp
  obtain ⟨mid, src⟩ := h.sourceJ cp
  exact ⟨_, _, start, matchFrom h v all start mid, src⟩
lemma needD (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (dn : x n = D) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = J := by
  obtain ⟨k,wk⟩ := h.existsW
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k δ (h.dw n k dn wk)
  obtain ⟨mid, eq⟩ := h.comparatorD v.fork dn
  have pos : 0 < δ := by
    have nn := v.fork.nn
    have hi := v.fork.high
    have lo := h.starts n (by simp [dn])
    by_contra! bad
    rw [show s = 0 by omega, add_zero, lo] at hi
    omega
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have small := h.early _ mid
    rw [v.back, ← v.next] at small
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [eq] at cp
  exact ⟨_, _, start, matchFrom h v all start mid, h.sourceD cp mid pos⟩
lemma forceJ (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (nu : x u = N) : x (u+3*q) = J := by
  have cp := h.fullW _ _ nu m.mid
  have enough := fitsOfLow act cp (by have := (h.step (u+q)).later; omega)
    (by rw [show e (u+q+1)-(e (u+q+1)-e (u+q)) = e (u+q) by omega]
        exact h.starts _ (by simp [m.mid]))
  have high := h.force act good (s := 0) (by omega) m.pos (matchTrail m)
    (by rwa [sub_zero]) (by intro i lo hi; omega) (by rwa [sub_zero])
  by_contra bad
  rw [add_zero, h.starts _ bad] at high
  omega
lemma forbidW (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (ju : x u = J) : x (u+3*q) ≠ W := by
  intro endW
  have cp := h.partW _ _ ju m.mid
  obtain ⟨i, di⟩ := h.existsD
  have fork := h.dw i _ di m.mid
  have lo := fork.low
  have nn := fork.nn
  have enough := fitsOfLow act cp (by have := fork.before; omega)
    (by rwa [show e (u+q+1)-(e (u+q+1)-e (u+q)-δ) = e (u+q)+δ by omega])
  have pos := m.pos
  have midW : x (u+2*q) = W := by
    have eq := m.shift q pos (by omega)
    rw [show u+q+q = u+2*q by omega, m.mid] at eq
    exact eq.symm
  have shift := ((h.code (u+2*q) (u+3*q)).mp (midW.trans endW.symm)).2
  have high := h.force act good (s := δ) (by omega) pos (matchTrail m) cp
    (by intro k kl kh; exact shift k kl (by have := (h.dw i _ di midW).before; omega)) enough
  have := (h.dw i _ di endW).low
  omega
theorem impossible (act : Actual w B M) (base : 4*B ≤ e 0) : False := by
  have good : B ≤ e 0 := by have := act.bp; omega
  obtain ⟨T, off⟩ := h.offers act h.hard base
  apply OMA.F1.FourReturns.impossible (x := x) (cut := T)
  exact ⟨fun u _ q => h.noCube act good u q, h.pair,
    fun _ => h.needJ act good off, fun _ => h.needD act good off,
    fun _ _ _ => h.forceJ act good, fun _ _ _ => h.forbidW act good⟩
end Shape
end OMA.CurlingProof.F3Trace.Four

namespace OMA.CurlingProof
namespace F1Rows
namespace Triple
open F3Trace
open OMA.F1.FourReturns.Token
abbrev Letter := OMA.F1.FourReturns.Token
def lag (α β : ℤ) (x : Letter) : ℤ := if x = J then α else β
def cut (e : ℕ → ℤ) (x : ℕ → Letter) (α β : ℤ) (i : ℕ) : ℤ :=
  e i + lag α β (x i)
def cost (α β t : ℤ) (x : Letter) := if x = J then t-β else t-α
def origin (e : ℕ → ℤ) (x : ℕ → Letter) (α β t : ℤ) (i : ℕ) : ℤ :=
  e (i+1) - cost α β t (x i)
def paid (x : ℕ → Letter) (i : ℕ) := x i ≠ W
structure Shape (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → Letter)
    (α β k : ℤ) : Prop extends Coding w A e x where
  alphabet : ∀ i, x i ≠ N
  pos : 0 < α
  order : α < β
  suffix : 0 < k ∧ k ≤ α+1
  exampleW : ∃ j, x j = W ∧ w (e j+α-k) = 2 ∧ Tail w w (e j+α) (e j+β) k
  early : ∀ i, x i = W → β+A.len ≤ e (i+1)-e i
  starts : ∀ i, x i = D → w (e i) = 2
  dw : ∀ i j, x i = D → x j = W →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β
  js : ∀ i j, x i = J → x j ≠ J →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α
  span : ∀ i j, x i = D → x j = W → e (i+1)-e i-α = e (j+1)-e j-β
  nested : ∀ i j, x i = D → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (i+1)-e i)
  short : ∀ i j, x i = J → x j = W →
    ¬ Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-α)
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → Letter}
  {i j u a b n q r : ℕ} {B M α β k t s d f l p : ℤ}
lemma lower_at {t : ℕ → ℤ} (h : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (eq : t i = e i+s) : Lower w e t i j := by
  have := h.nn
  exact ⟨by omega,by rw [eq,show e i+s-e i = s by omega]; exact h.common,
    by rw [eq,show e i+s-e i = s by omega]; exact h.low⟩
lemma fork_tail (h : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (g : HardEnd w A) (le : k ≤ s+1) : Tail w w (e i+s) (e j+s) k :=
  h.join.sub (by have := g.pos; omega)
lemma restored_room (h : Coding w A e x)
    (match_ : Restored w (e (i+1)) (e (j+1)) d)
    (le : d ≤ e (j+1)-e j) : d < e (i+1)-e i+A.len := by
  by_contra! bad
  have span := (h.step i).span h.hard
  have step := (h.step i).later
  have := h.hard.pos
  have atI := (h.step i).start.copy match_.copy (by omega) step.le
  have := (h.step j).first _ (by omega) atI
  omega
namespace Shape
variable (h : Shape w A e x α β k)
include h
lemma split (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    (x i = J ∧ x j ≠ J ∧ s = α) ∨ (x i = D ∧ x j = W ∧ s = β) := by
  have neq := h.different f
  by_cases hi : x i = J
  · have nj : x j ≠ J := fun v => neq (hi.trans v.symm)
    exact Or.inl ⟨hi,nj,forkUnique f (h.js _ _ hi nj)⟩
  by_cases hj : x j = J
  · exact (forkOpposite f (h.js _ _ hj hi)).elim
  have ni := h.alphabet i
  have nj := h.alphabet j
  have pair : (x i = W ∧ x j = D) ∨ (x i = D ∧ x j = W) := by
    cases ei : x i <;> cases ej : x j <;> simp [ei,ej] at hi hj ni nj neq ⊢
  rcases pair with ⟨wi,dj⟩|⟨di,wj⟩
  · exact (forkOpposite f (h.dw _ _ dj wi)).elim
  exact Or.inr ⟨di,wj,forkUnique f (h.dw _ _ di wj)⟩
lemma versus (jW : x j = W) (pay : paid x i) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (lag α β (x i)) := by
  have hi := h.alphabet i
  unfold paid at pay
  have ne : x j ≠ J := by simp [jW]
  cases eq : x i with
  | N => exact (hi eq).elim
  | W => exact (pay eq).elim
  | D => exact h.dw _ _ eq jW
  | J => exact h.js _ _ eq ne
lemma decide_at (ne : x i ≠ x j) :
    (paid x i ∧ Lower w e (cut e x α β) i j) ∨
    (paid x j ∧ Lower w e (cut e x α β) j i) := by
  by_cases wi : x i = W
  · have d : paid x j := fun e => ne (wi.trans e.symm)
    exact Or.inr ⟨d,lower_at (h.versus wi d) rfl⟩
  by_cases wj : x j = W
  · exact Or.inl ⟨wi,lower_at (h.versus wj wi) rfl⟩
  by_cases ji : x i = J
  · exact Or.inl ⟨wi,lower_at (h.js i j ji (fun v => ne (ji.trans v.symm)))
      (by simp [cut,lag,ji])⟩
  have jj : x j = J := by
    have ni := h.alphabet i
    have nj := h.alphabet j
    cases ei : x i <;> cases ej : x j <;> simp [ei,ej] at wi wj ni nj ne ji ⊢
  exact Or.inr ⟨wj,lower_at (h.js j i jj ji) (by simp [cut,lag,jj])⟩
lemma at_sample (wj : x j = W) (same : Tail w w (e j+α) (e j+β) k)
    (pay : paid x i) : Tail w w (e j+α) (cut e x α β i) k := by
  have le := h.suffix.2
  have ord := h.order
  have enough : k ≤ lag α β (x i)+1 := by unfold lag; split <;> omega
  have tail := fork_tail (h.versus wj pay) h.hard enough
  unfold cut
  by_cases ji : x i = J
  · simpa only [lag,ite_eq_left ji] using tail.flip
  have eq : lag α β (x i) = β := ite_eq_right ji
  rw [eq] at tail ⊢
  exact same.trans tail.flip
lemma common (pa : paid x a) (pb : paid x b) :
    ∃ d, 0 < d ∧ w (cut e x α β a-d) = 2 ∧
      Tail w w (cut e x α β a) (cut e x α β b) d := by
  obtain ⟨j,wj,low,same⟩ := h.exampleW
  have left := h.at_sample wj same pa
  have right := h.at_sample wj same pb
  refine ⟨k,h.suffix.1,?_,left.flip.trans right⟩
  have eq := left (-k) le_rfl (by have := h.suffix.1; omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,low] at eq
  exact eq.symm
lemma ordered (hi : paid x i) (lt : i < j) : cut e x α β i < cut e x α β j := by
  obtain ⟨u,wu,_⟩ := h.exampleW
  have upper := (h.versus wu hi).bound
  have next := h.strict.monotone (show i+1 ≤ j by omega)
  have := h.pos
  have := h.order
  unfold cut
  have : 0 ≤ lag α β (x j) := by unfold lag; split <;> omega
  omega
end Shape
end Triple
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
namespace Triple
namespace Shape
open F3Trace
open OMA.F1.FourReturns.Token
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → Letter}
  {i j u a b n q r m : ℕ} {B M α β k s d f l p : ℤ}
  (h : Shape w A e x α β k)
include h
lemma complete (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    s = lag α β (x i) ∧ 0 < s ∧ s+A.len ≤ e (j+1)-e j := by
  have pa := h.pos
  have lt := h.order
  rcases h.split fork with ⟨ji,ne,rfl⟩|⟨di,wj,rfl⟩
  · refine ⟨by simp [lag,ji],pa,?_⟩
    by_cases wj : x j = W
    · have := h.early _ wj
      omega
    have nj := h.alphabet j
    have dj : x j = D := by cases ej : x j <;> simp [ej] at nj ne wj ⊢
    obtain ⟨v,wv,_⟩ := h.exampleW
    have := h.early v wv
    have := h.span j v dj wv
    omega
  exact ⟨by simp [lag,di],by omega,h.early j wj⟩
lemma too_long (hit : Restored w (e (u+1)) (e (j+1)) d)
    (du : x u = D) (wj : x j = W) (shorter : d < e (u+1)-e u) : False := by
  have overlap := h.nested u j du wj
  have low : w (e (j+1)-(e (u+1)-e u)) = 2 := by
    rw [sub_eq_add_neg,← overlap _ le_rfl (by have := (h.step u).later; omega),
       show e (u+1)+ -(e (u+1)-e u) = e u by omega]
    exact h.starts _ du
  exact hit.maximal _ shorter overlap low
lemma key (wm : x m = W)
    (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (hit : Restored w (e (u+1)) (e (j+1)) (e (j+1)-e j-s)) :
    paid x u ∧ cost α β (e (m+1)-e m) (x u) = e (j+1)-e j-s := by
  have nu := h.alphabet u
  have pos := (h.complete fork).2.1
  have ne := h.extended hit (by omega)
  rcases h.split fork with ⟨_,nj,rfl⟩|⟨_,wj,rfl⟩
  · by_cases wj : x j = W
    · have size := ((h.code j m).mp (wj.trans wm.symm)).1
      have noJ : x u ≠ J := fun ju => h.short _ _ ju wj hit.copy
      have du : x u = D := by
        cases eu : x u <;> simp [eu,wj] at nu ne noJ ⊢
      exact ⟨by simp [paid,du],by simp only [cost,du]; simp [size]⟩
    have dj : x j = D := by
      have := h.alphabet j
      cases ej : x j <;> simp [ej] at nj wj this ⊢
    have noW : x u ≠ W := by
      intro wu
      refine hit.maximal _ (show e (j+1)-e j-s < e (j+1)-e j by omega)
        (h.nested j u dj wu).flip ?_
      rw [show e (j+1)-(e (j+1)-e j) = e j by omega]
      exact h.starts _ dj
    have ju : x u = J := by
      cases eu : x u <;> simp [eu,dj] at nu ne noW ⊢
    exact ⟨by simp [paid,ju],by simpa [cost,ju] using (h.span j m dj wm).symm⟩
  have noD : x u ≠ D := by
    intro du
    have := h.span u j du wj
    have := h.pos
    exact h.too_long hit du wj (by omega)
  have ju : x u = J := by
    cases eu : x u <;> simp [eu,wj] at nu ne noD ⊢
  have size := ((h.code j m).mp (wj.trans wm.symm)).1
  exact ⟨by simp [paid,ju],by simp [cost,ju,size]⟩
lemma bill (v : Actual w B M) (start : 4*B ≤ e 0) (wm : x m = W)
    (win : F3Trace.Window w A e n l p s f B q r) :
    ∃ u, Receipt w e (cut e x α β) (origin e x α β (e (m+1)-e m)) (paid x) B n u := by
  have bound := v.bp
  have ff := win.fork
  obtain ⟨offset,positive,enough⟩ := h.complete ff
  have full : r = 0 := by
    have := win.next
    have := win.back
    rcases win.clip with ok|bad
    · exact ok.1
    omega
  have fits := win.fits
  let u := n-3*q
  have total : n = u+3*q := by dsimp [u]; omega
  have restored := win.completeFrom v (by omega) full total
  obtain ⟨charged,costEq⟩ := h.key wm ff restored
  have source := win.complete full
  rw [show n+1-3*q = u+1 by omega,win.next] at source
  have prior := win.back
  have atCut : cut e x α β n = e n+s := by unfold cut; rw [offset]
  have atSource : cut e x α β n-3*p = origin e x α β (e (m+1)-e m) u := by
    unfold origin
    rw [costEq,atCut]
    omega
  have late := win.late
  refine ⟨u,by omega,charged,?_,p,by rw [atCut]; exact win.pay.endpoint,
    by rw [atCut]; omega,atSource⟩
  by_cases zero : u = 0
  · rw [← atSource,atCut,zero,Nat.zero_sub]
    exact late.le
  have room := restored_room h.toCoding restored (by omega)
  have prev := (h.step (u-1)).span h.hard
  rw [show u-1+1 = u by omega] at prev
  unfold origin
  rw [costEq]
  omega
theorem impossible (v : Actual w B M) (start : 4*B ≤ e 0) : False := by
  obtain ⟨n,offers⟩ := h.toTrace.offers v h.hard start
  obtain ⟨m,wm,_⟩ := h.exampleW
  have bp := v.bp
  have base : B ≤ e 0 := by omega
  suffices result : Charges w e (cut e x α β) (origin e x α β (e (m+1)-e m))
      x (paid x) B n from result.impossible v
  refine ⟨h.strict,base,fun i j => (h.code i j).mp,
    fun u _ q => h.noCube v base u q,?_,?_,?_,?_⟩
  · intro a ha pa
    obtain ⟨p,s,f,q,r,win⟩ := offers a ha m _ (h.versus wm pa)
    exact h.bill v start wm win
  · intro a b _ _ _ ne
    exact h.decide_at ne
  · intro a b _ _ pa pb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact (ne_of_lt (h.ordered pa lt) eq).elim
    · exact same
    exact (ne_of_lt (h.ordered pb gt) eq.symm).elim
  intro a b _ _ _ pa pb _ _
  exact h.common pa pb
end Shape
end Triple
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
def shade (n : ℕ) : OMA.F1.FourReturns.Token :=
  if n = 0 then .J else if n = 1 then .D else if n = 2 then .W else .N
lemma shade_zero : shade n = .J ↔ n = 0 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_one : shade n = .D ↔ n = 1 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_two : shade n = .W ↔ n = 2 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_many : shade n = .N ↔ 2 < n := by
  unfold shade
  split_ifs <;> simp <;> omega
lemma shade_count (le : n ≤ 3) : F3Trace.Four.count (shade n) = n := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl
def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma codeSmall (sole : Sole w C e J) (small : cap w C S ≤ 3) :
    Coding w A e (fun i => shade (counts w C e i)) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  constructor
  · intro eq
    have same := congrArg F3Trace.Four.count eq
    change F3Trace.Four.count (shade (counts w C e i)) =
      F3Trace.Four.count (shade (counts w C e j)) at same
    rw [shade_count ((h.count_bound i).trans small),
        shade_count ((h.count_bound j).trans small)] at same
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact (sole i zero).trans (sole j (same.symm.trans zero)).symm
    exact (h.names i pos).trans (h.atCount same.symm pos).symm
  exact fun eq => congrArg shade (h.count_unique eq)
lemma fromJ (sole : Sole w C e J) (pair : Pair (spanLabel e) (Q 1) (Q 2))
    (zero : counts w C e i = 0) (pos : 0 < counts w C e j) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α := by
  obtain ⟨Y,_,v⟩ := h.viaD pair
  obtain ⟨a,_,v,first⟩ := v 0
  obtain ⟨c,x⟩ := h.positive pos
  obtain ⟨z,y⟩ := h.positive (i := a+2) (by have := h.winner v.two; omega)
  have f := h.relocate v.fork ((sole _ first).trans (sole _ zero).symm)
    (show spanLabel e (a+2) = spanLabel e (a+2) from rfl)
  have cp := direct_copy h.best.toBestPair y.out x.out
  have := (h.location x).2
  have := (h.location y).2
  have := x.back.1.later
  refine ⟨h.step i,h.step j,f.nn,f.bound,by omega, f.common.trans (cp.sub (by omega)),
    f.high,?_⟩
  exact (cp α f.nn (by omega)).symm.trans f.low
lemma tooShort (sj : spanLabel e i = J) (wj : spanLabel e j = Q 2) :
    ¬ Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-α) := by
  intro cp
  have := h.winner wj
  have k := h.kJ sj (j := j) (by omega)
  obtain ⟨_,v,_⟩ := h.sample
  have low := (h.kD v.next (j := j) (by omega)).low
  have len := h.labelSize wj
  rw [len] at cp
  exact k.maximal _ (by have := h.beta; omega) cp low
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J : ℕ}
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma atW (u : shade (counts w C e i) = .W) : spanLabel e i = Q 2 :=
  h.atCount (shade_two.mp u) (by omega)
lemma atD (d : shade (counts w C e i) = .D) : spanLabel e i = Q 1 :=
  h.atCount (shade_one.mp d) (by omega)
lemma earlyAt (u : shade (counts w C e i) = .W) : β+A.len ≤ e (i+1)-e i := by
  rw [h.labelSize (h.atW u)]
  exact h.early.le
lemma forkAtDW (d : shade (counts w C e i) = .D) (u : shade (counts w C e j) = .W) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β :=
  h.dw (h.atD d) (h.atW u)
lemma triple (sole : Sole w C e J) (maximal : cap w C S = 2) :
    ∃ k, Triple.Shape w A e (fun i => shade (counts w C e i)) α β k := by
  obtain ⟨a,v,_,k,pos,le,low,cp⟩ := h.sample
  have pair := h.follows_one rfl maximal
  refine ⟨k,h.codeSmall sole (by omega),?_,h.alpha,h.beta,⟨pos,le⟩,
    ⟨a+2,shade_two.mpr (h.winner v.two),low,cp⟩,fun _ => h.earlyAt,?_,
    fun _ _ => h.forkAtDW,?_,?_,?_,?_⟩
  · intro i eq
    have := shade_many.mp eq
    have := h.count_bound i
    omega
  · intro i d
    exact h.lowTour (by rw [shade_one.mp d]; omega)
  · intro i j x ne
    exact h.fromJ sole pair (shade_zero.mp x) (Nat.pos_of_ne_zero (fun z => ne (shade_zero.mpr z)))
  · intro i j d u
    rw [h.labelSize (h.atD d),h.labelSize (h.atW u)]
    exact h.span
  · intro i j d u
    exact h.higherTail (by rw [shade_one.mp d,shade_two.mp u]; omega)
  intro i j x u
  exact h.tooShort (sole i (shade_zero.mp x)) (h.atW u)
theorem noSingle (sole : Sole w C e J) (maximal : cap w C S = 2) : False := by
  obtain ⟨_,u⟩ := h.triple sole maximal
  exact u.impossible h.actual (h.base.trans h.initial)
lemma second_self (maximal : cap w C S = 2) :
    ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J := by
  by_contra! bad
  exact h.noSingle bad maximal
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i q n H J δ X : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma allLow (g : Greatest (spanLabel e) price J)
    (v : ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J) (i : ℕ) : w (e i) = 2 := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · by_cases last : spanLabel e i = J
    · obtain ⟨k,self,ne⟩ := v
      exact h.topLow g self ne last
    exact (h.low_step g z last).1
  exact h.lowTour pos
lemma orderBan (low : ∀ i, w (e i) = 2) (pos : 0 < q)
    (gt : counts w C e (a+q) < counts w C e a)
    (path : Trail (spanLabel e) a q) : False := by
  have cp := (h.higherTail gt).flip
  have left := (h.step (a+q)).later
  have enough := fitsOfLow h.actual cp (by omega)
    (by rw [show e (a+q+1)-(e (a+q+1)-e (a+q)) = e (a+q) by omega]; exact low _)
  have bad := h.literal.force h.actual h.basic (s := 0) (by omega) pos path
    (by rwa [sub_zero]) (by intro t lo hi; omega) (by rwa [sub_zero])
  rw [add_zero,low] at bad
  omega
end Book
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma wheelBan (maximal : cap w C S = 2) (c : Circuit w C e price Q b J n δ X) : False := by
  obtain ⟨a,_,copy⟩ := h.wheelLive maximal c 0
  let q := n+6
  have size : q = n+6 := rfl
  have eq (i : ℕ) (lo : 0 < i) (hi : i < δ+2*q) :
      spanLabel e (a+i) = spanLabel e (a+i+q) := by
    rw [Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
    exact c.toPlan.repeats lo (by omega)
  rcases c.seed with ⟨_,off,_⟩|⟨_,off,head⟩
  · apply h.literal.noCube h.actual h.basic (a+1) q (by omega)
    intro i hi
    rw [Nat.add_assoc]
    exact eq (1+i) (by omega) (by omega)
  have path : Trail (spanLabel e) a q := by
    intro i lo hi
    have tie := eq (i-a) (by omega) (by omega)
    rwa [show a+(i-a) = i by omega] at tie
  have one : spanLabel e a = Q 1 := (copy 0 (by omega)).trans head
  have self : spanLabel e (a+q) = b 0 := by
    rw [copy _ (by omega),wheel,ite_eq_right (by omega),face,
      show phase n δ q = 0 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
  have := h.smallCount one
  have := c.self _ self
  exact h.orderBan (h.allLow h.departure.greatest (h.second_self maximal))
    (by omega) (by omega) path
end LowCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma nearTrail (eq : spanLabel e (i+1) = spanLabel e (i+2)) :
    Trail (spanLabel e) i 1 := by
  intro k lo hi
  rw [show k = i+1 by omega]
  exact eq
lemma afterDouble (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2)) : w (e (i+3)) = 3 := by
  have cp := (h.higherTail gt).flip
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := 0) (by omega)
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (by rwa [sub_zero])
    (by intro _ l r; omega) (by omega)
  rw [add_zero,show i+3*1 = i+3 by omega] at high
  exact (h.actual.after_two (i := e (i+3))
    (by have := h.late (i+3); omega) ((h.step (i+3)).start.low h.best.left)).resolve_left
    (by omega)
lemma uniqueSelf (g : Greatest (spanLabel e) price J) (hi : w (e i) = 3) :
    Sole w C e J := by
  intro j z
  by_contra ne
  have low := h.allLow g ⟨j,z,ne⟩ i
  omega
lemma shortRow (sole : Sole w C e J) : cap w A R = 2 := by
  have := h.toBoth.flip.cap_two
  by_contra! ne
  obtain ⟨a,_,gt,u⟩ := h.freeRun (n := 2) (by omega) 0
  obtain ⟨x,v⟩ := h.run_step.mp u
  obtain ⟨y,f⟩ := h.run_step.mp v
  have low := h.lowTour (h.run_zero.mp f)
  have hi := h.afterDouble (i := a) (by omega) ((sole _ x).trans (sole _ y).symm)
  exact (by decide : (2 : ℤ) ≠ 3) (low.symm.trans hi)
lemma plateau (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2))
    (pos : 0 < counts w C e (i+1)) :
    Restored w (e (i+1)) (e (i+2)) (e (i+2)-e (i+1)) := by
  have cp := (h.higherTail gt).flip
  have len := (h.step (i+1)).later
  refine ⟨sub_pos.mpr len,cp,?_,?_⟩
  · rw [show e (i+2)-(e (i+2)-e (i+1)) = e (i+1) by omega]
    exact h.lowTour pos
  intro k longer more _
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := -1) le_rfl
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (more.sub (by omega))
    (by intro _ l r; omega) (by omega)
  rw [show i+3*1 = i+3 by omega,← sub_eq_add_neg,(h.step (i+3)).start.low h.best.left] at high
  omega
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection OMA.CurlingWords
def Shadow (w : Line) (A : Marker) (L : ℤ) : Prop :=
  ∀ ⦃a⦄, L ≤ a → A.ends w a → w a = 2
structure Bright (w : Line) (A C : Marker) (L : ℤ) : Prop where
  low : ∀ ⦃a b⦄, Direct w A C a b → w a = 2
  high : ∀ ⦃a b⦄, L ≤ a → Edge w A C false false a b → w a = 3
  same : ∀ ⦃a b c d⦄, L ≤ a → L ≤ c → Edge w A C false false a b →
    Edge w A C false false c d → SameReturn w a b c d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H : ℕ}
lemma Both.full_book (h : Both w A C R S B M L) (sw : Switches w A C)
    (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 ∧
      ∀ a b, L ≤ a → ReturnTo w A a b → ∃ j, e j = a ∧ e (j+1) = b := by
  obtain ⟨k,p⟩ := preferred_exists h.flip
  have := (p.one_iff h.flip).mpr other
  subst k
  obtain ⟨e,q,cover⟩ := initial_stream h
  obtain ⟨u,v,r⟩ := q.book sw p
  exact ⟨e,u,v,r,cover⟩
lemma Book.direct_low (h : Book w A C R S B M L e price Q H)
    (u : Direct w A C a b) : w a = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have pos : 0 < counts w C e j := by rw [h.winner eq]; exact h.pos
  obtain ⟨c,v⟩ := h.positive pos
  have cp := direct_copy h.best.toBestPair u v.out 0 le_rfl (sub_pos.mpr u.later)
  simpa only [add_zero] using cp.trans (by rw [add_zero]; exact h.lowTour pos)
lemma Stream.zero_of_edge (h : Stream w A C R S B M L e)
    (u : Edge w A C false false (e i) (e (i+1))) : counts w C e i = 0 := by
  obtain ⟨_,s⟩ := u.slice h.best.toLivePair h.ready (h.late i)
  exact slice_tally s
theorem Both.dusk (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    Shadow w A L ∨ Bright w A C L := by
  by_cases all : Shadow w A L
  · exact Or.inl all
  right
  unfold Shadow at all
  push Not at all
  obtain ⟨t,lt,hit,ne⟩ := all
  have hi := (h.actual.after_two (i := t)
    (by have := h.base; have := h.actual.bp; omega) (hit.low h.best.left)).resolve_left ne
  obtain ⟨e,u,v,q,cover⟩ := h.full_book sw other
  obtain ⟨b,next⟩ := h.best.oftenA.next t
  obtain ⟨i,rfl,rfl⟩ := cover _ b lt ⟨next,hit⟩
  obtain ⟨J,g⟩ := q.greatest
  have sole := q.uniqueSelf g hi
  have z : counts w C e i = 0 := by
    by_contra! ng
    have := q.lowTour (i := i) (by omega)
    omega
  refine ⟨fun _ _ v => q.direct_low v,?_,?_⟩
  · intro a b la r
    obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
    exact (q.begins ((sole _ (q.toStream.zero_of_edge r)).trans (sole _ z).symm)).trans hi
  intro a b c d la lc r s
  obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
  obtain ⟨k,rfl,rfl⟩ := cover _ _ lc s.self
  exact (q.literal.code j k).mp ((sole _ (q.toStream.zero_of_edge r)).trans
    (sole _ (q.toStream.zero_of_edge s)).symm)
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J Y : ℕ}
theorem Book.inner_exit (h : Book w A C R S B M L e price Q 1)
    (v : Shadow w C L) (g : Greatest (spanLabel e) price J)
    (u : Exit w A e J (Q 1) Y i s) :
    (∃ c, Direct w A C (e (i+2)) c ∧ Direct w C A c (e (i+3)) ∧
      c-C.len < e (i+2)+s ∧ e (i+2)+s < c) ∧
    0 < s ∧ w (e (i+3)) = 2 ∧ counts w C e (i+3) = 0 := by
  have one := h.winner u.two
  obtain ⟨c,r⟩ := h.positive (i := i+2) (by omega)
  have last := singleton_exit r one
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have start := (h.last_lag g u last).1
  have pos : 0 < s := by omega
  have early : e (i+2)+s < c := by
    by_contra! bad
    have hit := moveEnd u.fork.common.flip r.out.hit (by omega) bad
    obtain ⟨_,z⟩ := h.zero (h.isSelf g u.begin_)
    have cp := (z.suffix h.best h.actual h.ca h.right last).2.2
    have lim := u.restore.le (cp.sub (le_max_right _ _))
      (by rw [sub_sub_cancel]; exact h.lowFirst u.two r)
    have : e (i+2+1) = e (i+3) := rfl
    rw [show c-e (i+2) = s by omega] at hit
    have lo := v (by have := h.late (i+3); omega) hit
    have := u.fork.high
    omega
  refine ⟨⟨c,r.out,last,start,early⟩,pos,?_,?_⟩
  · have cp := u.fork.common 0 le_rfl pos
    rw [add_zero,add_zero] at cp
    exact cp.trans (h.first22 u.two).1
  by_contra! ne
  obtain ⟨d,z⟩ := h.positive (i := i+3) (by omega)
  have cp := direct_copy h.best.toBestPair r.out z.out s pos.le (by omega)
  have := u.fork.low
  have := u.fork.high
  omega
theorem Both.coupled (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) (v : Shadow w C L) :
    Shadow w A L := by
  rcases h.dusk sw other with low|high
  · exact low
  obtain ⟨e,p,Q,q⟩ := h.both_sides sw other
  obtain ⟨J,g⟩ := q.greatest
  obtain ⟨Y,_,live⟩ := q.first_exit g
  obtain ⟨i,s,_,u⟩ := live 0
  obtain ⟨_,_,lo,z⟩ := q.inner_exit v g u
  obtain ⟨_,r⟩ := q.zero z
  have := high.high (q.late (i+3)) (step_of_slice r)
  omega
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
structure Slope (w : Line) (A : Marker) (x y z k l : ℤ) : Prop where
  split : ForkAt w A y z x y k
  first : w x = 2
  inside : y-x-A.len < k
  beyond : z-y-A.len < k
  later : z-y-A.len < l
  stop : l < z-y
  suffix : Tail w w y z (2*(z-y)-l)
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma copy (lo : y-(2*(z-y)-l) ≤ i) (hi : i < y) : w i = w (i+(z-y)) := by
  have cp := h.suffix (i-y) (by omega) (by omega)
  rwa [show y+(i-y) = i by omega,show z+(i-y) = i+(z-y) by omega] at cp
lemma short (hard : HardEnd w A) : z-y < y-x+A.len := by
  by_contra! bad
  have := hard.pos
  have := h.stop
  have hit := h.split.right.start.copy h.suffix (by omega) h.split.right.later.le
  have := h.split.left.first _ (by omega) hit
  have := h.split.right.later
  omega
lemma reverse (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x)
    (pos : 0 < v) (eq : z-y = y-x+v) : False := by
  have := h.split.before
  have := h.beyond
  have := h.stop
  have := h.split.right.span hard
  have := h.short hard
  have := act.bp
  have cu : CuAt w (y+v+k) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases neg : j < y
    · have left := h.split.right.start.same h.split.right.hit (j-y) (by omega) (by omega)
      rw [show y+(j-y) = j by omega] at left
      have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
      rw [show x+(j-y)+(z-y) = j+v by omega] at cp
      exact left.symm.trans cp
    have left := h.split.common (j-y) (by omega) (by omega)
    rw [show y+(j-y) = j by omega] at left
    have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
    rw [show x+(j-y)+(z-y) = j+v by omega] at cp
    exact left.trans cp
  have high := act.force _ _ (by omega) (by omega) cu
  have cp := h.copy (i := x+k) (by omega) (by omega)
  rw [show x+k+(z-y) = y+v+k by omega,h.split.low] at cp
  omega
theorem shorter (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x) :
    z-y < y-x := by
  rcases lt_trichotomy (z-y) (y-x) with lt|eq|gt
  · exact lt
  · have := h.stop
    have := h.split.nn
    have cp := h.copy (i := x+k) (by omega) h.split.before
    rw [show x+k+(z-y) = y+k by omega,h.split.low,h.split.high] at cp
    omega
  exact (h.reverse act hard good (sub_pos.mpr gt) (by omega)).elim
end Slope
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma lead (eq : y-x = z-y+v) (lo : -(z-y-l) ≤ i) (hi : i < z-y) :
    w (x+v+i) = w (y+i) := by
  have cp := h.copy (i := x+v+i) (by omega) (by omega)
  rwa [show x+v+i+(z-y) = y+i by omega] at cp
lemma period (eq : y-x = z-y+v) (lo : 0 ≤ i) (hi : i < k) :
    w (x+i) = w (x+i+v) := by
  have := h.stop
  have := h.split.bound
  rw [show x+i+v = x+v+i by omega]
  exact (h.split.common i lo hi).symm.trans (h.lead eq (by omega) (by omega)).symm
lemma tail_short (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : z-y-l < v := by
  have := h.split.left.span hard
  have := h.inside
  have := h.later
  have := h.split.bound
  by_contra! big
  have cu : CuAt w (x+2*v) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases small : j < x
    · have left := h.split.right.start.same h.split.right.hit (j-x) (by omega) (by omega)
      rw [show x+(j-x) = j by omega] at left
      have cp := h.lead eq (i := j-x) (by omega) (by omega)
      rw [show x+v+(j-x) = j+v by omega] at cp
      exact left.trans cp.symm
    have cp := h.period eq (i := j-x) (by omega) (by omega)
    rwa [show x+(j-x) = j by omega] at cp
  have high := act.force _ _ (by omega) (by omega) cu
  have a := h.period eq (i := 0) le_rfl (by omega)
  have b := h.period eq (i := v) pos.le (by omega)
  rw [add_zero,h.first] at a
  rw [show x+v+v = x+2*v by omega] at b
  omega
lemma lag_long (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : v < l := by
  have := h.tail_short act hard good fit pos eq
  have := h.split.left.span hard
  have := h.split.bound
  have := h.inside
  have := h.later
  by_contra! bad
  have sq : SqAt w z (z-y-v) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    have cp := h.lead eq (i := j-(y+v)) (by omega) (by omega)
    have left := h.split.common (j-y) (by omega) (by omega)
    have end_ := h.split.left.start.same h.split.left.hit (j-(y+v))
      (by omega) (by omega)
    rw [show x+v+(j-(y+v)) = x+(j-y) by omega] at cp
    rw [show y+(j-y) = j by omega] at left
    rw [show z+(j-(y+v)) = j+(z-y-v) by omega] at end_
    exact left.trans (cp.trans end_)
  have := (h.split.left.hit.square hard sq).1
  omega
end Slope
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {a x y z d k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A a x y d k)
include h
lemma prefix_copy (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ a) (fit : A.len ≤ a)
    (pos : 0 < v) (eq : x-a = y-x+v) (lo : 0 ≤ i) (hi : i < y-x-k) :
    w (x+(v-(y-x-k)+i)) = w (x+k+i) := by
  have := h.tail_short act hard good fit pos eq
  have := h.inside
  have := h.later
  have := h.split.left.span hard
  have left := h.split.common (v-(y-x-k)+i) (by omega) (by omega)
  have cp := h.lead eq (i := -(y-x-k)+i) (by omega) (by omega)
  have same := h.split.left.start.same h.split.left.hit (-(y-x-k)+i)
    (by omega) (by omega)
  rw [show a+v+(-(y-x-k)+i) = a+(v-(y-x-k)+i) by omega] at cp
  rw [show y+(-(y-x-k)+i) = x+k+i by omega] at same
  exact left.trans (cp.trans same)
theorem impossible (q : Slope w A x y z k l) (act : Actual w B M)
    (hard : HardEnd w A) (good : B ≤ a) (fit : A.len ≤ a) : False := by
  let r := x-a-(y-x)
  let s := y-x-(z-y)
  have rp : 0 < r := sub_pos.mpr (h.shorter act hard good)
  have sp : 0 < s := sub_pos.mpr (q.shorter act hard (good.trans h.split.right.later.le))
  have left : x-a = y-x+r := by unfold r; omega
  have right : y-x = z-y+s := by unfold s; omega
  have := h.lag_long act hard good fit rp left
  have := h.tail_short act hard good fit rp left
  have := q.split.bound
  have := q.stop
  have u := h.prefix_copy act hard good fit rp left (i := 0) le_rfl (by omega)
  have v := h.prefix_copy act hard good fit rp left (i := s) sp.le (by omega)
  have cycle := q.period right (i := r-(y-x-k)) (by omega) (by omega)
  have cross := q.lead right (i := k) (by have := q.split.nn; omega) (by omega)
  rw [add_zero,add_zero,q.split.low] at u
  rw [show x+s+k = x+k+s by omega,q.split.high] at cross
  rw [← add_assoc x] at v
  exact (by decide : (2 : ℤ) ≠ 3) (u.symm.trans (cycle.trans (v.trans cross)))
end Slope
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d k : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i n J H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma below_peak (g : Greatest (spanLabel e) price J)
    (lt : price (spanLabel e i) < price (spanLabel e (i+1))) : spanLabel e i ≠ J := by
  intro eq
  rw [eq] at lt
  exact lt.not_ge (g.peak _)
lemma slope (g : Greatest (spanLabel e) price J) (off : Offers w A e B n)
    (late : n ≤ i) (self : counts w C e i = 0)
    (first : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) d)
    (second : ForkAt w A (e (i+2)) (e (i+3)) (e (i+1)) (e (i+2)) k) :
    Slope w A (e i) (e (i+1)) (e (i+2)) d k := by
  have one := (h.rank.lower i (i+1)).mpr ⟨d,first⟩
  have two := (h.rank.lower (i+1) (i+2)).mpr ⟨k,second⟩
  have ne := below_peak g one
  have next := (h.selfRise g self ne).1
  obtain ⟨p,_,_,_,_,v⟩ := off (i+1) (by omega) i _ first
  obtain ⟨rfl,_,early⟩ := h.local_step g self ne v first.nn
  have back := v.back
  rw [show i+1-1 = i by omega] at back
  obtain ⟨l,t⟩ := (h.rank.lower i (i+2)).mp (one.trans two)
  obtain ⟨q,s,_,_,_,r⟩ := off (i+2) (by omega) i _ t
  obtain ⟨rfl,rfl,lim⟩ := h.local_step g next (below_peak g two) r t.nn
  have eq := r.back
  have f := r.fork
  have cp := r.restoreOne h.actual h.basic rfl rfl
  rw [show i+2-1 = i+1 by omega] at eq f cp
  have shift := r.pay.shift
  have same := forkUnique f second
  have earlier : l ≤ d := by
    by_contra! after
    have left := t.common d first.nn after
    have right := f.common d first.nn (by omega)
    rw [first.low] at left
    rw [first.high] at right
    omega
  rw [show 2*q-s = 2*(e (i+2)-e (i+1))-k by omega] at cp
  exact ⟨first,(h.low_step g self ne).1,by omega,by omega,by omega,
    by have := second.before; omega,cp.copy⟩
theorem rise_bound (g : Greatest (spanLabel e) price J)
    (u : Rise w A C e price J i n) : n ≤ 2 := by
  by_contra! bad
  obtain ⟨m,off⟩ := h.available
  obtain ⟨b,room⟩ := h.toTrace.beyond A.len
  obtain ⟨a,large,eq⟩ := h.present i (max m b)
  have zero : counts w C e a = 0 := (h.count_unique eq).trans (u.self 0 (by omega))
  obtain ⟨r,v⟩ := h.block g zero
  have := h.rise_eq v u eq
  obtain ⟨d,fd⟩ := (h.rank.lower a (a+1)).mp (v.inc 0 (by omega))
  obtain ⟨k,fk⟩ := (h.rank.lower (a+1) (a+2)).mp (v.inc 1 (by omega))
  obtain ⟨l,fl⟩ := (h.rank.lower (a+2) (a+3)).mp (v.inc 2 (by omega))
  have left := h.slope g off (by omega) zero fd fk
  have right := h.slope g off (i := a+1) (by omega) (v.self 1 (by omega)) fk fl
  exact left.impossible right h.actual h.best.left
    (h.basic.trans (h.strict.monotone (Nat.zero_le a)))
    (room.trans (h.strict.monotone (by omega)))
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i k j a m N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basin
    (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (large : 1 < k)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      counts w C e (i+1) = 1 ∧ counts w C e (i+2) = k) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,u⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨n,stable⟩ := h.live_segment D m
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three p n
  have r : Valley w C D e (j+1) m 1 := by
    refine ⟨mid,stable _ (by omega),(u.level j).mpr head.ge,?_,?_⟩
    · rwa [show j+1+(m-1) = j+m by omega]
    intro t lt
    rw [Nat.add_assoc,zero _ (by omega) (by omega)]
    omega
  obtain ⟨l,later⟩ := h.live_segment D 2
  obtain ⟨i,hi,maxi,single,up⟩ := live l
  have := h.count_bound (i+2)
  by_contra ne
  have q : Valley w C D e (i+1) 2 k := by
    refine ⟨by omega,later _ (by omega),(u.level i).mpr maxi.ge,up,?_⟩
    intro t lt
    rw [show t = 0 by omega,Nat.add_zero,single]
    exact large
  have eq := h.valley_agree u q r (by omega) (by omega) (by omega) (by omega)
  rw [zero 1 (by omega) (by omega),single] at eq
  omega
end Stream
structure Bank (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q y : Seq) : Prop extends Book w A C R S B M L e price Q 1 where
  text3 : Often (spanLabel e) y 3
  cheap : OMA.CurlingWords.Cheapest (spanLabel e) price y 2
  top : y 0 = Q (cap w C S)
  once : y 1 = Q 1
  again : y 2 = Q (cap w C S)
namespace Book
variable (h : Book w A C R S B M L e price Q 1)
include h
lemma peak_count (eq : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (by have := h.cap_two; omega) le_rfl eq
lemma pair_bid {l p s f : ℤ} {q r : ℕ}
    (x : y 0 = Q (cap w C S)) (z : y 1 = Q 1)
    (u : Bid w A e (spanLabel e) y a 2 i l p s f B q r) : q = 1 ∧ r = 1 := by
  have := u.positive
  have := u.width
  have := u.tag
  have one : q = 1 := by omega
  subst q
  refine ⟨rfl,?_⟩
  by_contra! bad
  have eq := u.copies h.literal (k := 0) (by omega) (by omega)
  have lt := h.order h.pos (show 1 < cap w C S by have := h.cap_two; omega) le_rfl
  exact lt.ne (z.symm.trans (eq.symm.trans x))
theorem bank (low : Shadow w A L) (p : Three w C A (cap w C S) m 1)
    (mid : 2 ≤ m) : ∃ y, Bank w A C R S B M L e price Q y := by
  obtain ⟨y,v,head,least⟩ := (often_pair h.follows_top).extend h.finite price
  have x : y 0 = Q (cap w C S) := head 0 (by omega)
  have z : y 1 = Q 1 := head 1 (by omega)
  refine ⟨y,h,v,least,x,z,?_⟩
  have ne : y 2 ≠ Q 1 := by
    intro eq
    obtain ⟨i,_,cp⟩ := v 0
    have first := h.peak_count (i := i) ((cp 0 (by omega)).trans x)
    have next := (cp 1 (by omega)).trans z
    have more := (cp 2 (by omega)).trans eq
    have hi := h.afterDouble (i := i)
      (by rw [first,h.winner next]; exact h.cap_two) (next.trans more.symm)
    have := low (h.late (i+3)) (h.step (i+3)).start
    omega
  obtain ⟨a,i,l,p',s,f,q,r,_,_,d⟩ := h.bid v least ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid x z d
  have one := h.winner ((d.agree 1 (by omega)).trans z)
  have gt := h.partial_target d.win (by rw [show a+2-1 = a+1 by omega,one]; omega)
  rw [show a+2-1 = a+1 by omega,one] at gt
  have name := (d.agree 2 le_rfl).symm.trans (h.names (a+2) (by omega))
  suffices eq : counts w C e (a+2) = cap w C S by rwa [eq] at name
  apply h.basin p mid gt
  intro N
  obtain ⟨j,late,cp⟩ := v N
  exact ⟨j,late,h.peak_count ((cp 0 (by omega)).trans x),
    h.winner ((cp 1 (by omega)).trans z),h.count_unique
      ((cp 2 (by omega)).trans (d.agree 2 le_rfl).symm)⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d k : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma cuts (top : spanLabel e i = Q (cap w C S))
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    ∃ t s, spanLabel e t = Q 1 ∧ k ≤ s ∧
      ForkAt w A (e i) (e (i+1)) (e t) (e (t+1)) s := by
  have lt := (h.rank.lower j i).mpr ⟨k,f⟩
  rw [top,← h.again] at lt
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,u,q,r,_,v⟩ := h.rank.bid h.finite off h.text3 h.cheap lt 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have same := (v.agree 2 le_rfl).trans (h.again.trans top.symm)
  have eq := forkUnique (h.relocate v.initial same rfl) f
  have cmp := v.win.fork
  rw [show a+2-1 = a+1 by omega] at cmp
  exact ⟨a+1,s,(v.agree 1 (by omega)).trans h.once,by have := v.win.pay.shift; omega,
    h.relocate cmp same rfl⟩
lemma early (top : spanLabel e i = Q (cap w C S))
    (r : Tour w A C (e i) (e (i+1)) c)
    (lt : c < d) (hit : C.ends w d)
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    e i+k < d := by
  obtain ⟨t,s,one,le,fo⟩ := h.cuts top f
  have cnt := h.winner one
  obtain ⟨x,u⟩ := h.positive (i := t) (by omega)
  have last := singleton_exit u cnt
  have size := r.out.unique h.best.toBestPair u.out
  have := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have := fo.before
  by_contra! bad
  have move := moveEnd fo.common hit (by omega) (by omega)
  exact last.empty _ (by omega) (by omega) move
end Bank
lemma glue_prefix {a b t u x z : ℤ}
    (p : SameReturn w a b t u) (q : SameReturn w b x u z) (_lo : a ≤ b) :
    SameReturn w a x t z := by
  have := p.1
  have := q.1
  refine ⟨by omega,?_⟩
  intro i hi le
  by_cases short : i < b-a
  · exact p.2 i hi short
  rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
  exact q.2 _ (by omega) (by omega)
lemma before_split {a b t u x z g l : ℤ}
    (p : SameReturn w a b t u) (q : Split w b x u z k) (lo : a ≤ b)
    (v : ReturnTo w A a g) (r : ReturnTo w A t l) (fit : x ≤ g) (fit' : z ≤ l) :
    ForkAt w A a g t l (b-a+k) := by
  have := p.1
  have := q.nn
  have := q.bound
  have := q.before
  refine ⟨v,r,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i hi le
    by_cases short : i < b-a
    · exact p.2 i hi short
    rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
    exact q.common _ (by omega) (by omega)
  · rw [show a+(b-a+k) = b+k by omega,q.high]
  rw [show t+(b-a+k) = u+k by omega,q.low]
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a : ℤ} {e f : ℕ → ℤ} {price Q y : Seq} {i j n k m : ℕ}
namespace Stream
variable (h : Stream w C A S R B M L f)
include h
lemma through_run (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (le : k ≤ n) :
    LiveSpan w C A (f (i+k)) a := by
  induction k with
  | zero => exact v
  | succ k ih =>
    have past := ih (by omega)
    have u := h.run_tail p (k := k) (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at u
    obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
    have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
    subst b
    exact s.piece
lemma last_direct (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) : Direct w C A (f (i+n)) a := by
  have step := h.through_run v p le_rfl
  have u := h.run_tail p le_rfl
  rw [Nat.sub_self] at u
  obtain ⟨c,r⟩ := h.positive (h.run_zero.mp u)
  have eq := step.1.toNextEnd.unique r.out.toChange.toUntilEnd.toNextEnd
  subst c
  exact r.out
lemma next_self (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (lt : k < n) :
    Edge w C A false false (f (i+k)) (f (i+k+1)) ∧ f (i+k+1) < a := by
  have past := h.through_run v p lt.le
  have u := h.run_tail p lt.le
  rw [show n-k = n-(k+1)+1 by omega] at u
  obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
  have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
  subst b
  exact ⟨step_of_slice s,s.internal⟩
lemma agree_run (same : ∀ t < k, spanLabel f (i+t) = spanLabel f (j+t)) :
    SameReturn w (f i) (f (i+k)) (f j) (f (j+k)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero]
    refine ⟨by omega,?_⟩
    intro d l r
    omega
  | succ k ih =>
    exact glue_prefix (ih (fun t lt => same t (by omega)))
      ((h.literal.code _ _).mp (same k (by omega))) (h.strict.monotone (by omega))
lemma visit (b : Stream w A C R S B M L e) (small : n < cap w C S) :
    ∃ i j, counts w C e i = n+1 ∧
      Tour w A C (e i) (e (i+1)) (f j) ∧ RunAt w C A f j n := by
  obtain ⟨N,base⟩ := b.toTrace.beyond (f 0)
  obtain ⟨i,large,eq⟩ := b.realize (n := n+1) (by omega) small N
  obtain ⟨c,v⟩ := b.positive (i := i) (by omega)
  obtain ⟨j,_,hit⟩ := h.locateA (i := 0) v.out.hit
    ((base.trans (b.strict.monotone large)).trans v.out.later.le)
  subst c
  exact ⟨i,j,eq,v,_,v.back,(tour_tally v).symm.trans eq⟩
end Stream
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq} {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma no_cut (r : Stream w C A S R B M L f) (sw : Switches w C A)
    (top : spanLabel e i = Q (cap w C S))
    (u : Tour w A C (e i) (e (i+1)) (f j)) (next : RunAt w C A f j m)
    (v : RunAt w C A f k (n+1))
    (cp : ∀ t ≤ n, spanLabel f (k+t) = spanLabel f (j+t)) : m ≤ n+1 := by
  by_contra! bad
  obtain ⟨a,b,_,p,q⟩ := r.visit h.toStream (r.run_bound v)
  have agree : SameReturn w (f j) (f (j+(n+1))) (f b) (f (b+(n+1))) := by
    apply r.agree_run
    intro t lt
    have x := r.run_tail v lt.le
    have z := r.run_tail q lt.le
    rw [show n+1-t = n-t+1 by omega] at x z
    exact (cp t (by omega)).symm.trans (r.run_label x z)
  have full := glue_prefix (direct_same h.best.toBestPair u.out p.out) agree u.out.later.le
  obtain ⟨self,fit⟩ := r.next_self u.back next bad
  have last := r.last_direct p.back q
  obtain ⟨d,s⟩ := switch_law r.toBoth sw (r.late _) (r.late _)
    self (Edge.of_change last.toChange)
  have fo := before_split full s
    (u.out.later.le.trans (r.strict.monotone (by omega))) (h.step i) (h.step a) fit.le le_rfl
  have early := h.early top u (r.strict (by omega : j < j+(n+1))) (r.step _).start fo
  have := s.nn
  omega
end Bank
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i j k n H J : ℕ}
lemma Rise.before (u : Rise w A C e price J i n) (lt : j < k) (le : k ≤ n) :
    price (spanLabel e (i+j)) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := u.inc k (by omega)
    rcases lt_or_eq_of_le (show j ≤ k by omega) with l|r
    · exact (ih l (by omega)).trans step
    subst j
    exact step
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma penultimate (g : Greatest (spanLabel e) price J)
    (v : ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J) :
    ∃ j, counts w C e j = 0 ∧ spanLabel e j ≠ J ∧ spanLabel e (j+1) = J := by
  obtain ⟨i,self,ne⟩ := v
  obtain ⟨n,x⟩ := h.block g self
  have pos : 0 < n := by
    by_contra! bad
    have := x.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  have last : spanLabel e (i+(n-1)+1) = J := by
    rw [show i+(n-1)+1 = i+n by omega,x.last]
  have lt := x.inc (n-1) (by omega)
  rw [last] at lt
  exact ⟨_,x.self (n-1) (by omega),fun eq => lt.ne (congrArg price eq),last⟩
lemma enterBlock (x : Rise w A C e price J i n) (N : ℕ) :
    ∃ j, N ≤ j ∧ spanLabel e j = Q 1 ∧
      ∀ k, 0 < k → k ≤ n → spanLabel e (j+k) = spanLabel e (i+k) := by
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨j,l,one,u⟩ := h.oneBefore (h.run_bound p.run) N
  refine ⟨j,l,h.atCount one (by omega),?_⟩
  intro k lo hi
  have past := h.run_tail p.run (k := k) (by omega)
  have future := h.run_tail u (k := k-1) (by omega)
  rw [show j+1+(k-1) = j+k by omega,show n-(k-1) = n-k+1 by omega] at future
  rw [show n+1-k = n-k+1 by omega] at past
  exact (h.run_label future past).trans (p.copy k hi)
lemma repeatPenultimate (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (last : spanLabel e (i+1) = J) :
    Pair (spanLabel e) (spanLabel e i) J := by
  have v := h.repeat_self (i := i) (n := 2) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with z|p
    · subst j
      exact self
    rw [show j = 1 by omega]
    exact h.isSelf g last)
  intro N
  obtain ⟨j,le,eq⟩ := v N
  exact ⟨j,le,eq 0 (by omega),(eq 1 (by omega)).trans last⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq}
  {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma above_top (maxi : spanLabel e j = Q (cap w C S))
    (lt : price (spanLabel e j) < price (spanLabel e i)) :
    counts w C e i = 0 ∨ 1 < counts w C e i ∧ counts w C e i < cap w C S := by
  rw [maxi] at lt
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|p
  · exact Or.inl z
  rw [h.names _ p] at lt
  have le := h.count_bound i
  have ne : counts w C e i ≠ cap w C S := fun eq => by rw [eq] at lt; omega
  have gt : counts w C e i ≠ 1 := by
    intro eq
    rw [eq] at lt
    have u := h.minimum j
    rw [maxi] at u
    omega
  exact Or.inr ⟨by omega,by omega⟩
end Bank
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j k n J δ X : ℕ}
def blockWord (e : ℕ → ℤ) (i : ℕ) : Seq := fun k => spanLabel e (i+k)
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma fill (x : Rise w A C e price J i n)
    (turn : Turn (spanLabel e) price (Q 1) (Q 2) (spanLabel e i))
    (seed : (n = 0 ∧ δ = 1 ∧ X ≠ Q 2) ∨ (0 < n ∧ δ = 0 ∧ X = Q 1))
    (prior : n = 0 → ∀ j, spanLabel e j = X → counts w C e j = 0 ∧ spanLabel e j ≠ J)
    (often : Often (spanLabel e) (wheel (blockWord e i) n δ X (Q 2) (Q 1)) (δ+n+1)) :
    Circuit w C e price Q (blockWord e i) J n δ X := by
  refine ⟨⟨seed,h.shortGap.ne,?_,?_⟩,x.last,turn,?_,?_,prior,often⟩
  · intro k hk
    have := x.self k hk
    change spanLabel e (i+k) ≠ Q 2 ∧ spanLabel e (i+k) ≠ Q 1
    exact ⟨fun eq => by have := h.winner eq; omega,
      fun eq => by have := h.smallCount eq; omega⟩
  · intro a b ha hb same
    change spanLabel e (i+a) = spanLabel e (i+b) at same
    rcases lt_trichotomy a b with lt|eq|gt
    · exact ((x.before lt hb).ne (congrArg price same)).elim
    · exact eq
    exact ((x.before gt ha).ne (congrArg price same.symm)).elim
  · intro k lt j eq
    have ne : spanLabel e (i+k) ≠ J :=
      fun bad => (x.before lt le_rfl).ne (congrArg price (bad.trans x.last.symm))
    exact (h.unique_next h.departure.greatest (x.self k lt.le) ne eq.symm).symm
  intro j eq
  exact (h.count_unique eq).trans (x.self 0 (by omega))
lemma circuit (maximal : cap w C S = 2) :
    ∃ b n δ X, Circuit w C e price Q b J n δ X := by
  have g := h.departure.greatest
  obtain ⟨Y,t,o⟩ := h.viaD (h.follows_one rfl maximal)
  obtain ⟨a,_,v,self⟩ := o 0
  obtain ⟨n,x⟩ := h.block g self
  rw [← v.next] at t
  rcases Nat.eq_zero_or_pos n with zero|pos
  · subst n
    obtain ⟨j,z,ne,last⟩ := h.penultimate g (h.second_self maximal)
    have diff : spanLabel e j ≠ Q 2 := fun eq => by have := h.winner eq; omega
    refine ⟨_,_,1,spanLabel e j,h.fill x t (Or.inl ⟨rfl,rfl,diff⟩) ?_ ?_⟩
    · intro _ k eq
      exact ⟨(h.count_unique eq).trans z,fun bad => ne (eq.symm.trans bad)⟩
    intro N
    obtain ⟨k,le,first,next⟩ := h.repeatPenultimate g z last N
    refine ⟨k,le,?_⟩
    intro r hr
    rcases Nat.eq_zero_or_pos r with eq|gt
    · subst r
      exact first
    rw [show r = 1 by omega]
    exact next.trans x.last.symm
  refine ⟨_,_,0,Q 1,h.fill x t (Or.inr ⟨pos,rfl,rfl⟩) (by intros; omega) ?_⟩
  intro N
  obtain ⟨j,le,first,rest⟩ := h.enterBlock x N
  refine ⟨j,le,?_⟩
  intro k hk
  rcases Nat.eq_zero_or_pos k with eq|gt
  · subst k
    exact first
  rw [wheel,ite_eq_right gt.ne',face,show phase n 0 k = k by unfold phase; split_ifs <;> omega,
      ite_eq_left (by omega)]
  exact rest k gt (by omega)
theorem notTop : 2 < cap w C S := by
  have := h.valid
  by_contra! bad
  have eq : cap w C S = 2 := by omega
  obtain ⟨_,_,_,_,c⟩ := h.circuit eq
  exact h.wheelBan eq c
end LowCase
end OMA.CurlingProof.Alternating
