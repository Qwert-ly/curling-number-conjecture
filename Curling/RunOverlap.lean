module

public import Curling.Cycles

@[expose] public section

/-!
# A double marker determines the next two stations

In a rigid word which begins with CC and contains no other CC, an
overlap with a second such word has to align the initial pairs.
We use the same observation at all run lengths.

Proof credit: @Qwert-ly.
-/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e b : ℕ → ℤ} {price Q y z : Seq} {x : ℕ → Bool}
  {a i j n m d k t J : ℕ}
namespace Stream
lemma bitsAt (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (cnt : counts w C e i = n) :
    x a = false ∧ (∀ j, 0 < j → j ≤ n → x (a+j) = true) ∧
      b (a+n+1) = e (i+1) := by
  have head := same h.best.toEndPair (v.hit a) (b' := false)
    (by rw [atA]; exact (h.step i).start)
  refine ⟨head,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · obtain ⟨c,t⟩ := h.zero cnt
    have edge := v.edge a
    rw [atA,head] at edge
    exact ⟨by intros; omega,(edge.unique (step_of_slice t) h.best.toEndPair).1⟩
  obtain ⟨c,t⟩ := h.positive (i := i) (by omega)
  obtain ⟨u,_,last⟩ := t.endLeg h.ready (h.late _)
  have run : BlockRun w C A (b a) u n := by
    rw [atA]
    exact ⟨c,e (i+1),t,last,cnt⟩
  obtain ⟨ch,fin⟩ := v.reverse.show_bits run
  have mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true :=
    fun j lo hi => inv_false.mp (ch.middle _ (by omega) (by omega))
  have edge := v.reverse.edge (a+n)
  rw [fin,ch.middle _ (by omega) le_rfl] at edge
  exact ⟨mid,(edge.unique (Edge.of_change last.toChange) h.best.toEndPair.flip).1⟩
end Stream
namespace DoubleSwitch

/-- A unique leading double C. A is false and C is true. -/
structure Pinned (x : ℕ → Bool) (n : ℕ) : Prop where
  size : 3 ≤ n
  first : x 0 = true
  second : x 1 = true
  last : x n = false
  only : ∀ j < n, x j = true → x (j+1) = true → j = 0

namespace Pinned
variable {v : ℕ → Bool}

lemma align (u : Pinned x n) (p : Pinned v m) (c : Cross x n v m) : x 3 = v 3 := by
  obtain ⟨j,le,tie⟩ := c
  have nn := u.size
  have mm := p.size
  have pos : 0 < j := by
    by_contra! bad
    have h := tie 0 (by omega) (by omega)
    rw [Nat.sub_zero,show j-0 = 0 by omega,u.last,p.first] at h
    contradiction
  have eq : j = n := by
    rcases le_total j n with small|big
    · have one := tie j small le_rfl
      have two := tie (j-1) (by omega) (by omega)
      rw [Nat.sub_self,p.first] at one
      rw [show j-(j-1) = 1 by omega,show n-(j-1) = n-j+1 by omega,p.second] at two
      have := u.only _ (by omega) one two
      omega
    have one := tie n le_rfl big
    have two := tie (n-1) (by omega) (by omega)
    rw [Nat.sub_self,u.first] at one
    rw [show n-(n-1) = 1 by omega,show j-(n-1) = j-n+1 by omega,u.second] at two
    have := p.only _ (by omega) one.symm two.symm
    omega
  simpa only [eq,show n-(n-3) = 3 by omega] using tie (n-3) (by omega) (by omega)

lemma no_border (u : Pinned x n) (lt : j < n)
    (cp : ∀ k ≤ j, x (j-k) = x (n-k)) : False := by
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · have := cp 0 le_rfl
    simp [u.first,u.last] at this
  have one := cp j le_rfl
  have two := cp (j-1) (by omega)
  rw [Nat.sub_self,u.first] at one
  rw [show j-(j-1) = 1 by omega,show n-(j-1) = n-j+1 by omega,u.second] at two
  have := u.only _ (by omega) one.symm two.symm
  omega
end Pinned

/-- The first word is CC A^m CA. For p = 4 + 5i the word is
CCAC (AACAC)^i A^m CA. The parameter m is unbounded. -/
def pin (p m j : ℕ) : Bool :=
  decide (j = 0 ∨ (j < p ∧ (j%5 = 1 ∨ j%5 = 3)) ∨ j = p+m)

variable {p : ℕ}
lemma pinned (hp : p = 2 ∨ 4 ≤ p ∧ p%5 = 4) (hm : 2 ≤ m) :
    Pinned (pin p m) (p+m+1) := by
  refine ⟨by omega,?_,?_,?_,?_⟩
  · simp [pin]
  · rw [pin,decide_eq_true_eq]
    exact Or.inr (Or.inl ⟨by omega,Or.inl rfl⟩)
  · rw [pin,decide_eq_false_iff_not]
    omega
  intro j le one two
  simp only [pin,decide_eq_true_eq] at one two
  omega

lemma rigid (size : p = 2 ∧ 2 ≤ m ∨ 4 ≤ p ∧ p%5 = 4 ∧ 3 ≤ m) :
    Rigid (pin p m) (p+m+1) := by
  have v := pinned (p := p) (m := m) (by omega) (by omega)
  refine ⟨by rw [v.first,v.last]; decide,fun _ => v.no_border,?_⟩
  intro j lt room cp
  let q := p+m+1-j
  have near (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ m+1) (le : k < q) :
      pin p m (j-k) = false := by
    rw [← cp _ le,pin,decide_eq_false_iff_not]
    omega
  have big : 2 ≤ q := by
    by_contra! bad
    have eq := cp 0 (by omega)
    rw [Nat.sub_zero,Nat.sub_zero,v.last,eq_comm,pin,decide_eq_false_iff_not] at eq
    omega
  have same := cp 1 big
  rw [show p+m+1-1 = p+m by omega,show pin p m (p+m) = true by simp [pin],
    eq_comm,pin,decide_eq_true_eq] at same
  have wide : m+1 ≤ q := by omega
  have a := near 2 (by omega) (by omega) (by omega)
  rw [pin,decide_eq_false_iff_not] at a
  rcases size with small|large
  · omega
  have b := near 3 (by omega) (by omega) (by omega)
  rw [pin,decide_eq_false_iff_not] at b
  by_cases short : q = 4
  · omega
  have c := near 4 (by omega) (by omega) (by omega)
  rw [pin,decide_eq_false_iff_not] at c
  omega

lemma clash (h : Stream w A C R S B M L e)
    (adj : Three w C A (cap w C S) (cap w A R) 1)
    (late : F1Rows.Projection.Present w A C (pin p m) (p+m+1))
    (hp : 4 ≤ p ∧ p%5 = 4) (hm : 3 ≤ m) : False := by
  let k := cap w A R
  have hk : 2 ≤ k := h.toBoth.flip.cap_two
  have bound := h.cap_two
  have other : F1Rows.Projection.Present w A C (pin 2 k) (2+k+1) := by
    obtain ⟨b,x,v⟩ := layout h.toBoth
    apply (v.toTape.present h.best.toEndPair).mpr
    intro N
    obtain ⟨i,hi,q⟩ := adj.bits v.reverse N
    refine ⟨i+(cap w C S-2),by omega,?_⟩
    intro j le
    have mark := q (cap w C S-2+j) (by unfold k at *; omega)
    rw [inv,← Nat.add_assoc] at mark
    change (!x _) = decide _ at mark
    apply Bool.eq_iff_iff.mpr
    have flip : ∀ u : Bool, u = true ↔ (!u) = false := by decide
    rw [pin,decide_eq_true_eq,flip,mark,decide_eq_false_iff_not]
    unfold k at *
    omega
  have a := pinned (p := 2) (m := k) (Or.inl rfl) hk
  have b' := pinned (p := p) (m := m) (Or.inr hp) (by omega)
  have eq : pin 2 k 3 = pin p m 3 := by
    rcases other.must_meet late h.actual h.best.toBestPair (rigid (Or.inl ⟨rfl,hk⟩))
      (rigid (Or.inr ⟨hp.1,hp.2,hm⟩)) with v|v
    · exact a.align b' v
    exact (b'.align a v).symm
  have x : pin 2 k 3 = false := by rw [pin,decide_eq_false_iff_not]; omega
  have y : pin p m 3 = true := by
    rw [pin,decide_eq_true_eq]
    exact Or.inr (Or.inl ⟨hp.1,Or.inr rfl⟩)
  rw [x,y] at eq
  contradiction

/-- After the initial two Cs the count 1 gives AC. Each further
group 0,1,1 gives AACAC and moves the next A five positions. -/
def lead (j : ℕ) : Bool := decide (j = 0 ∨ j%5 = 1 ∨ j%5 = 3)

lemma stem (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x)
    (start : b (a+2) = e (i+1))
    (one : x a = true) (two : x (a+1) = true)
    (d : ∀ j, 0 < j → j < 2+3*k →
      counts w C e (i+j) = if j%3 = 2 then 0 else 1) :
    b (a+(4+5*k)) = e (i+(2+3*k)) ∧ ∀ j < 4+5*k, x (a+j) = lead j := by
  induction k with
  | zero =>
    obtain ⟨u,m,r⟩ := h.bitsAt v start (d 1 (by omega) (by omega))
    change b (a+2+1+1) = e (i+1+1) at r
    refine ⟨r,?_⟩
    intro j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
    · exact one
    · exact two
    · exact u
    exact m 1 (by decide) le_rfl
  | succ k ih =>
    obtain ⟨eq,earlier⟩ := ih (fun j lo hi => d j lo (by omega))
    let r := 4+5*k
    let t := 2+3*k
    have s := d t (by omega) (by omega)
    have w₁ := d (t+1) (by omega) (by omega)
    have w₂ := d (t+2) (by omega) (by omega)
    rw [ite_eq_left (by omega)] at s
    rw [ite_eq_right (by omega),← Nat.add_assoc] at w₁ w₂
    obtain ⟨x₀,_,f⟩ := h.bitsAt v eq s
    obtain ⟨x₁,c₁,g⟩ := h.bitsAt v f w₁
    obtain ⟨x₃,c₃,last⟩ := h.bitsAt v g w₂
    refine ⟨?_,?_⟩
    · rw [show a+(4+5*(k+1)) = a+r+0+1+1+1+1+1 by omega,
        show i+(2+3*(k+1)) = i+t+2+1 by omega]
      exact last
    intro j hj
    by_cases lt : j < r
    · exact earlier j lt
    have e₁ := c₁ 1 (by decide) le_rfl
    have e₃ := c₃ 1 (by decide) le_rfl
    rcases (show j=r ∨ j=r+1 ∨ j=r+2 ∨ j=r+3 ∨ j=r+4 by omega) with
      u|u|u|u|u
    · rw [u,show lead r = false by rw [lead,decide_eq_false_iff_not]; omega]
      exact x₀
    · rw [show a+j = a+r+1 by omega,show lead j = false by rw [lead,decide_eq_false_iff_not]; omega]
      exact x₁
    · rw [show a+j = a+r+2 by omega,show lead j = true by rw [lead,decide_eq_true_eq]; omega]
      exact e₁
    · rw [show a+j = a+r+3 by omega,show lead j = false by rw [lead,decide_eq_false_iff_not]; omega]
      exact x₃
    · rw [show a+j = a+r+4 by omega,show lead j = true by rw [lead,decide_eq_true_eq]; omega]
      exact e₃

lemma endBits (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (self : ∀ j < n, counts w C e (i+j) = 0)
    (one : counts w C e (i+n) = 1) :
    ∀ j ≤ n+2, x (a+j) = decide (j = n+1) := by
  induction n generalizing a i with
  | zero =>
    obtain ⟨u,m,f⟩ := h.bitsAt v atA one
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact u
    · exact m 1 (by decide) le_rfl
    exact (h.bitsAt v f rfl).1
  | succ n ih =>
    obtain ⟨u,_,f⟩ := h.bitsAt v atA (self 0 (by omega))
    intro j hj
    cases j with
    | zero => simpa using u
    | succ j =>
      rw [show a+j.succ = a+1+j by omega]
      simpa using (ih f (by intro q l; rw [Nat.add_assoc,Nat.add_comm 1]; exact self _ (by omega))
        (by rwa [show i+1+n = i+(n+1) by omega]) j (by omega))

/-- Once CC A^m CA recurs, a later word starting CCAC and continuing
with any number of AACAC blocks cannot finish with three or more As
and a single C. -/
lemma no_long_run (h : Stream w A C R S B M L e)
    (adj : Three w C A (cap w C S) (cap w A R) 1)
    (live : Often (counts w C e) z (2+3*k+n+1))
    (top : z 0 = cap w C S)
    (pre : ∀ j, 0 < j → j < 2+3*k → z j = if j%3 = 2 then 0 else 1)
    (allSelf : ∀ j < n, z (2+3*k+j) = 0) (end_ : z (2+3*k+n) = 1) : n ≤ 1 := by
  by_contra! big
  apply clash (p := 4+5*k) (m := n+1) h adj _ ⟨by omega,by omega⟩ (by omega)
  intro N
  obtain ⟨u,lo⟩ := h.toTrace.beyond N
  obtain ⟨i,hi,tie⟩ := live u
  have late : N ≤ e i := lo.trans (h.strict.monotone hi)
  obtain ⟨b,x,eq,_,tap⟩ := build h.best.toLivePair (b := false) (h.step i).start
  have v : Layout w A C R S B M L b x := ⟨h.toBoth,tap,eq.symm ▸ h.late i⟩
  obtain ⟨_,mid,atA⟩ := h.bitsAt v eq ((tie 0 (by omega)).trans top)
  let o := cap w C S-1
  have := h.cap_two
  rw [show 0+cap w C S+1 = o+2 by omega] at atA
  obtain ⟨now,head⟩ := stem (k := k) h v atA
    (by simpa using mid o (by omega) (by omega))
    (by simpa using mid (o+1) (by omega) (by omega))
    (fun j l u => (tie j (by omega)).trans (pre j l u))
  have tail := endBits (n := n) h v now (by
    intro j l
    rw [Nat.add_assoc,tie _ (by omega),allSelf _ l]) (by
      rw [Nat.add_assoc,tie _ (by omega),end_])
  refine ⟨fromIndex b o,?_,tap.cut _ ?_⟩
  · exact (late.trans eq.ge).trans (tap.strict.monotone (Nat.zero_le _))
  intro j le
  by_cases lt : j < 4+5*k
  · rw [head _ lt]
    apply Bool.eq_iff_iff.mpr
    rw [lead,pin,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have h' := tail (j-(4+5*k)) (by omega)
  rw [show o+(4+5*k)+(j-(4+5*k)) = o+j by omega] at h'
  rw [h',pin]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

/-- The reference run ends in one C. Both markers are low at every
late stop. The other direction will only need one of the two bounds. -/
structure Switching (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) : Prop extends Book w A C R S B M L e price Q 1 where
  lowA : Shadow w A L
  lowC : Shadow w C L
  adj : Three w C A (cap w C S) (cap w A R) 1
  visits : ∀ a b, L ≤ a → ReturnTo w A a b → ∃ j, e j = a ∧ e (j+1) = b

namespace Switching
variable (h : Switching w A C R S B M L e price Q)
include h

/-- A self return followed by two single crossings is followed by a
self return, even if the next label was not chosen to minimize price. -/
lemma after_pair (live : Often (spanLabel e) z n) (fit : t+3 < n)
    (copy : ∀ j < n, spanLabel e (a+j) = z j)
    (first : counts w C e (a+t) = 0) (one : counts w C e (a+(t+1)) = 1)
    (two : counts w C e (a+(t+2)) = 1) : counts w C e (a+(t+3)) = 0 := by
  obtain ⟨J,g⟩ := h.greatest
  obtain ⟨Y,turn,late⟩ := h.first_exit g
  obtain ⟨b,s,_,v⟩ := late 0
  have self := (h.inner_exit h.lowC g v).2.2.2
  have last := h.lastSelf g first (by rw [Nat.add_assoc,one]; omega)
  have next : Four (spanLabel e) J (Q 1) (Q 1) (spanLabel e (a+(t+3))) := by
    intro N
    obtain ⟨i,hi,eq⟩ := live N
    have same (j : ℕ) (lt : j < n) := (eq j lt).trans (copy j lt).symm
    refine ⟨i+t,by omega,(same t (by omega)).trans last,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (same _ (by omega)).trans (h.atCount one (by omega))
    · rw [Nat.add_assoc]
      exact (same _ (by omega)).trans (h.atCount two (by omega))
    rw [Nat.add_assoc]
    exact same _ (by omega)
  by_contra! bad
  have lt := h.prefers (a+(t+3)) (b+3) (by omega) self
  rw [v.next] at lt
  exact lt.not_ge (turn.least _ next)

end Switching

/-- A recurrent word beginning with the maximum count and a single
crossing. Only positions after the prescribed first three are minimized. -/
structure Extension (w : Line) (C : Marker) (S : Row) (e : ℕ → ℤ)
    (price z : Seq) (a n : ℕ) : Prop where
  live : Often (spanLabel e) z n
  copy : ∀ j < n, spanLabel e (a+j) = z j
  least : ∀ j, 3 ≤ j → j < n → Cheapest (spanLabel e) price z j
  top : counts w C e a = cap w C S
  one : counts w C e (a+1) = 1

namespace Switching
variable (h : Switching w A C R S B M L e price Q)
  (v : Extension w C S e price z a n)
include h v

lemma same {i j : ℕ} (fi : i < n) (fj : j < n) (eq : z i = z j) :
    counts w C e (a+i) = counts w C e (a+j) :=
  h.count_unique ((v.copy i fi).trans (eq.trans (v.copy j fj).symm))

/-- At the end of a rise containing two or more self returns, a period
of two trips or more would copy both last self returns. They cannot
come from the earlier isolated zeros, or from a cheaper part of the rise. -/
lemma end_rise (g : Greatest (spanLabel e) price J)
    (u : Rise w A C e price J (a+t) m) (length : 0 < m)
    (pre : ∀ j, 0 < j → j < t →
      counts w C e (a+j) = if j%3 = 2 then 0 else 1)
    (lo : 2 ≤ t) (fit : t+m+1 < n) : counts w C e (a+(t+m+1)) = 1 := by
  have last : z (t+m) = J := by
    rw [← v.copy _ (by omega),← Nat.add_assoc,u.last]
  apply h.winner
  rw [v.copy _ fit]
  apply h.nextGreatest g _ last
  refine ⟨v.live.shortenWord (by omega),v.least _ (by omega) fit,?_⟩
  intro b i l p s f q r pay
  have := pay.positive
  have := pay.width
  have := pay.tag
  by_contra ne
  let j := t+m-q
  have back := pay.copies h.literal (k := j) (by omega) (by omega)
  rw [show j+q = t+m by omega] at back
  by_cases right : t ≤ j
  · have lt := u.before (j := j-t) (k := m) (by omega) le_rfl
    rw [show a+t+(j-t) = a+j by omega,v.copy _ (by omega),back,last,u.last] at lt
    exact lt.false
  have two := pay.copies h.literal (k := j-1) (by omega) (by omega)
  rw [show j-1+q = t+(m-1) by omega] at two
  have x := h.same v (by omega) (by omega) back
  have y := h.same v (by omega) (by omega) two
  rw [← Nat.add_assoc,u.self _ le_rfl] at x
  rw [← Nat.add_assoc,u.self _ (by omega)] at y
  by_cases start : j = 1
  · rw [start,v.one] at x
    contradiction
  rw [pre _ (by omega) (by omega)] at x
  rw [pre _ (by omega) (by omega)] at y
  split at x <;> split at y <;> omega

lemma isolated (g : Greatest (spanLabel e) price J)
    (phase : t = 2+3*k)
    (room : t+cap w A R < n)
    (pre : ∀ j, 0 < j → j < t →
      counts w C e (a+j) = if j%3 = 2 then 0 else 1)
    (self : counts w C e (a+t) = 0) : spanLabel e (a+t) = J := by
  obtain ⟨m,u⟩ := h.block g self
  rcases Nat.eq_zero_or_pos m with rfl|gt
  · exact u.last
  obtain ⟨i,suffix⟩ := u.suffix
  have bound := h.run_bound suffix.run
  have last := h.end_rise v g u gt pre (by omega) (by omega)
  subst t
  have live : Often (counts w C e) (fun j => counts w C e (a+j)) (2+3*k+(m+1)+1) := by
    intro N
    obtain ⟨b,late,eq⟩ := v.live N
    exact ⟨b,late,fun j lt => h.count_unique ((eq j (by omega)).trans
      (v.copy j (by omega)).symm)⟩
  have lim := no_long_run h.toStream h.adj live v.top pre
    (by intro j lt; rw [← Nat.add_assoc]; exact u.self _ (by omega))
    (by rwa [← Nat.add_assoc (2+3*k) m 1])
  omega
end Switching

namespace Switching
variable (h : Switching w A C R S B M L e price Q)
  (v : Extension w C S e price z a n)
include h v

lemma routine (phase : t = 3 ∨ t = 4 ∨ t = 6 ∨ t = 7) (fit : t < n)
    (pre : ∀ j, 0 < j → j < t →
      counts w C e (a+j) = if j%3 = 2 then 0 else 1) :
    Routine w A e price z B t := by
  refine ⟨v.live.shortenWord (by omega),v.least t (by omega) fit,?_⟩
  intro b i l p s f q r pay
  have := pay.positive
  have := pay.width
  have := pay.tag
  by_contra ne
  by_cases wide : t+1+r ≤ 3*q
  · have eq := h.same v (by omega) (by omega)
      (pay.copies h.literal (k := 0) (by omega) (by omega))
    rw [Nat.add_zero,Nat.zero_add,v.top,pre q (by omega) (by omega)] at eq
    have := h.cap_two
    split at eq <;> omega
  have eq := h.same v (by omega) (by omega)
    (pay.copies h.literal (k := 3) (by omega) (by omega))
  rw [show q = 2 by omega,pre 3 (by omega) (by omega),pre (3+2) (by omega) (by omega)] at eq
  contradiction

lemma advance (g : Greatest (spanLabel e) price J)
    (phase : t = 2 ∨ t = 5) (room : t+3+cap w A R < n)
    (pre : ∀ j, 0 < j → j ≤ t →
      counts w C e (a+j) = if j%3 = 2 then 0 else 1) :
    ∀ j, 0 < j → j ≤ t+3 →
      counts w C e (a+j) = if j%3 = 2 then 0 else 1 := by
  have self := pre t (by omega) le_rfl
  rw [ite_eq_left (by omega)] at self
  have last := h.isolated v (k := t/3) g (by omega) (by omega)
    (fun j lo hi => pre j lo hi.le) self
  have next := h.nextGreatest (t := t) g (h.routine v (by omega) (by omega)
    (fun j lo hi => pre j lo (by omega))) ((v.copy _ (by omega)).symm.trans last)
  have one := h.winner ((v.copy _ (by omega)).trans next)
  have short := h.self_short self (j := a+(t+1)) (by omega)
  rw [v.copy _ (by omega),v.copy _ (by omega),next] at short
  have win := h.nextShort (t := t) (h.routine v (by omega) (by omega) (by
    intro j lo hi
    rcases le_or_gt j t with le|gt
    · exact pre j lo le
    rwa [ite_eq_right (by omega),show j = t+1 by omega])) short next
  have two := h.winner ((v.copy _ (by omega)).trans win)
  have hit := h.after_pair v.live (by omega) v.copy self one two
  intro j lo hi
  rcases le_or_gt j t with le|gt
  · exact pre _ lo le
  rcases (show j = t+1 ∨ j = t+2 ∨ j = t+3 by omega) with rfl|rfl|rfl <;>
    split <;> omega

/-- The next two isolated zeros force a period of three returns. -/
lemma impossible (room : 8+cap w A R < n) (self : counts w C e (a+2) = 0) : False := by
  obtain ⟨J,g⟩ := h.greatest
  have first := h.advance v (t := 2) g (by omega) (by omega) (by
    intro j lo hi
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact v.one
    exact self)
  have all := h.advance v (t := 5) g (by omega) (by omega) first
  have peak (t : ℕ) (ht : t = 2 ∨ t = 5 ∨ t = 8) : spanLabel e (a+t) = J :=
    h.isolated v (k := t/3) g (by omega) (by omega) (fun j lo hi => all _ lo (by omega))
      (by rw [all _ (by omega) (by omega),ite_eq_left (by omega)])
  have code (t : ℕ) (lo : 0 < t) (hi : t ≤ 8) :
      spanLabel e (a+t) = if t%3 = 2 then J else Q 1 := by
    split
    · exact peak t (by omega)
    exact h.atCount (by rw [all _ lo hi,ite_eq_right (by omega)]) (by omega)
  apply h.orderBan (a := a) (q := 3) (fun i => h.lowA (h.late i) (h.step i).start)
    (by omega) (by rw [v.top,all 3 (by omega) (by omega)]; exact h.cap_two)
  intro j lo hi
  let r := j-a
  rw [show j+3 = a+(r+3) by omega,show j = a+r by omega,
    code _ (by omega) (by omega),code _ (by omega) (by omega),show (r+3)%3 = r%3 by omega]
end Switching

namespace Switching
variable (h : Switching w A C R S B M L e price Q)
include h

/-- The maximum count, one crossing, then a stay cannot recur.
This works before either run bound has been determined. -/
theorem no_turn (live : Often (counts w C e) y 3)
    (top : y 0 = cap w C S) (one : y 1 = 1) (self : y 2 = 0) : False := by
  obtain ⟨N,steady⟩ := h.finite.settled 3
  obtain ⟨i,late,eq⟩ := live N
  obtain ⟨z,l,old,least⟩ := (steady i late).walk
    h.finite price (k := 9+cap w A R) (by omega)
  obtain ⟨a,_,copy⟩ := l 0
  have same (j : ℕ) (lt : j < 3) : counts w C e (a+j) = y j :=
    (h.count_unique ((copy j (by omega)).trans (old j lt))).trans (eq j lt)
  exact h.impossible ⟨l,copy,least,(same 0 (by omega)).trans top,
    (same 1 (by omega)).trans one⟩ (by omega) ((same 2 (by omega)).trans self)

/-- A larger C maximum would give a recurrent start M,1,0. -/
theorem maximum : cap w C S = 2 := by
  have hi := h.cap_two
  by_contra ne
  obtain ⟨_,bank⟩ := h.bank h.lowA h.adj h.toBoth.flip.cap_two
  obtain ⟨δ,d⟩ := bank.duet
  obtain ⟨x,a,i,l,P,s,f,v,_,_,_,_,_,top,one,u⟩ :=
    d.payTwo (k := 2) (by omega) (by omega)
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have self := bank.escape (t := 4) h.adj h.toBoth.flip.cap_two v top one
    (u.agree 6 le_rfl) up
  apply h.no_turn (y := fun j => counts w C e (a+(4+j))) _
    (h.peak_count ((u.agree 4 (by omega)).trans top))
    (h.winner ((u.agree 5 (by omega)).trans one)) self
  intro N
  obtain ⟨b,hi,cp⟩ := v N
  refine ⟨b+4,by omega,?_⟩
  intro j lt
  rw [Nat.add_assoc]
  exact h.count_unique ((cp (4+j) (by omega)).trans (u.agree _ (by omega)).symm)

/-- Take the shortest passage from a zero to a two. A single intervening
one is forbidden by the gate lemma. Two ones force a new zero. -/
lemma adjacent_counts (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 0 ∧ counts w C e (i+1) = cap w C S := by
  classical
  obtain ⟨P,steady⟩ := h.finite.settled 4
  let passage (d : ℕ) := ∃ i, max P N ≤ i ∧ counts w C e i = 0 ∧
    counts w C e (i+d) = cap w C S
  have bound := h.maximum
  have ex : ∃ d, passage d := by
    obtain ⟨J,g⟩ := h.greatest
    obtain ⟨a,late,hit⟩ := g.live (max P N)
    obtain ⟨b,le,end_⟩ := h.realize (n := cap w C S) (by omega) le_rfl a
    exact ⟨b-a,a,late,h.isSelf g hit,by rwa [show a+(b-a) = b by omega]⟩
  let d := Nat.find ex
  obtain ⟨a,late,self,high⟩ := Nat.find_spec ex
  change counts w C e (a+d) = cap w C S at high
  have minimal (j : ℕ) (lt : j < d) : ¬passage j := Nat.find_min ex lt
  have one (j : ℕ) (lo : 0 < j) (lt : j < d) : counts w C e (a+j) = 1 := by
    have lim := h.count_bound (a+j)
    by_contra ne
    rcases Nat.eq_zero_or_pos (counts w C e (a+j)) with z|pos
    · exact minimal (d-j) (by omega) ⟨a+j,by omega,z,by rwa [show a+j+(d-j) = a+d by omega]⟩
    exact minimal j lt ⟨a,late,self,by omega⟩
  have live := steady a (by omega)
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with z|hit|pair|long
  · rw [z,Nat.add_zero,self] at high
    omega
  · exact ⟨a,by omega,self,by rwa [← hit]⟩
  · rw [pair] at high
    obtain ⟨_,bank⟩ := h.bank h.lowA h.adj h.toBoth.flip.cap_two
    exact (bank.no_gate h.adj h.toBoth.flip.cap_two live (t := 0) (by omega) rfl self
      (h.atCount (one 1 (by omega) (by omega)) (by omega))
      (h.atCount high (by omega))).elim
  have x₂ : counts w C e (a+2) = 1 := one 2 (by omega) (by omega)
  have new := h.after_pair (t := 0) live (by omega) (fun _ _ => rfl) self
    (one 1 (by omega) (by omega)) x₂
  rcases long.eq_or_lt with eq|lt
  · rw [← eq,new] at high
    omega
  exact (Nat.zero_ne_one (new.symm.trans (one 3 (by omega) lt))).elim

/-- Read adjacent counts 0,2 as an A run of length at least two
immediately followed by a full C run. -/
lemma reverse_neighbor :
    ∃ j, 2 ≤ j ∧ Twins w A C j (cap w C S) := by
  obtain ⟨n,fixed⟩ := stable_choices (fun j => Past2 w A C j (cap w C S)) (cap w A R)
  obtain ⟨f,r,_⟩ := initial_stream h.toBoth.flip
  obtain ⟨N,hi⟩ := h.toTrace.beyond (max n (f 0+1))
  obtain ⟨i,le,z,full⟩ := h.adjacent_counts N
  have late := hi.trans (h.strict.monotone le)
  have lt := h.strict (show i < i+1 by omega)
  have big := h.cap_two
  obtain ⟨c,v⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨u,_,last⟩ := v.endLeg h.ready (h.late _)
  have right : BlockRun w C A (e (i+1)) u (cap w C S) := ⟨c,_,v,last,full⟩
  obtain ⟨j,x,_,_,_,q⟩ := r.locate v.out.toChange.toUntilEnd (N := 0) (by omega)
  let m := Alternating.tally w A (f j) c
  have left : BlockRun w A C (f j) (e (i+1)) m := ⟨x,c,q,v.out,rfl⟩
  have more : 2 ≤ m := by
    by_contra! small
    have := left.pos
    have eq : x = e (i+1) := same_source (singleton_exit q (by change m = 1; omega)) v.out
    subst x
    obtain ⟨_,t⟩ := h.zero z
    have edge := step_of_slice t
    rcases lt_trichotomy (f j) (e i) with before|same|after
    · exact lt.not_ge (q.out.first _ before (h.step i).start)
    · have := h.best.apart _ _ (h.step i).start q.out.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    exact edge.gap _ after q.out.later true q.out.fromA
  have := right.lt
  exact ⟨m,more,twins_of_freq h.toBoth (fixed _ (left.bound h.toBoth) u
    (by omega) ⟨e (i+1),⟨f j,trivial,left⟩,right⟩)⟩
end Switching

lemma from_neighbors (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (pair : Twins w C A j (cap w A R)) (big : 2 ≤ j) :
    ∃ e price Q, Switching w A C R S B M L e price Q := by
  obtain ⟨lowA,lowC⟩ := both_low h sw other
  obtain ⟨H,p⟩ := preferred_exists h.flip
  have eq := (p.one_iff h.flip).mpr other
  subst H
  have ref := (pair.extend h.flip p h.flip.cap_two).promote h.flip (by omega) h.flip.cap_two
  obtain ⟨e,r,Q,b,cover⟩ := h.full_book sw other
  exact ⟨e,r,Q,b,lowA,lowC,ref,cover⟩

/-- The first direction supplies exactly the neighbors needed by the other. -/
theorem both (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (pair : Twins w C A (cap w C S) (cap w A R)) :
    ∃ e p Q f r T, Switching w A C R S B M L e p Q ∧ Switching w C A S R B M L f r T := by
  obtain ⟨e,p,Q,u⟩ := from_neighbors h sw other pair h.cap_two
  obtain ⟨j,big,back⟩ := u.reverse_neighbor
  obtain ⟨f,r,T,v⟩ := from_neighbors h.flip other sw back big
  exact ⟨e,p,Q,f,r,T,u,v⟩

end DoubleSwitch
end OMA.CurlingProof.Alternating
