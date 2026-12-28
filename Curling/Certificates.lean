module

public import Curling.RunOverlap
public import Curling.Conservation

@[expose] public section

/-!
# Reading the two streams of returns

After the run bounds have fallen to two, a local involution relates
the neighbors of an ordinary return. It makes the two kinds of
exceptional returns traceable to earlier returns of their own kind.

Proof credit: @Qwert-ly.
-/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {x z : ℕ → Bool} {b : ℕ → ℤ} {n d : ℕ}
/-- Recover one return count from a row of stations. The first A is
at index a, the next n letters are C and the next letter is A. -/
lemma readCount (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true)
    (stop : x (a+n+1) = false) :
    counts w C e i = n ∧ b (a+n+1) = e (i+1) := by
  obtain ⟨_,inside,fin⟩ := Stream.bitsAt h v atA rfl
  have last := (Stream.bitsAt h v fin rfl).1
  rcases lt_trichotomy (counts w C e i) n with lt|eq|gt
  · have := mid (counts w C e i+1) (by omega) (by omega)
    rw [← Nat.add_assoc,last] at this
    contradiction
  · exact ⟨eq,eq ▸ fin⟩
  have := inside (n+1) (by omega) (by omega)
  rw [← Nat.add_assoc,stop] at this
  contradiction

structure Setting (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) : Prop
    extends DoubleSwitch.Switching w A C R S B M L e price Q where
  twoA : cap w A R = 2
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma low (i : ℕ) : w (e i) = 2 := h.lowA (h.late i) (h.step i).start
lemma bound (i : ℕ) : counts w C e i ≤ 2 := (h.count_bound i).trans h.maximum.le
lemma alphabet : FiniteLetters (counts w C e) := ⟨3,fun i => by have := h.bound i; omega⟩
lemma afterZero (z : counts w C e i = 0) : 0 < counts w C e (i+1) := by
  obtain ⟨n,p⟩ := h.run (i+1)
  have := h.run_bound (h.run_step.mpr ⟨z,p⟩)
  have := h.twoA
  rw [show n = 0 by omega] at p
  exact h.run_zero.mp p
lemma uniqueLabel (eq : counts w C e i = counts w C e j) :
    spanLabel e i = spanLabel e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · have z' := eq.symm.trans z
    exact h.final_eq z (h.afterZero z) z' (h.afterZero z')
  rw [h.names i pos,h.names j (by omega),eq]
lemma codec : Coding w A e (counts w C e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  exact ⟨h.uniqueLabel,h.count_unique⟩
lemma above (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e j := by
  by_contra! bad
  have z : counts w C e j = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  have lt := (h.rank.lower j i).mpr ⟨_,fo⟩
  rw [h.lastSelf g z (h.afterZero z)] at lt
  exact lt.not_ge (g.peak i)
lemma smaller (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    counts w C e i < counts w C e j := by
  have pos : 0 < s := by
    have hi := fo.high
    have nn := fo.nn
    by_contra! le
    rw [show s = 0 by omega,add_zero,h.low] at hi
    omega
  rcases lt_trichotomy (counts w C e i) (counts w C e j) with lt|eq|gt
  · exact lt
  · exact (h.literal.extended cp (by omega) (h.uniqueLabel eq)).elim
  have too := cp.le (h.higherTail gt).flip (by rw [sub_sub_cancel,h.low])
  omega
lemma inward (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (one : counts w C e j = 1) : counts w C e t = 0 := by
  have lt := h.smaller fo cp
  have z : counts w C e i = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  obtain ⟨_,_,seed⟩ := h.first_exit g
  obtain ⟨a,u,_,r⟩ := seed 0
  obtain ⟨⟨c,v,_,_,inC⟩,pos,_,_⟩ := h.inner_exit h.lowC g r
  have za := h.isSelf g r.begin_
  have same := h.uniqueLabel (za.trans z.symm)
  have small := h.winner r.two
  have rest := h.switchK (i := a) (j := a+2) (t := j) r.restore
    (by omega) same (by omega)
  have eq := rest.unique cp
  have len := h.labelSize r.two
  have len' := h.labelSize (h.atCount one (by omega))
  have : e (a+2+1) = e (a+3) := rfl
  have tie : s = u := by omega
  subst s
  by_contra! ne
  obtain ⟨d,p⟩ := h.positive (i := t) (by omega)
  have hit := direct_copy h.best.toBestPair v p.out u pos.le (by omega)
  have := r.fork.low
  have := fo.high
  omega
local notation "D" => counts w C e
lemma terminal (pos : 0 < q) (ge : counts w C e (a+q) ≤ counts w C e a)
    (path : Trail (counts w C e) a q) : False := by
  rcases ge.eq_or_lt with eq|gt
  · apply h.codec.noCube h.actual h.basic a q pos
    intro k hi
    rcases Nat.eq_zero_or_pos k with rfl|lo
    · exact eq.symm
    exact path (a+k) (by omega) (by omega)
  exact h.orderBan h.low pos gt (fun i lo hi => h.uniqueLabel (path i lo hi))

/-- Every late 21 continues with 2. The overlap argument excludes 210
for all run bounds. The two equal final entries of 211 violate order. -/
lemma after21 : ∃ N, ∀ i ≥ N, D i = 2 → D (i+1) = 1 → D (i+2) = 2 := by
  obtain ⟨N,live⟩ := h.alphabet.settled 3
  refine ⟨N,?_⟩
  intro i hi two one
  have lim := h.bound (i+2)
  by_contra ne
  rcases (show D (i+2) = 0 ∨ D (i+2) = 1 by omega) with zero|win
  · exact h.no_turn (live i hi) (two.trans h.maximum.symm) one zero
  apply h.terminal (a := i) (q := 1) (by decide) (by omega)
  intro k lo high
  rw [show k = i+1 by omega]
  exact one.trans win.symm

/-- A 2 is dearer than a 1. A full copy against a 1 would give a
stay, so its cube must be clipped. A split after the first visit to C
leaves no room for a second 2 directly after the earlier 1. -/
lemma clipped (v : F3Trace.Window w A e n l p s f B q r) (two : D n = 2) :
    D (n-q) = 1 ∧ (2 ≤ q → D (n-q+1) < 2) := by
  have gt := h.above v.fork
  have one : D (n-q) = 1 := by
    have lt := (h.rank.lower (n-q) n).mpr ⟨s,v.fork⟩
    have bound := h.bound (n-q)
    by_contra ne
    rw [h.uniqueLabel (show D (n-q) = D n by omega)] at lt
    exact (lt_irrefl _ lt)
  refine ⟨one,?_⟩
  intro big
  rcases v.clip with ⟨full,_⟩|⟨rfl,_⟩
  · have cp := v.completeFrom (u := n-3*q) h.actual h.basic full
      (by have := v.fits; omega)
    have := h.inward v.fork cp one
    omega
  by_contra! bad
  have := h.partial_many v big (by omega)
  have := h.bound (n+1-3*q)
  omega
end Setting

/-- The outside entries of a triple centered on 1 are related by this
involution. It exchanges 0 and 1 and fixes 2. -/
def reflect : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem reflect_twice (n : ℕ) : reflect (reflect n) = n := by
  match n with
  | 0 | 1 | _+2 => rfl

/-- A double C followed by a single A forces CCACACC.
The same rule can be read from the other station. -/
def DoubleRule (D : Seq) (N : ℕ) : Prop :=
  ∀ i ≥ N, D i = 2 → 0 < D (i+1) → D (i+1) = 1 ∧ D (i+2) = 2

structure Reflection (D : Seq) (N : ℕ) : Prop where
  small : ∀ i, D i ≤ 2
  double : ∀ i ≥ N, D i = D (i+1) → D i = 1
  turn : ∀ i ≥ N, D (i+1) = 1 → D (i+2) = reflect (D i)

namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
local notation "D" => counts w C e

/-- Suppose there were two consecutive 2's. Pay for the second one.
One period back, the copied first 2 precedes a 1. Thus 21 would have
to continue with 2 where a clipped copy permits at most 1. -/
lemma doubleRule : ∃ N, DoubleRule D N := by
  obtain ⟨N,next⟩ := h.after21
  obtain ⟨m,off⟩ := h.available
  obtain ⟨j,_,win⟩ := h.head 0
  refine ⟨max (2*N+2) m,?_⟩
  intro i hi two pos
  have one : D (i+1) = 1 := by
    have bound := h.bound (i+1)
    by_contra bad
    have lt := h.higher (i := i+1) (fun eq => bad (h.winner eq))
    rw [← win] at lt
    obtain ⟨l,fork⟩ := (h.rank.lower j _).mp lt
    obtain ⟨p,s,f,q,r,v⟩ := off (i+1) (by omega) j l fork
    obtain ⟨base,small⟩ := h.clipped v (by omega)
    have := v.fits
    have := v.small
    have big : 2 ≤ q := by
      have := v.pos
      by_contra! ne
      rw [show i+1-q = i by omega,two] at base
      contradiction
    have eq := (h.codec.code _ _).mpr (v.matched (i := i-q) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega),two] at eq
    rw [show i+1-q = i-q+1 by omega] at base small
    exact (small big).ne (next _ (by omega) eq base)
  exact ⟨one,next i (by omega) two one⟩

variable {e' : ℕ → ℤ} {p' Q' : Seq} {N : ℕ}

/-- Change stations at the C just before AA. The beginning 01 reads
as C A A C A. The opposite rule extends this to C A A C A C A A C,
which reads as 0110 from the first A. -/
lemma swap01 (other : Stream w C A S R B M L e')
    (rule : DoubleRule (counts w A e') N) (late : e' N ≤ e i)
    (zero : D (i+1) = 0) (one : D (i+2) = 1) :
    D (i+3) = 1 ∧ D (i+4) = 0 := by
  obtain ⟨b,x,start,_,tape⟩ := build h.best.toLivePair (b := false) (h.step i).start
  have v : Layout w A C R S B M L b x := ⟨h.toBoth,tape,start.symm ▸ h.late i⟩
  let t := D i
  have pos : 0 < t := Nat.pos_of_ne_zero (fun z => (h.afterZero z).ne' zero)
  obtain ⟨_,left,fin⟩ := Stream.bitsAt h.toStream v start (n := t) rfl
  simp only [Nat.zero_add] at left fin
  have atC := tape.hit t
  rw [left t pos le_rfl] at atC
  obtain ⟨j,hj,eq⟩ := other.locateA atC
    (late.trans (start.ge.trans (tape.strict.monotone (Nat.zero_le t))))
  obtain ⟨a1,_,f1⟩ := Stream.bitsAt h.toStream v fin zero
  obtain ⟨a2,c3,f2⟩ := Stream.bitsAt h.toStream v f1 one
  have a4 := (Stream.bitsAt h.toStream v f2 rfl).1
  have tw : ∀ k, 0 < k → k ≤ 2 → inv x (t+k) = true := by
    intro k lo hi
    apply inv_true.mpr
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact a1
    exact a2
  obtain ⟨two,at3⟩ := readCount other v.reverse eq.symm tw
    (inv_false.mpr (c3 1 (by decide) (by decide)))
  have next : 0 < counts w A e' (j+1) := by
    by_contra! bad
    obtain ⟨_,_,at4⟩ := Stream.bitsAt other v.reverse at3
      (show counts w A e' (j+1) = 0 by omega)
    have : x (t+4) = true := inv_false.mp (Stream.bitsAt other v.reverse at4 rfl).1
    exact Bool.noConfusion (this.symm.trans a4)
  obtain ⟨single,pair⟩ := rule j hj two next
  obtain ⟨_,_,at5⟩ := Stream.bitsAt other v.reverse at3 single
  obtain ⟨c5,aa,_⟩ := Stream.bitsAt other v.reverse at5 pair
  have a6 : x (t+6) = false := inv_true.mp (aa 1 (by decide) (by decide))
  have a7 : x (t+7) = false := inv_true.mp (aa 2 (by decide) (by decide))
  obtain ⟨one',at6⟩ := readCount h.toStream v f2 (n := 1)
    (by intro k lo hi; rw [show k = 1 by omega]; exact inv_false.mp c5) a6
  exact ⟨one',(readCount h.toStream v at6 (n := 0) (by intros; omega) a7).1⟩

/-- A single rule, read in the two orientations, forces the three
triples 011, 110 and 212 around 1. -/
theorem reflection (other : Setting w C A S R B M L e' p' Q') :
    ∃ N, Reflection D N := by
  obtain ⟨N,rule⟩ := h.doubleRule
  obtain ⟨P,opposite⟩ := other.doubleRule
  obtain ⟨K,late⟩ := h.beyond (e' P)
  have swap (a : ℕ) (ha : K+1 ≤ a) (zero : D a = 0) (one : D (a+1) = 1) :
      D (a+2) = 1 ∧ D (a+3) = 0 := by
    have f := h.swap01 other.toStream opposite (i := a-1)
      (late.trans (h.strict.monotone (by omega)))
    rw [Nat.sub_add_cancel (by omega),show a-1+2 = a+1 by omega,
      show a-1+3 = a+2 by omega,show a-1+4 = a+3 by omega] at f
    exact f zero one
  refine ⟨max (K+2) N,h.bound,?_,?_⟩
  · intro i hi eq
    have small := h.bound i
    have nz : D i ≠ 0 := fun z => (h.afterZero z).ne' (eq.symm.trans z)
    by_contra bad
    have := (rule i (by omega) (by omega) (by omega)).1
    omega
  intro i hi mid
  have := h.bound i
  rcases (show D i = 0 ∨ D i = 1 ∨ D i = 2 by omega) with z|o|t
  · rw [z]
    exact (swap i (by omega) z mid).1
  · have z : D (i-1) = 0 := by
      by_contra bad
      apply h.terminal (a := i-1) (q := 1) (by decide)
      · rw [Nat.sub_add_cancel (by omega)]
        omega
      intro k lo high
      rw [show k = i by omega]
      exact o.trans mid.symm
    have f := swap (i-1) (by omega) z (by rwa [Nat.sub_add_cancel (by omega)])
    rw [show i-1+3 = i+2 by omega] at f
    rw [o]
    exact f.2
  rw [t]
  exact (rule i (by omega) t (by omega)).2
end Setting

namespace Reflection
variable {D : Seq} {N : ℕ} (u : Reflection D N)
include u

/-- In either direction the neighbors of a 1 determine each other. -/
lemma across (hi : N+2 ≤ i) (mid : D (i-1) = 1) :
    D (i-2) = reflect (D i) := by
  have f := u.turn (i-2) (by omega) (by rwa [show i-2+1 = i-1 by omega])
  rw [Nat.sub_add_cancel (by omega)] at f
  rw [f,reflect_twice]
end Reflection

namespace Setting
variable {N n : ℕ} (h : Setting w A C R S B M L e price Q)
include h
local notation "D" => counts w C e

/-- Count a stay only from its own station. The earlier return cannot
be clipped. One period back the count must be 1. For q = 1 we see
a double. For q ≥ 2 the two preceding entries agree at the two forks. -/
lemma ordinary (u : Reflection D N) (late : 2*N+6 ≤ n)
    (v : F3Trace.Window w A e n l p s f B q r) (zero : D n = 0) :
    r = 0 ∧ D (n-q) = 1 := by
  have pos := v.pos
  have fit := v.fits
  have above := h.above v.fork
  have full : r = 0 := by
    rcases v.clip with ⟨eq,_⟩|⟨rfl,_⟩
    · exact eq
    have := h.partial_target v above
    omega
  refine ⟨full,?_⟩
  have matchAt (k : ℕ) (lo : n+1 ≤ k+3*q) (hi : k+q < n) :
      D k = D (k+q) := (h.codec.code _ _).mpr (v.matched (by omega) hi)
  by_cases small : q = 1
  · subst q
    have eq := matchAt (n-2) (by omega) (by omega)
    rw [show n-1 = n-2+1 by omega,← eq]
    exact u.double _ (by omega) eq
  have cp (k : ℕ) (lo : 0 < k) (hi : k ≤ 2) : D (n-q-k) = D (n-k) := by
    have eq := matchAt (n-q-k) (by omega) (by omega)
    rwa [show n-q-k+q = n-k by omega] at eq
  have one := cp 1 (by decide) (by decide)
  have prev : D (n-1) ≠ 1 := by
    intro mid
    have eq := cp 2 (by decide) (by decide)
    rw [u.across (by omega) (one.trans mid),u.across (by omega) mid] at eq
    have := congrArg reflect eq
    rw [reflect_twice,reflect_twice] at this
    omega
  have left := u.double (n-q-1) (by omega)
  have right := u.double (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at left
  rw [Nat.sub_add_cancel (by omega)] at right
  have := h.bound (n-q)
  have := h.bound (n-1)
  omega

/-- All stays have the same word, and the fork with an ordinary
return is strictly inside the first C. -/
lemma standard :
    ∃ a j s, D a = 0 ∧ D j = 1 ∧
      ForkAt w A (e a) (e (a+1)) (e j) (e (j+1)) s ∧ SwitchFork w A C L s := by
  obtain ⟨X,g⟩ := h.greatest
  obtain ⟨_,_,seed⟩ := h.first_exit g
  obtain ⟨a,s,_,r⟩ := seed 0
  obtain ⟨⟨c,v,_,_,before⟩,pos,_,zero⟩ := h.inner_exit h.lowC g r
  have matchStay {t u : ℤ} (late : L ≤ t) (p : Edge w A C false false t u) :
      SameReturn w t u (e (a+3)) (e (a+4)) := by
    obtain ⟨i,rfl,rfl⟩ := h.visits _ _ late p.self
    exact (h.codec.code _ _).mp ((h.zero_of_edge p).trans zero.symm)
  have room := r.fork.bound
  have same {t u : ℤ} (late : L ≤ t) (p : Edge w A C false false t u) : t+s < u := by
    have := (matchStay late p).1
    omega
  refine ⟨a+3,a+2,s,zero,h.winner r.two,r.fork,pos.le,?_,?_,?_⟩
  · intro t u m n lt lm p q
    obtain ⟨i,rfl,rfl⟩ := h.visits _ _ lt p.self
    obtain ⟨k,rfl,rfl⟩ := h.visits _ _ lm q.self
    exact (h.codec.code i k).mp ((h.zero_of_edge p).trans (h.zero_of_edge q).symm)
  · exact fun _ _ => same
  intro t u m n lt p q
  have cp := direct_copy h.best.toBestPair v q
  have head := (matchStay lt p).2.sub (show s ≤ u-t by have := same lt p; omega)
  exact ⟨head.trans (r.fork.common.trans (cp.sub (by omega))),
    (cp s pos.le (by omega)).symm.trans r.fork.low⟩

/-- If the ordinary duration is T and the disagreement is s symbols
after arrival, the left edge of the cube is exactly T-s before the
earlier repeated station ends. -/
theorem conserved {start : ℤ} (le : start ≤ e 0) (u : Reflection D N) :
    ∃ s d, Conserved w A C B L start s d := by
  obtain ⟨a,j,s,stay,one,fo,prices⟩ := h.standard
  obtain ⟨m,off⟩ := h.available
  refine ⟨s,e (j+1)-e j-s,prices,e (max m (2*N+6)),?_⟩
  intro t b lt edge
  obtain ⟨n,late,rfl,rfl⟩ := h.atReturn edge.self lt
  have zero := h.zero_of_edge edge
  have given := forkMove fo (h.step n) (h.step j)
    ((h.codec.code _ _).mp (stay.trans zero.symm)) ((h.codec.code _ _).mp rfl)
  obtain ⟨p,l,f,q,r,v⟩ := off n (by omega) _ _ given
  obtain ⟨rfl,base⟩ := h.ordinary u (by omega) v zero
  have same := (h.codec.code (n-q) j).mp (base.trans one.symm)
  have eq := forkUnique (forkMove v.fork (h.step n) (h.step j)
    ((h.codec.code _ _).mp rfl) same) given
  subst l
  have fit := v.fits
  have pos := v.pos
  have cp := v.completeFrom (u := n-3*q) h.actual h.basic rfl (by omega)
  have smaller := h.smaller v.fork cp
  obtain ⟨_,old⟩ := h.zero (i := n-3*q) (by omega)
  have room := F1Rows.Triple.restored_room h.codec cp (by have := fo.nn; omega)
  have end_ := v.complete rfl
  rw [show n+1-3*q = n-3*q+1 by omega,v.next] at end_
  have := v.back
  have := same.1
  have := v.late
  have := h.base
  have := h.initial
  have := h.actual.bp
  exact ⟨_,_,le.trans (h.strict.monotone (Nat.zero_le (n-3*q))),
    h.strict (by omega),step_of_slice old,by omega,by omega,p,v.pay.endpoint,by omega,by omega⟩
end Setting
end SmallCaps

theorem Both.full_pair (h : Both w A C R S B M L)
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
  apply layout.no_conservation
  rw [eq]
  intro side
  cases side
  · exact left.conserved (min_le_left _ _) r
  exact right.conserved (min_le_right _ _) r'
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Both
variable (h : Both w A C R S B M L)
include h
theorem noSwitchPair (sw : Switches w A C) (other : Switches w C A) : False := by
  rcases adjacent h with v|v
  · exact h.flip.full_pair other sw v
  exact h.full_pair sw other v
end Both
end OMA.CurlingProof.Alternating

/- Excluding both repeating rows -/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
theorem Both.impossible (h : Both w A C R S B M L) : False := by
  rcases one_switch h with first | second
  · exact h.noSwitchPair first (h.agreeSwitch.mp first)
  exact h.noSwitchPair (h.agreeSwitch.mpr second) second
theorem no_two_repeating (act : Actual w B M) (g : StrongPair w A C)
    (p : LiveRow w A C R) (q : LiveRow w C A S)
    (left : R.repeats) (right : S.repeats) : False := by
  obtain ⟨_,h⟩ := setup act g p q left right
  exact h.impossible
end OMA.CurlingProof.Alternating
