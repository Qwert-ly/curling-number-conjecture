module

public import Curling.Mixed

@[expose] public section

/-!
# Coincident preferences and the final isolated cases

The fixed six- and seven-trip continuations here are conclusions under specific branch hypotheses, not assumptions on all returns.

Proof credit: @Qwert-ly.
-/

/- The two switch preferences coincide -/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
theorem impossible : False := by
  obtain ⟨b,n,c⟩ := h.passage
  obtain ⟨a,_,copy⟩ := h.trackLive c 0
  let q := n+6
  have size : q = n+6 := rfl
  have pos : 0 < q := by omega
  have path : Trail (spanLabel e) a q := by
    intro i lo hi
    have eq := Track.repeats (b := b) (n := n) (N := Q (cap w C S)) (W := Q 2) (D := Q 1)
      (i := i-a) (by omega) (by omega)
    rw [← copy _ (by omega),← copy _ (by omega),
      show a+(i-a) = i by omega,show a+(i-a+(n+6)) = i+q by omega] at eq
    exact eq
  have max_ : spanLabel e a = Q (cap w C S) := copy 0 (by omega)
  have win : spanLabel e (a+q) = Q 2 :=
    (copy q (by omega)).trans Track.middle
  have rest := (h.extra _ a win (by rw [h.top_count max_]; exact h.high)).swapEnds
  have := h.labelSize win
  have := h.inside
  have left : Tail w w (e (a+1)) (e (a+q+1)) (e (a+q+1)-e (a+q)-(-1)) :=
    rest.copy.sub (by omega)
  have := (h.step (a+q)).later
  have fit := fitsOfLow h.actual left (by omega) (by
    rw [show e (a+q+1)-(e (a+q+1)-e (a+q)-(-1)) = e (a+q)-1 by omega]
    exact (h.step (a+q)).start.low h.best.left)
  have clash := h.literal.force h.actual h.basic (s := -1) le_rfl pos path left
    (by intro _ lo hi; omega) fit
  rw [← sub_eq_add_neg,(h.step (a+3*q)).start.low h.best.left] at clash
  omega
end ExtendedLow
theorem Both.oneSwitch (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) : False := by
  obtain ⟨_,_,_,_,_,_,v,u⟩ := h.onlyLow sw other
  rcases v.divide u with g|⟨_,g⟩
  · exact g.impossible
  exact g.impossible
theorem Both.agreeSwitch (h : Both w A C R S B M L) :
    Switches w A C ↔ Switches w C A :=
  ⟨fun u => Classical.byContradiction fun v => h.oneSwitch u v,
    fun u => Classical.byContradiction fun v => h.flip.oneSwitch u v⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
theorem Isolated.Layout.interior (p : Isolated.Layout w A C R S B M L) :
    ∃ e z v m, Isolated.Stream w A C R S B M L e ∧ Isolated.SoleHigh w C e B M z v m := by
  obtain ⟨e,z,m,h,row,fixed⟩ := p.longReady
  have lt : z < m := row.le.lt_of_ne (by rintro rfl; exact h.noMaximum row)
  obtain ⟨v,d⟩ := h.firstRise row lt
  have below : v < m := d.le.lt_of_ne (by rintro rfl; exact h.noLast d)
  exact ⟨e,z,v,m,h,h.sole (h.spaced ⟨d,below⟩ fixed)⟩
end OMA.CurlingProof

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {i j k l m n t v z : ℕ}
lemma Spaced.shortSkip (d : Spaced w C e B M z v m)
    (s : Skipped (weight e) m i n) : Seen (weight e) i (n + 1) := by
  obtain ⟨r,len,top⟩ := d.near i
  have le : n ≤ r := le_of_not_gt fun lt => (s.first r lt).ne top
  exact d.seen _ (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem sameBack (d : Spaced w C e B M z v m)
    (p : Skipped (weight e) m i n) (q : Skipped (weight e) m j k)
    (left : l ≤ n) (right : l ≤ k) :
    weight e (i + (n - l)) = weight e (j + (k - l)) := by
  obtain ⟨u,eq⟩ := d.row.maxSeen
  have a := d.shortSkip p
  have b := d.shortSkip q
  rw [← eq] at p q
  rcases le_total k n with le|le
  · have cp := h.chain p q a b le (k - l) (by omega)
    rwa [show n - k + (k - l) = n - l by omega] at cp
  have cp := h.chain q p b a le (n - l) (by omega)
  rw [show k - n + (n - l) = k - l by omega] at cp
  exact cp.symm
lemma shortVZ (d : Interior w C e B M z v m) (i : ℕ)
    (a : weight e i = m) (b : weight e (i + 1) = v) (c : weight e (i + 2) = z)
    (end_ : weight e (i + 3) = m) : False := by
  have gap : GapSeen (weight e) v m 2 := by
    refine ⟨fun j => weight e (i + j),d.row.short i (by decide),⟨by decide,
      lt_of_lt_of_eq d.below a.symm,b,?_,lt_of_lt_of_eq d.below end_.symm⟩,end_⟩
    intro r lo hi
    rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
    · exact b.le
    exact c.le.trans d.lt.le
  have := (h.gapFour d gap).1
  omega
lemma skippedVZ (d : Interior w C e B M z v m)
    (p : Triple (weight e) v z m) :
    ∃ i, Skipped (weight e) m i 2 ∧ weight e i = v ∧ weight e (i + 1) = z := by
  obtain ⟨i,_,a,b,c⟩ := p 0
  refine ⟨i,⟨?_,c.ge,?_⟩,a,b⟩
  · intro r l
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a d.below
    exact lt_of_eq_of_lt b (d.lt.trans d.below)
  intro j high cp
  exact h.shortVZ d j (le_antisymm (d.row.top j) high) ((cp 0 (by decide)).trans a)
    ((cp 1 (by decide)).trans b) ((cp 2 (by decide)).trans c)
lemma belowVZ (d : Spaced w C e B M z v m)
    (p : Triple (weight e) v z m) (s : Skipped (weight e) m i n)
    (low : weight e i < z) (small : ∀ j, j < n → weight e (i + j) ≤ z) : False := by
  obtain ⟨k,q,start,next⟩ := h.skippedVZ d.toInterior p
  have := d.lt
  have := d.below
  rcases lt_or_ge n 2 with short|long
  · rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · have bad : m ≤ weight e i := s.last
      omega
    have eq : weight e i = weight e (k + 1) := h.sameBack d s q (l := 1) le_rfl (by decide)
    omega
  have eq : weight e (i + (n - 2)) = weight e k := h.sameBack d s q long le_rfl
  have := small (n - 2) (by omega)
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {i m n q r t u v z : ℕ}
structure Ladder (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends SoleHigh w C e B M z v m where
  last : LateSplit w C e v m
  alphabet : ∀ i, weight e i = z ∨ weight e i = v ∨ weight e i = m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderFork (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    LateSplit w C e (weight e i) (weight e n) := by
  have less := h.forkPrice fo
  have first := h.latePrice d.pick.late
  have last := h.latePrice d.last
  have ne := d.row.least _ _ _ fo
  rcases d.alphabet i with l|l|l
  · rw [l]
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r]
      exact d.pick.late
    rw [r]
    exact h.extendLate d.pick.late d.last
  · rw [l] at less ⊢
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r] at less
      omega
    rw [r]
    exact d.last
  rw [l] at less
  rcases (d.alphabet n).resolve_left ne with r|r
  · rw [r] at less
    omega
  rw [r] at less
  omega
lemma ladderClip (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (win : F3Trace.Window w C e n j p s f B q r) :
    r = 1 ∧ weight e (n - q) = weight e i := by
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (h.fullApart (h.ladderFork d win.fork) win)
  have data : ClipPay w C e B q (weight e i) (weight e (n - q)) (weight e n) :=
    ⟨n,j,p,s,f,win,rfl,rfl,i,rfl,fo⟩
  exact ⟨rfl,le_antisymm (h.clip_le data).1 (h.lateFloor (h.ladderFork d fo) fo win)⟩
lemma noZZ (d : Ladder w C e B M z v m) (pos : 0 < i)
    (l : weight e i = z) : weight e (i + 1) ≠ z := by
  intro r
  have bad := h.ordered (i - 1) 1 (by decide) (by
    intro k lk uk
    rw [show k = 1 by omega,show i - 1 + 1 = i by omega,l,r])
  rw [show i - 1 + 1 = i by omega,l] at bad
  have := d.alphabet (i - 1)
  have := d.lt
  have := d.below
  omega
lemma ladderPrimary (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (base : weight e (n - q) = z) (prev : weight e (n - 1) ≠ z) :
    weight e (second n q) = v := by
  have := win.pos
  have := win.fits
  have big : q ≠ 1 := by intro eq; subst q; exact prev base
  have low := h.secondLt win (u := n + 1 - 3 * q) (by omega)
  have top := d.row.top (n + 1 - 3 * q)
  have ne : weight e (second n q) ≠ z := by
    rw [second,ite_eq_right big]
    exact h.noZZ d (by omega) base
  have := d.alphabet (second n q)
  omega
lemma ladderNext (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (cmp : weight e (n - q) = v) (sec : weight e (second n q) = z)
    (st : n + 1 = u + 3 * q) : weight e (u + 1) ≠ z := by
  have := win.pos
  have := d.lt
  have big : q ≠ 1 := by
    intro eq
    subst q
    rw [second,ite_eq_left rfl] at sec
    omega
  rw [second,ite_eq_right big] at sec
  rw [h.trail win (i := u + 1) (by omega) (by omega)]
  by_cases two : q = 2
  · rw [show u + 1 + q = n - q by omega,cmp]
    omega
  rw [h.trail win (i := u + 1 + q) (by omega) (by omega),
    show u + 1 + q + q = n - q + 1 + 1 by omega]
  exact h.noZZ d (by omega) sec
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingPairs
open OMA.F1.EventWidth
variable {D : ℕ → ℕ} {z K a b k N : ℕ}
def record (D : ℕ → ℕ) (z : ℕ) (small : ∀ i, D i < K) (i : ℕ) : Bool ⊕ Fin K :=
  if i % 2 = 0 then .inl (decide (D (i / 2) = z)) else .inr ⟨D (i / 2),small _⟩
variable (small : ∀ i, D i < K)
lemma parity (eq : record D z small a = record D z small b) : a % 2 = b % 2 := by
  unfold record at eq
  split at eq
  · split at eq
    · omega
    contradiction
  split at eq
  · contradiction
  omega
lemma value (odd : a % 2 = 1) (eq : record D z small a = record D z small b) :
    D (a / 2) = D (b / 2) := by
  have := parity small eq
  rw [record,record,ite_eq_right (by omega : a % 2 ≠ 0),ite_eq_right (by omega : b % 2 ≠ 0)] at eq
  exact congrArg Fin.val (Sum.inr.inj eq)
lemma test (even : a % 2 = 0) (eq : record D z small a = record D z small b) :
    D (a / 2) = z ↔ D (b / 2) = z := by
  have same := parity small eq
  rw [record,record,ite_eq_left even,ite_eq_left (same.symm.trans even)] at eq
  simpa using Sum.inl.inj eq
lemma recordFree (free : NoCube D 0) : NoCube (record D z small) N := by
  intro i _ p pos cp
  have := parity small (cp 0 (by omega))
  have even : p = 2 * (p / 2) := by omega
  apply free (i / 2) (by omega) (p / 2) (by omega)
  intro j hj
  let t := 2 * j + (1 - i % 2)
  have odd : (i + t) % 2 = 1 := by unfold t; omega
  have eq := value small odd (cp t (by unfold t; omega))
  rwa [show (i + t) / 2 = i / 2 + j by unfold t; omega,
    show (i + t + p) / 2 = i / 2 + j + p / 2 by unfold t; omega] at eq
lemma history (ha : 2 * k + 2 ≤ a) (hb : 2 * k + 2 ≤ b)
    (cp : PastEq (record D z small) a b (2 * k + 2)) :
    a % 2 = b % 2 ∧ PastEq D (a / 2) (b / 2) k ∧
    (a % 2 = 1 → (D (a / 2) = z ↔ D (b / 2) = z)) := by
  have eq := cp 0 (by omega)
  have := parity small eq
  have same : a % 2 = b % 2 := by omega
  refine ⟨same,?_,?_⟩
  · intro i l
    let j := 2 * i + a % 2
    have odd : (a - (j + 1)) % 2 = 1 := by unfold j; omega
    have h := value small odd (cp j (by unfold j; omega))
    rwa [show (a - (j + 1)) / 2 = a / 2 - (i + 1) by unfold j; omega,
      show (b - (j + 1)) / 2 = b / 2 - (i + 1) by unfold j; omega] at h
  intro odd
  have h := test small (by omega) eq
  rwa [show (a - (0 + 1)) / 2 = a / 2 by omega,
    show (b - (0 + 1)) / 2 = b / 2 by omega] at h
lemma agree (par : a % 2 = b % 2)
    (first : a % 2 = 0 → (D (a / 2) = z ↔ D (b / 2) = z))
    (last : a % 2 = 1 → D (a / 2) = D (b / 2)) :
    record D z small a = record D z small b := by
  by_cases even : a % 2 = 0
  · rw [record,record,ite_eq_left even,ite_eq_left (par.symm.trans even)]
    simp [first even]
  rw [record,record,ite_eq_right even,ite_eq_right (by omega : b % 2 ≠ 0)]
  exact congrArg Sum.inr (Fin.ext (last (by omega)))
end OMA.CurlingPairs

namespace OMA.CurlingProof.Isolated
open OMA.F1.EventWidth OMA.CurlingPairs
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b N z : ℕ} {pay : ℕ → Prop} {edge : ℕ → ℕ → Prop}
def DoubleTicket (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  pay a ∧ ∃ i c, edge a c ∧ c ≤ 2 * i + 2 ∧ Witness w C e B (a / 2) (b / 2) i
structure DoubleBalance (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (N : ℕ) : Prop where
  issue : ∀ a, N ≤ a → pay a → ∃ i, edge a i
  back : ∀ a i, N ≤ a → pay a → edge a i → i ≤ a ∧ pay i
  unique : ∀ a b i, N ≤ a → N ≤ b → pay a → pay b → edge a i → edge b i → a = b
  ask : ∀ a b j, N ≤ a → N ≤ b → weight e (a / 2 - 1) = weight e (b / 2 - 1) →
    (a % 2 = 0 ↔ weight e (b / 2) = z) →
    ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j →
    DoubleTicket w C e B pay edge a b
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma doubleFork (law : DoubleBalance w C e B z pay edge N) (row : Preferred w C e z)
    (ha : N ≤ a) (hb : N ≤ b) (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (last : a % 2 = 1 → (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (lt : price w C e B (weight e (b / 2)) < price w C e B (weight e (a / 2))) :
    DoubleTicket w C e B pay edge a b := by
  obtain ⟨j,fork⟩ := h.priceFork lt
  have ne := row.least _ _ _ fork
  refine law.ask _ _ _ ha hb prev ⟨?_,?_⟩ fork
  · intro even
    by_contra bad
    exact first even ⟨fun x => (ne x).elim,fun x => (bad x).elim⟩
  intro eq
  by_contra bad
  exact ne ((last (by omega)).mpr eq)
theorem doubleImpossible (law : DoubleBalance w C e B z pay edge N)
    (row : Preferred w C e z) : False := by
  classical
  let src (a : ℕ) := if hit : ∃ i, edge a i then Nat.find hit else a
  have chosen (a : ℕ) (ha : N ≤ a) (pa : pay a) : edge a (src a) := by
    have ex := law.issue a ha pa
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_spec ex
  have earliest (a i : ℕ) (link : edge a i) : src a ≤ i := by
    have ex : ∃ i, edge a i := ⟨i,link⟩
    unfold src
    rw [dite_eq_left ex]
    exact Nat.find_min' ex link
  have small : ∀ i, weight e i < (2 * B).toNat := fun i => by have := h.small i; omega
  have ban : NoCube (record (weight e) z small) N :=
    recordFree small (fun i _ p pos cp => h.cube_free i p pos cp)
  apply OMA.F1.EventWidth.paid (f := src) ban pay
  · exact fun a ha pa => law.back a _ ha pa (chosen a ha pa)
  · intro a ha b hb pa pb eq
    have left := chosen a ha pa
    rw [eq] at left
    exact law.unique a b _ ha hb pa pb left (chosen b hb pb)
  intro d
  let k := 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat + 1
  have large : 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat ≤ k := by dsimp [k]; omega
  have pos : 0 < k := by dsimp [k]; omega
  refine ⟨2 * k + 2,?_⟩
  intro a b ha hb sa sb same
  obtain ⟨par,cp,last⟩ := history small (by omega) (by omega) same
  have prev : weight e (a / 2 - 1) = weight e (b / 2 - 1) := cp 0 pos
  have equal (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z)) :
      weight e (a / 2) = weight e (b / 2) := by
    rcases lt_trichotomy (price w C e B (weight e (b / 2))) (price w C e B (weight e (a / 2)))
      with lt|eq|gt
    · obtain ⟨pa,i,c,link,le,t⟩ := h.doubleFork law row (a := a) (b := b)
        (by omega) (by omega) prev first last lt
      have := earliest a c link
      have := sa pa
      exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp)
    · exact (h.priceEq eq).symm
    obtain ⟨pb,i,c,link,le,t⟩ := h.doubleFork law row (a := b) (b := a) (by omega) (by omega) prev.symm
      (fun l yes => first (by omega) yes.symm) (fun l => (last (by omega)).symm) gt
    have := earliest b c link
    have := sb pb
    exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp.symm)
  refine agree small par ?_ ?_
  · intro even
    by_contra bad
    exact bad (by rw [equal (fun _ => bad)])
  intro odd
  exact equal (fun _ => by omega)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b c i m n q u v z : ℕ}
def LMark (D : ℕ → ℕ) (z m a : ℕ) :=
  if a % 2 = 0 then D (a / 2) ≠ z ∧ D (a / 2 - 1) ≠ z else D (a / 2) = m
def LType (D : ℕ → ℕ) (z v a q : ℕ) :=
  (a % 2 = 0 ∧ D (a / 2 - q) = z) ∨ (a % 2 = 1 ∧ D (a / 2 - q) = v)
def LEdge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z v a c : ℕ) :=
  ∃ u j p s f q, F3Trace.Window w C e (a / 2) j p s f B q 1 ∧
    a / 2 + 1 = u + 3 * q ∧ LType (weight e) z v a q ∧
    ((weight e (second (a / 2) q) = v ∧ c = 2 * u + 1) ∨
     (weight e (second (a / 2) q) = z ∧ c = 2 * u + 2))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderBack (d : Ladder w C e B M z v m) (paid : LMark (weight e) z m a)
    (edge : LEdge w C e B z v a c) : c ≤ a ∧ LMark (weight e) z m c := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := edge
  have := win.pos
  have := d.lt
  have lt := h.secondLt win st
  rcases src with ⟨sec,rfl⟩|⟨sec,rfl⟩
  · have eq := d.above u (by omega)
    rw [LMark,ite_eq_right (by omega : (2 * u + 1) % 2 ≠ 0),
      show (2 * u + 1) / 2 = u by omega]
    exact ⟨by omega,eq⟩
  have after : weight e (u + 1) ≠ z := by
    rcases kind with ⟨even,cmp⟩|⟨_,cmp⟩
    · rw [LMark,ite_eq_left even] at paid
      have := h.ladderPrimary d win cmp paid.2
      omega
    exact h.ladderNext d win cmp sec st
  rw [LMark,ite_eq_left (by omega : (2 * u + 2) % 2 = 0),show (2 * u + 2) / 2 = u + 1 by omega]
  exact ⟨by omega,after,show weight e u ≠ z by omega⟩
theorem ladderUnique (d : Ladder w C e B M z v m)
    (one : LEdge w C e B z v a c) (two : LEdge w C e B z v b c) : a = b := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := one
  obtain ⟨u',_,_,_,_,q',win',st',kind',src'⟩ := two
  have both : u = u' ∧ weight e (second (a / 2) q) = weight e (second (b / 2) q') := by
    rcases src with ⟨_,_⟩|⟨_,_⟩
    · rcases src' with ⟨_,_⟩|⟨_,_⟩
      · omega
      omega
    rcases src' with ⟨_,_⟩|⟨_,_⟩
    · omega
    omega
  obtain ⟨rfl,eq⟩ := both
  have same := h.partUnique win win' st st' eq
  have width : q = q' := by omega
  have := d.lt
  unfold LType at kind kind'
  rw [same,width] at kind
  omega
lemma ladderEdge (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (paid : LMark (weight e) z m a)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  obtain ⟨p,s,f,q,r,win⟩ := off _ late _ j fo
  obtain ⟨rfl,cmp⟩ := h.ladderClip d fo win
  have := win.fits
  have lt := h.higher win
  have := d.row.top (a / 2)
  have kind : LType (weight e) z v a q := by
    have := d.alphabet (b / 2)
    unfold LType
    omega
  let u := a / 2 + 1 - 3 * q
  have st : a / 2 + 1 = u + 3 * q := by unfold u; omega
  have low := h.secondLt win st
  have := d.row.top u
  have sec := d.alphabet (second (a / 2) q)
  rcases sec with z'|v'|bad
  · exact ⟨paid,u,2 * u + 2,⟨u,j,p,s,f,q,win,st,kind,.inr ⟨z',rfl⟩⟩,
      le_rfl,j,p,s,f,q,1,win,st,fo⟩
  · exact ⟨paid,u,2 * u + 1,⟨u,j,p,s,f,q,win,st,kind,.inl ⟨v',rfl⟩⟩,
      by omega,j,p,s,f,q,1,win,st,fo⟩
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b m n v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderIssue (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (paid : LMark (weight e) z m a) :
    ∃ c, LEdge w C e B z v a c := by
  have test : ∃ i j, (a % 2 = 0 ↔ weight e i = z) ∧
      ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e i) (e (i + 1)) j := by
    by_cases even : a % 2 = 0
    · rw [LMark,ite_eq_left even] at paid
      obtain ⟨i,j,eq,fo⟩ := h.againstPreferred d.row.toPreferred paid.1
      exact ⟨i,j,⟨fun _ => eq,fun _ => even⟩,fo⟩
    rw [LMark,ite_eq_right even] at paid
    obtain ⟨i,eq⟩ := d.pick.present
    have less := h.latePrice d.last
    rw [← eq,← paid] at less
    obtain ⟨j,fo⟩ := h.priceFork less
    exact ⟨i,j,by have := d.lt; omega,fo⟩
  obtain ⟨i,j,base,fo⟩ := test
  have eq : 2 * i / 2 = i := by omega
  obtain ⟨_,_,c,edge,_⟩ := h.ladderEdge d off (b := 2 * i) (j := j) late
    (by rwa [eq]) paid (by rwa [eq])
  exact ⟨c,edge⟩
lemma ladderAsk (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (ha : 2 * n + 6 ≤ a) (hb : 2 * n + 6 ≤ b)
    (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  refine h.ladderEdge d off (by omega) base ?_ fo
  unfold LMark
  split
  · rename_i even
    refine ⟨d.row.least _ _ _ fo,?_⟩
    intro bad
    have ne := h.noZZ d (by omega) (prev.symm.trans bad)
    rw [show b / 2 - 1 + 1 = b / 2 by omega] at ne
    exact ne (base.mp even)
  rename_i odd
  have := h.lateHigher (h.ladderFork d fo)
  have := d.alphabet (b / 2)
  have := d.row.top (a / 2)
  exact d.above _ (by omega)
theorem noLadder (d : Ladder w C e B M z v m) : False := by
  obtain ⟨n,off⟩ := h.offers
  refine h.doubleImpossible (pay := LMark (weight e) z m) (edge := LEdge w C e B z v)
    (N := 2 * n + 6) ?_ d.row.toPreferred
  exact ⟨fun _ l paid => h.ladderIssue d off (by omega) paid,
    fun _ _ _ paid edge => h.ladderBack d paid edge,
    fun _ _ _ _ _ _ _ x y => h.ladderUnique d x y,
    fun _ _ _ l g prev base fo => h.ladderAsk d off l g prev base fo⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma belowSkip (d : Spaced w C e B M z v m) (low : weight e i < z)
    (bad : ∀ j, z < weight e j → weight e (j + 1) = weight e i →
      weight e (j + 2) = weight e (i + 1) → False) :
    ∃ n, Skipped (weight e) m i n ∧ ∀ r, r < n → weight e (i + r) ≤ z := by
  have lt := d.lt.trans d.below
  obtain ⟨n,len,top,rest⟩ := d.firstAfter (fun a => z < a) lt i
  change z < weight e (i + n) at top
  have small (r : ℕ) (l : r < n) := le_of_not_gt (rest r l)
  have pos : 0 < n := by
    by_contra! no
    rw [show n = 0 by omega,Nat.add_zero] at top
    omega
  have no (j : ℕ) (gt : z < weight e j)
      (cp : ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + r)) : False :=
    bad j gt (cp 0 (by omega)) (cp 1 (by omega))
  refine ⟨n,⟨fun r l => (small r l).trans_lt lt,?_,
    fun j high => no j (lt.trans_le high)⟩,small⟩
  by_contra! lower
  obtain ⟨u,hit⟩ := d.row.maxSeen
  obtain ⟨j,l,cp⟩ := h.afterLarge (n := n) (d.seen i (by omega))
    (fun r hr => (small r hr).trans_lt top) (Or.inr ⟨u,by rwa [hit]⟩)
  exact no j (top.trans_le l) cp
lemma lateNoLow (d : SoleHigh w C e B M z v m) (p : Triple (weight e) v z m)
    (late : LateSplit w C e v m) (i : ℕ) : z ≤ weight e i := by
  by_contra! low
  obtain ⟨n,s,small⟩ := h.belowSkip d.toSpaced low (by
    intro j high one _
    have pay := (h.lowExit d (d.row.pair j) high (lt_of_eq_of_lt one low)).2
    exact h.noEarlyPay pay (lt_of_eq_of_lt one low) (h.extendLate d.pick.late late))
  exact h.belowVZ d.toSpaced p s low small
lemma sideChoice (d : SoleHigh w C e B M z v m) (pa : Present (weight e) a)
    (lo : z < a) (hi : a < v) :
    ∃ b, Triple (weight e) v z b ∧ Selection w C e B 0 v a b ∧ (b < z ∨ b = m) := by
  obtain ⟨x,word,_,_,_,_,four,five,sel⟩ := h.sixRise d.toFirstRise
    (h.highTriple d.toFirstRise pa lo) hi
  have tr := word.triple (i := 4) (by decide)
  change Triple _ (x 4) (x 5) (x 6) at tr
  rw [four,five] at tr
  refine ⟨_,tr,sel,?_⟩
  obtain ⟨i,eq⟩ := sel.present
  have ne : x 6 ≠ z := by
    obtain ⟨j,g,hit⟩ := sel
    obtain ⟨_,_,_,_,_,win,_⟩ := g.hit
    exact hit ▸ d.row.least _ _ _ win.fork
  rcases ne.lt_or_gt with small|big
  · exact .inl small
  rcases lt_trichotomy (x 6) v with lt|same|gt
  · exact False.elim (lt.ne (h.onlyValley d.toInterior tr big lt).2)
  · have := h.selectPrice sel
    rw [same] at this
    exact (lt_irrefl _ this).elim
  exact .inr (eq.symm.trans (d.above i (by omega)))
theorem noSVZ (d : SoleHigh w C e B M z v m)
    (p : Triple (weight e) a v z) (high : z < a) : False := by
  obtain ⟨x,o,_,_,_,three,four,sel⟩ := h.fiveUp d.toFirstRise p high
  have eq := d.only (o.present (i := 5) (by decide)) (h.selectHigher sel)
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [three,four,eq] at tr
  rw [eq] at sel
  have min := h.lateNoLow d tr sel.late
  refine h.noLadder ⟨d,sel.late,?_⟩
  intro i
  rcases (min i).eq_or_lt with same|gt
  · exact .inl same.symm
  rcases lt_trichotomy (weight e i) v with lt|same|large
  · obtain ⟨b,_,pick,small|rfl⟩ := h.sideChoice d (d.row.present i) gt lt
    · obtain ⟨j,hit⟩ := pick.present
      exact False.elim (small.not_ge ((min j).trans hit.le))
    exact False.elim (h.selectApart pick sel.late)
  · exact .inr (.inl same)
  exact .inr (.inr (d.above i large))
lemma noHighV (d : SoleHigh w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) a v) (gt : z < a) : a = v := by
  by_contra ne
  exact h.noSVZ d (h.abovePair d.row.toPreferred p ne d.lt) gt
lemma noMV (d : SoleHigh w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) m v) : False :=
  d.below.ne' (h.noHighV d p (d.lt.trans d.below))
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lowToV (d : Interior w C e B M z v m)
    (p : OMA.CurlingWords.Pair (weight e) t v) (lt : t < z) : False := by
  obtain ⟨i,le,cp⟩ := h.wordAbove d.row (n := 1) (twoOften p) (by
    intro j hj
    rw [show j = 0 by omega]
    exact lt.trans d.lt) d.below
  change v ≤ weight e i at le
  have one : weight e (i + 1) = t := cp 0 (by decide)
  have two : weight e (i + 2) = v := cp 1 (by decide)
  have tr := d.row.triple i
  rw [one,two] at tr
  have word := threeOften tr
  obtain ⟨x,o,c,least⟩ := (word.shortenWord (k := 2) (by decide)).extend h.finite (price w C e B)
  have h0 : x 0 = weight e i := c 0 (by decide)
  have h1 : x 1 = t := c 1 (by decide)
  have bound : price w C e B (x 2) ≤ price w C e B v :=
    least v ((word.next (i := 2) (by decide)).change (fun j l => (c j l).symm))
  have := d.lt
  have ne : x 2 ≠ z := by
    intro eq
    have q := o.triple (i := 0) (by decide)
    change Triple _ (x 0) (x 1) (x 2) at q
    rw [h0,h1,eq] at q
    exact lt.ne (h.onlyValley d q lt (by omega)).1
  obtain ⟨_,_,g⟩ := h.chooseWord o least 0
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [h1] at pay
  exact (h.dearJump d.toFirstRise pay lt).not_ge bound
lemma doubleAtV (d : SoleHigh w C e B M z v m) :
    Triple (weight e) z v v := by
  obtain ⟨i,hit⟩ := d.pick.present
  have seen : Present (weight e) v := by rw [← hit]; exact d.row.present _
  obtain ⟨s,le,p⟩ := h.fromAbove d.row seen d.below
  have eq := h.noHighV d p (d.lt.trans_le le)
  subst s
  obtain ⟨j,l,left,right⟩ := p 1
  have prev := d.row.pair (j - 1)
  rw [show j - 1 + 1 = j by omega,left] at prev
  have first : weight e (j - 1) = z := by
    rcases lt_trichotomy (weight e (j - 1)) z with lt|yes|gt
    · exact False.elim (h.lowToV d.toInterior prev lt)
    · exact yes
    have bad := h.ordered (j - 1) 1 (by decide) (by
      intro k lo hi
      rw [show k = 1 by omega,show j - 1 + 1 = j by omega,left,right])
    rw [show j - 1 + 1 = j by omega,left] at bad
    exact (bad.ne (h.noHighV d prev gt)).elim
  have tr := d.row.triple (j - 1)
  rwa [show j - 1 + 2 = j + 1 by omega,show j - 1 + 1 = j by omega,first,left,right] at tr
lemma doubleDecision (d : SoleHigh w C e B M z v m)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1)) (len : 3 ≤ n)
    (l : x (n - 3) = z) (mid : x (n - 2) = v) (r : x (n - 1) = v)
    (loc : LocalOnly w C e B (a + n)) : Selection w C e B 0 v z (x n) := by
  have ne : x n ≠ z := by
    intro eq
    have tr := o.triple (i := n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega,show n - 2 + 2 = n by omega,mid,r,eq] at tr
    exact h.noSVZ d tr d.lt
  apply h.bySlot d.row.toPreferred g ne
  intro j p s f q t win
  have one := loc _ _ _ _ _ _ win
  subst q
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · refine ⟨rfl,?_,?_⟩
    · rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega),r]
    change weight e (a + n - 3) = z
    rw [show a + n - 3 = a + (n - 3) by omega,g.text _ (by omega),l]
  have := (h.localPart g win).2.2 (by omega)
  omega
theorem doubleChoice (d : SoleHigh w C e B M z v m) :
    ∃ b, Triple (weight e) v v b ∧ Selection w C e B 0 v z b ∧ b ≠ z ∧ b ≠ v := by
  obtain ⟨x,i,o,l,mid,r,g⟩ := h.pickTriple (h.doubleAtV d)
  have := d.lt
  have sel := h.doubleDecision d g o le_rfl l mid r (h.threeLocal g (by omega))
  have tr := o.triple (i := 1) (by decide)
  change Triple _ (x 1) (x 2) (x 3) at tr
  rw [mid,r] at tr
  refine ⟨_,tr,sel,fun eq => h.noSVZ d (eq ▸ tr) d.lt,?_⟩
  exact fun eq => h.wordDouble g (by decide) (show x 2 ≤ x 1 by omega) (eq.trans r.symm)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a m v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem crossWord (d : FirstRise w C e B M z v m)
    (p : Present (weight e) a) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = z ∧ x 2 = v ∧ x 3 = z ∧ x 4 = v ∧
      Selection w C e B 1 z v (x 5) := by
  have tr := h.highTriple d p (d.lt.trans gt)
  obtain ⟨x,o,c,least⟩ := (threeOften tr).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = z := c 1 (by decide)
  have h2 : x 2 = v := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.localBase d.row.toPreferred g3 (h.threeLocal g3 (by omega))
    (show x 1 ≠ x 2 by omega) (show z < x 2 by omega)
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.nextUp d g4 (h.fourLocal g4 (by omega)) (by decide) (show z < x 2 by omega) h3
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,h.bySlot d.row.toPreferred g ne ?_⟩
  intro j p' s f q t win
  have := win.pos
  by_cases one : q = 1
  · subst q
    rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g win).2.1
      omega
    have bad : x 4 < x 3 := (h.localPart g win).2.2 (by decide)
    omega
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) win (by omega)
  exact g.bigSlot (by decide) (by decide) h3 h4
end Stream
end OMA.CurlingProof.Isolated

/- The two final choices for the isolated case -/

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t v y z : ℕ}
structure FinalTwo (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) : Prop extends SoleHigh w C e B M z v m where
  select : Selection w C e B 0 v z b
  double : Triple (weight e) v v b
  ends : b = m ∨ (b < z ∧ FirstPay w C e B z b m ∧ Triple (weight e) v b m)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem finalTwo (d : SoleHigh w C e B M z v m) : ∃ b, FinalTwo w C e B M z v m b := by
  obtain ⟨b,tr,sel,ne,other⟩ := h.doubleChoice d
  refine ⟨b,d,sel,tr,?_⟩
  rcases ne.lt_or_gt with lo|gt
  · have pair : OMA.CurlingWords.Pair (weight e) v b := (threeOften tr).pair (i := 1) (by decide)
    have exit := h.lowExit d pair d.lt lo
    exact .inr ⟨lo,exit.2,exit.1⟩
  rcases other.lt_or_gt with lt|large
  · exact False.elim (h.noInteriorSource d.toInterior sel gt lt)
  exact .inl (d.only ((threeOften tr).present (i := 2) (by decide)) large)
lemma skipAtV (d : SoleHigh w C e B M z v m)
    (start : weight e i = v) (end_ : weight e (i + n) = m)
    (low : ∀ r, r < n → weight e (i + r) < m) : Skipped (weight e) m i n := by
  refine ⟨low,end_.ge,?_⟩
  intro j hi cp
  have first := (cp 0 (by omega)).trans start
  change weight e (j + 1) = v at first
  have top := le_antisymm (d.row.top j) hi
  have p := d.row.pair j
  rw [top,first] at p
  exact h.noMV d p
lemma finalWitness (d : FinalTwo w C e B M z v m b) :
    ∃ i, Skipped (weight e) m i 2 ∧ weight e i = v ∧
      (weight e (i + 1) = v ∨ weight e (i + 1) < z) := by
  have ex : ∃ x, Triple (weight e) v x m ∧ (x = v ∨ x < z) := by
    rcases d.ends with eq|⟨low,_,tr⟩
    · exact ⟨v,eq ▸ d.double,.inl rfl⟩
    exact ⟨b,tr,.inr low⟩
  obtain ⟨x,tr,small⟩ := ex
  obtain ⟨i,_,l,mid,r⟩ := tr 0
  have := d.lt
  have := d.below
  refine ⟨i,h.skipAtV d.toSoleHigh l r ?_,l,by omega⟩
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact lt_of_eq_of_lt l d.below
  exact lt_of_eq_of_lt mid (by omega)
theorem finalTail (d : FinalTwo w C e B M z v m b)
    (s : Skipped (weight e) m i n) (l : 2 ≤ n) :
    weight e (i + (n - 2)) = v ∧ weight e (i + (n - 1)) ≠ z := by
  obtain ⟨j,k,first,second⟩ := h.finalWitness d
  have cmp : weight e (i + (n - 1)) = weight e (j + 1) :=
    h.sameBack d.toSpaced s k (l := 1) (by omega) (by decide)
  have := d.lt
  exact ⟨(h.sameBack d.toSpaced s k l le_rfl).trans first,by omega⟩
lemma finalNoRegular (d : FinalTwo w C e B M z v m b)
    (p : OMA.CurlingWords.Pair (weight e) t z) (lt : t < z) : False := by
  obtain ⟨i,_,l,r⟩ := p 0
  obtain ⟨n,s,small⟩ := h.belowSkip d.toSpaced (lt_of_eq_of_lt l lt) (by
    intro j high one two
    have tr := d.row.triple j
    rw [one,two,l,r] at tr
    exact lt.ne (h.onlyValley d.toInterior tr lt high).1)
  have := d.lt
  have := d.below
  have len : 2 ≤ n := by
    by_contra! short
    have last := s.last
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · change m ≤ weight e i at last
      omega
    omega
  have := (h.finalTail d s len).1
  have := small (n - 2) (by omega)
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t u v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalLowRise (d : FinalTwo w C e B M z v m b)
    (p : OMA.CurlingWords.Pair (weight e) t a) (lo : t < z) (gt : t < a) : a = m := by
  rcases lt_trichotomy a z with ls|eq|big
  · exact False.elim (h.noLowRise d.toInterior p gt ls)
  · subst a
    exact False.elim (h.finalNoRegular d p lo)
  rcases lt_trichotomy a v with ls|eq|large
  · exact False.elim (h.lowToMiddle d.toInterior p lo big ls)
  · subst a
    exact False.elim (h.lowToV d.toInterior p lo)
  exact d.toSoleHigh.only ((twoOften p).present (i := 1) (by decide)) large
lemma finalJump (d : FinalTwo w C e B M z v m b) (p : Present (weight e) t)
    (lo : t < z) : FirstPay w C e B z t m := by
  obtain ⟨y,choice,rfl|pay⟩ := h.firstFollower d.row.toPreferred p
  · exact False.elim (h.finalNoRegular d choice.seen lo)
  have eq := h.finalLowRise d choice.seen lo (h.payRise pay).1
  exact eq ▸ pay
lemma finalLowUnique (d : FinalTwo w C e B M z v m b) (p : Present (weight e) t)
    (q : Present (weight e) u) (l : t < z) (r : u < z) : t = u :=
  h.flipUnique (h.finalJump d p l) (h.finalJump d q r) l r (d.lt.trans d.below)
lemma finalJumpAt (d : FinalTwo w C e B M z v m b) (lo : weight e i < z) :
    weight e (i + 1) = m := by
  refine h.finalLowRise d (d.row.pair i) lo ?_
  by_contra! lower
  have same := h.finalLowUnique d (d.row.present i) (d.row.present (i + 1)) lo
    (lower.trans_lt lo)
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have bad := h.ordered (j - 1) 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega,show j - 1 + 1 = j by omega,first,last,same])
  rw [show j - 1 + 1 = j by omega,first] at bad
  exact bad.ne (h.finalLowUnique d (d.row.present _) (d.row.present i) (bad.trans lo) lo)
lemma finalNoZZ (d : FinalTwo w C e B M z v m b) (l : weight e i = z) :
    weight e (i + 1) ≠ z := by
  intro r
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have bad := h.ordered (j - 1) 1 (by decide) (by
    intro k lo hi
    rw [show k = 1 by omega,show j - 1 + 1 = j by omega,first,last,l,r])
  rw [show j - 1 + 1 = j by omega,first,l] at bad
  have p := d.row.pair (j - 1)
  rw [show j - 1 + 1 = j by omega,first,l] at p
  exact h.finalNoRegular d p bad
lemma finalNoVZM (d : FinalTwo w C e B M z v m b) (tr : Triple (weight e) v z m) : False := by
  obtain ⟨i,s,_,last⟩ := h.skippedVZ d.toInterior tr
  exact (h.finalTail d s le_rfl).2 last
lemma finalFour (d : FinalTwo w C e B M z v m b) (l : weight e i = v)
    (mid : weight e (i + 1) = z) (lo : weight e (i + 2) < m)
    (last : weight e (i + 3) = m) : False := by
  have s := h.skipAtV d.toSoleHigh l last (by
    intro r hr
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt l d.below
    · exact lt_of_eq_of_lt mid (d.lt.trans d.below)
    exact lo)
  have eq : weight e (i + 1) = v := (h.finalTail d s (by decide)).1
  exact d.lt.ne (mid.symm.trans eq)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalNoMiddle (d : FinalTwo w C e B M z v m b)
    (pa : Present (weight e) a) (lo : z < a) (hi : a < v) : False := by
  obtain ⟨t,tr,_,low|rfl⟩ := h.sideChoice d.toSoleHigh pa lo hi
  · obtain ⟨i,_,l,mid,r⟩ := tr 0
    have lt := lt_of_eq_of_lt r low
    exact h.finalFour d l mid (lt.trans (d.lt.trans d.below)) (h.finalJumpAt d lt)
  exact h.finalNoVZM d tr
theorem finalLetters (d : FinalTwo w C e B M z v m b) (i : ℕ) :
    weight e i < z ∨ weight e i = z ∨ weight e i = v ∨ weight e i = m := by
  rcases lt_trichotomy (weight e i) z with lt|eq|gt
  · exact .inl lt
  · exact .inr (.inl eq)
  rcases lt_trichotomy (weight e i) v with lt|eq|large
  · exact False.elim (h.finalNoMiddle d (d.row.present i) gt lt)
  · exact .inr (.inr (.inl eq))
  exact .inr (.inr (.inr (d.above i large)))
theorem finalCross (d : FinalTwo w C e B M z v m b) :
    Selection w C e B 1 z v v := by
  obtain ⟨x,o,_,_,two,three,four,sel⟩ := h.crossWord d.toFirstRise d.row.maximum d.below
  obtain ⟨i,_,cp⟩ := o 0
  have lt := h.selectHigher sel
  have labels := h.finalLetters d (i + 5)
  rw [cp 5 (by decide)] at labels
  have ne : x 5 ≠ m := by
    intro eq
    exact h.finalFour d (i := i + 2) ((cp 2 (by decide)).trans two) ((cp 3 (by decide)).trans three)
      (lt_of_eq_of_lt ((cp 4 (by decide)).trans four) d.below) ((cp 5 (by decide)).trans eq)
  rwa [show x 5 = v by omega] at sel
lemma finalLate (d : FinalTwo w C e B M z v m b) (late : LateSplit w C e v m) : False := by
  rcases d.ends with eq|⟨lo,pay,_⟩
  · exact h.selectApart (eq ▸ d.select) late
  exact h.noEarlyPay pay lo (h.extendLate d.pick.late late)
lemma finalPrice (d : FinalTwo w C e B M z v m b) :
    price w C e B v < price w C e B m := by
  have lt := h.selectPrice d.select
  rcases d.ends with eq|⟨_,jump,_⟩
  · rwa [eq] at lt
  exact lt.trans (h.payRise jump).2
lemma finalTop (d : FinalTwo w C e B M z v m b) (i : ℕ) :
    price w C e B (weight e i) ≤ price w C e B m := by
  rcases h.finalLetters d i with lo|eq|eq|eq
  · exact (h.payRise (h.finalJump d (d.row.present i) lo)).2.le
  · rw [eq]
    exact ((h.payRise d.pay).2.trans (h.finalPrice d)).le
  · rw [eq]
    exact (h.finalPrice d).le
  rw [eq]
lemma finalNoM (d : FinalTwo w C e B M z v m b)
    (win : F3Trace.Window w C e n j p s f B q r) : weight e (n - q) ≠ m := by
  intro eq
  have lt := h.forkPrice win.fork
  rw [eq] at lt
  exact lt.not_ge (h.finalTop d _)
lemma finalNoClipV (d : FinalTwo w C e B M z v m b)
    (win : F3Trace.Window w C e n j p s f B q 1) : weight e (n - q) ≠ v := by
  intro eq
  have top := d.above n (lt_of_eq_of_lt eq.symm (h.higher win))
  have late := LateSplit.ofWindow win
  rw [eq,top] at late
  exact h.finalLate d late
end Stream
end OMA.CurlingProof.Isolated

/- The seven-trip case and its exceptional returns -/

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
structure SevenEnd (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m t : ℕ) : Prop
    extends FinalTwo w C e B M z v m t where
  low : t < z
  prev : ∀ i, weight e (i+1) = m → weight e i = t
  after : ∀ i, weight e i = m → weight e (i+1) = z
  short : ∀ i, weight e i = m → weight e (i+1) = z → weight e (i+2) = v →
    weight e (i+3) = v → weight e (i+4) = t → False
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenLetters (i : ℕ) : weight e i = t ∨ weight e i = z ∨ weight e i = v ∨ weight e i = m := by
  refine (h.finalLetters d.toFinalTwo i).imp_left ?_
  obtain ⟨k,tag⟩ := d.select.present
  intro lo
  exact h.finalLowUnique d.toFinalTwo (d.row.present i) (by rw [←tag]; exact d.row.present k) lo d.low
lemma sevenLeast (i : ℕ) : t ≤ weight e i := by
  have := h.sevenLetters d i
  have := d.low
  have := d.lt
  have := d.below
  omega
lemma sevenJump (eq : weight e i = t) : weight e (i+1) = m :=
  h.finalJumpAt d.toFinalTwo (lt_of_eq_of_lt eq d.low)
lemma sevenZ (eq : weight e i = z) : weight e (i+1) = t ∨ weight e (i+1) = v := by
  have := h.sevenLetters d (i+1)
  have := h.finalNoZZ d.toFinalTwo eq
  have n := mt (d.prev i) (by have := d.low; omega)
  omega
lemma sevenV (eq : weight e i = v) :
    weight e (i+1) = t ∨ weight e (i+1) = z ∨ weight e (i+1) = v := by
  have := h.sevenLetters d (i+1)
  have n := mt (d.prev i) (by have := d.low; have := d.lt; omega)
  omega
lemma sevenVV (a : weight e i = v) (b : weight e (i+1) = v) : weight e (i+2) = t := by
  rcases h.sevenV d b with lo|ze|ve
  · exact lo
  · have tr := d.row.triple i
    change weight e (i+2) = z at ze
    rw [a,b,ze] at tr
    exact (h.noSVZ d.toSoleHigh tr d.lt).elim
  have bad := h.ordered i 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega,b,ve])
  rw [a,b] at bad
  exact (lt_irrefl _ bad).elim
lemma sevenVZ (a : weight e i = v) (b : weight e (i+1) = z) : weight e (i+2) = v := by
  apply (h.sevenZ d b).resolve_left
  intro low
  have lt : weight e (i+2) < z := lt_of_eq_of_lt low d.low
  exact h.finalFour d.toFinalTwo a b (lt.trans (d.lt.trans d.below)) (h.sevenJump d low)
lemma sevenShort (a : weight e i = m) (b : weight e (i+1) = z)
    (c : weight e (i+2) = v) (r : weight e (i+3) = v) : False :=
  d.short i a b c r (h.sevenVV d c r)
lemma sevenPayment {N : ℕ} (off : Offers w C e B N) (late : N ≤ n) (lo : weight e n = t) :
    ∃ u q, n = u+3*q ∧ SquareTail (weight e) u q ∧ weight e u = z ∧ weight e (u+q) = v := by
  obtain ⟨i,tag⟩ := d.pick.present
  have lt := h.selectPrice d.select
  rw [←lo,←tag] at lt
  obtain ⟨j,fork⟩ := h.priceFork lt
  obtain ⟨p,s,g,q,r,win⟩ := off _ late _ _ fork
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := win.fits
    obtain ⟨u,eq⟩ : ∃ u, n = u+3*q := ⟨n-3*q,by omega⟩
    have tail := h.complete win eq
    have pos := tail.pos
    have step := tail.eqn q pos (by omega)
    rw [show u+q+q = n-q by omega] at step
    have top : weight e (u+q) ≠ m := by rw [step]; exact h.finalNoM d.toFinalTwo win
    have notlow : weight e u ≠ t := by
      intro bad
      have hit := h.sevenJump d bad
      have cmp := (tail.eqn 1 (by decide) (by omega)).symm.trans hit
      have := d.prev _ cmp
      have := tail.lower
      omega
    have := tail.lower
    have := h.sevenLetters d u
    have := h.sevenLetters d (u+q)
    have := d.low
    have := d.lt
    have := d.below
    exact ⟨u,q,eq,tail.toSquareTail,by omega,by omega⟩
  have := h.higher win
  have := h.sevenLeast d (n-q)
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenLift (size : 1 ≤ n) (len : n ≤ 3) (hit : weight e (i+n) = t)
    (except : ¬(weight e (i+(n-1)) = v ∧ (2 ≤ n → weight e (i+(n-2)) = v))) :
    ∃ j, (∀ r, r < n → weight e (j+r) = weight e (i+r)) ∧ weight e (j+n) = v ∧
      (weight e (j+n+1) = v ∨ (weight e (j+n+1) = t ∧ ∃ u, weight e u = z ∧ weight e (u+1) = t)) := by
  obtain ⟨N,off⟩ := h.offers
  obtain ⟨b,late,cp⟩ := d.toSpaced.seen i (n:=n+1) (by omega) N
  have same (r : ℕ) (l : r ≤ n) : weight e (b+r) = weight e (i+r) := cp r (by omega)
  obtain ⟨u,q,eq,g,src,mid⟩ := h.sevenPayment d off (by omega) ((same n le_rfl).trans hit)
  have pos := g.pos
  have last : weight e (u+2*q) = v := by
    rw [show u+2*q = u+q+q by omega,← g.eqn q pos (by omega),mid]
  have live : 2 ≤ q := by
    by_contra! bad
    apply except
    constructor
    · rw [←same _ (by omega),show b+(n-1) = u+2*q by omega,last]
    intro more
    rw [←same _ (by omega),show b+(n-2) = u+q by omega,mid]
  let j := u+2*q-n
  have here : j+n = u+2*q := by unfold j; omega
  refine ⟨j,?_,here.symm ▸ last,?_⟩
  · intro r l
    have loc := g.eqn (2*q-n+r) (by omega) (by omega)
    rwa [show u+(2*q-n+r) = j+r by omega,show u+q+(2*q-n+r) = b+r by omega,same r l.le] at loc
  have at1 : weight e (j+n+1) = weight e (u+1) := by
    rw [here,show u+2*q+1 = u+q+(q+1) by omega,←g.eqn (q+1) (by omega) (by omega),
      ← Nat.add_assoc,←g.eqn 1 (by decide) (by omega)]
  rcases h.sevenZ d src with a|a
  · exact .inr ⟨at1.trans a,u,src,a⟩
  exact .inl (at1.trans a)
lemma sevenNoB (a : weight e i = m) (b : weight e (i+1) = z)
    (c : weight e (i+2) = v) (r : weight e (i+3) = t) : False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (b.symm.trans (u.2 (by decide))))
  exact h.sevenShort d ((cp 0 (by decide)).trans a) ((cp 1 (by decide)).trans b)
    ((cp 2 (by decide)).trans c) ve
lemma sevenNoA (a : weight e i = m) (b : weight e (i+1) = z)
    (r : weight e (i+2) = t) : False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (b.symm.trans u.1))
  have first := (cp 0 (by decide)).trans a
  have second := (cp 1 (by decide)).trans b
  rcases next with more|⟨low,_⟩
  · exact h.sevenShort d first second ve more
  exact h.sevenNoB d first second ve low
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenNoZT (a : weight e i = z) (b : weight e (i+1) = t) : False := by
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have ze : weight e (j-1+1) = z := by rw [show j-1+1 = j by omega,first,a]
  have lo : weight e (j-1+2) = t := by rw [show j-1+2 = j+1 by omega,last,b]
  rcases h.sevenLetters d (j-1) with low|zz|vv|top
  · have := h.sevenJump d low
    have := d.lt
    have := d.below
    omega
  · exact h.finalNoZZ d.toFinalTwo zz ze
  · have := h.sevenVZ d vv ze
    have := d.low
    have := d.lt
    omega
  exact h.sevenNoA d top ze lo
lemma sevenUp (a : weight e i = z) : weight e (i+1) = v :=
  (h.sevenZ d a).resolve_left (h.sevenNoZT d a)
lemma sevenNoD (a : weight e i = z) (b : weight e (i+1) = v) (r : weight e (i+2) = t) :
    False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (a.symm.trans (u.2 (by decide))))
  rcases next with more|⟨_,u,ze,lo⟩
  · have low := h.sevenVV d ((cp 1 (by decide)).trans b) ve
    have := d.low
    have := d.lt
    change weight e (j+2+1) = t at low
    omega
  exact h.sevenNoZT d ze lo
lemma sevenChoice (a : weight e i = z) (b : weight e (i+1) = v) :
    weight e (i+2) = z ∨ weight e (i+2) = v :=
  (h.sevenV d b).resolve_left (h.sevenNoD d a b)
lemma sevenBlock (a : weight e i = m) :
    weight e (i+1) = z ∧ weight e (i+2) = v ∧ weight e (i+3) = z ∧ weight e (i+4) = v ∧
    weight e (i+5) = v ∧ weight e (i+6) = t ∧ weight e (i+7) = m := by
  have b := d.after _ a
  have c : weight e (i+2) = v := h.sevenUp d b
  have r : weight e (i+3) = z := (h.sevenChoice d b c).resolve_right (h.sevenShort d a b c)
  have l : weight e (i+4) = v := h.sevenUp d r
  have p : weight e (i+5) = v := by
    refine (h.sevenChoice d r l).resolve_left ?_
    intro bad
    change weight e (i+5) = z at bad
    have gt := h.ordered i 2 (by decide) (by
      intro x lo hi
      rcases show x = 1 ∨ x = 2 ∨ x = 3 by omega with rfl|rfl|rfl
      · exact b.trans r.symm
      · exact c.trans l.symm
      exact r.trans bad.symm)
    rw [a,c] at gt
    exact d.below.not_ge gt.le
  have q : weight e (i+6) = t := h.sevenVV d l p
  exact ⟨b,c,r,l,p,q,h.sevenJump d q⟩
lemma sevenShift (a : weight e i = m) (le : k ≤ 7) :
    weight e (i+k) = weight e (i+7+k) := by
  obtain ⟨b,c,f,g,l,p,u⟩ := h.sevenBlock d a
  obtain ⟨b',c',f',g',l',p',u'⟩ := h.sevenBlock d u
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.trans u.symm
  · exact b.trans b'.symm
  · exact c.trans c'.symm
  · exact f.trans f'.symm
  · exact g.trans g'.symm
  · exact l.trans l'.symm
  · exact p.trans p'.symm
  exact u.trans u'.symm
theorem noSevenEnd : False := by
  obtain ⟨i,a⟩ := d.row.maxSeen
  have b : weight e (i+7) = m := h.sevenShift d a (k:=0) (by decide) |>.symm.trans a
  have gt := h.ordered i 7 (by decide) (by
    intro r lo hi
    rcases le_or_gt r 7 with le|lt
    · exact h.sevenShift d a le
    have u := h.sevenShift d b (k:=r-7) (by omega)
    rwa [show i+7+(r-7) = i+r by omega,show i+7+7+(r-7) = i+7+r by omega] at u)
  rw [a,b] at gt
  exact lt_irrefl _ gt
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x u : ℕ → ℕ} {a b k m n q r v z : ℕ}
def PlainStep (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (a n k : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r →
    q = 1 ∨ (n = k + 5 ∧ q = 2 ∧ r = 1)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalTest (d : FinalTwo w C e B M z v m b) (g : Chosen w C e B x a n)
    (win : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    OMA.CurlingCycle.Paid x n q r ∧ x (n - q) ≠ m ∧ (r = 1 → x (n - q) ≠ v) := by
  have := g.fit _ _ _ _ _ _ win
  have := win.small
  have eq : weight e (a + n - q) = x (n - q) := by
    rw [show a + n - q = a + (n - q) by omega,g.text _ (by omega)]
  refine ⟨h.chosenPaid g win big,?_,?_⟩
  · exact fun same => h.finalNoM d win (eq.trans same)
  intro tag same
  subst r
  exact h.finalNoClipV d win (eq.trans same)
lemma plainFive (d : FinalTwo w C e B M z v m b)
    (g : Chosen w C e B x a (k + 5)) (o : Often (weight e) x (k + 5 + 1))
    (i0 : x k = m) (i1 : x (k + 1) = z) (i2 : x (k + 2) = v)
    (i3 : x (k + 3) = z) (i4 : x (k + 4) = v)
    (read : PlainStep w C e B a (k + 5) k) : x (k + 5) = v := by
  have := d.lt
  have := d.below
  have ne : x (k + 5) ≠ z := by
    intro eq
    have bad := h.wordOrder o k 2 (by decide) (by omega) (by
      intro j l r
      rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
      · exact i1.trans i3.symm
      · exact i2.trans i4.symm
      exact i3.trans eq.symm)
    omega
  refine h.selected (h.bySlot d.row.toPreferred g ne ?_) (h.finalCross d)
  intro j p s f q r win
  rcases read _ _ _ _ _ _ win with rfl|⟨_,rfl,rfl⟩
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x (k + 3) = x (k + 4) := (h.localFull g win).2.1
      omega
    have bad : x (k + 4) < x (k + 3) := (h.localPart g win).2.2 (by omega)
    omega
  exact g.bigSlot (by decide) (by omega) i3 i4
lemma march (d : FinalTwo w C e B M z v m b)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1))
    (cp : ∀ i, i < n → x i = u i) (lo : k < n) (hi : n ≤ k + 7)
    (block : u k = m ∧ u (k + 1) = z ∧ u (k + 2) = v ∧ u (k + 3) = z ∧
      u (k + 4) = v ∧ u (k + 5) = v ∧ u (k + 6) = b)
    (last : n = k + 7 → b < z ∧ u (k + 7) = m)
    (read : PlainStep w C e B a n k) : x n = u n := by
  obtain ⟨zero,one,two,three,four,five,six⟩ := block
  have x0 := (cp _ lo).trans zero
  have := d.lt
  have := d.below
  by_cases fth : n = k + 5
  · subst n
    rw [five]
    exact h.plainFive d g o x0 ((cp _ (by omega)).trans one) ((cp _ (by omega)).trans two)
      ((cp _ (by omega)).trans three) ((cp _ (by omega)).trans four) read
  have loc : LocalOnly w C e B (a + n) := fun _ _ _ _ _ _ win =>
    (read _ _ _ _ _ _ win).resolve_right fun bad => fth bad.1
  by_cases fst : n = k + 1
  · subst n
    rw [one]
    by_contra ne
    obtain ⟨_,_,_,_,q,_,win⟩ := h.windowAt d.row.toPreferred g ne
    have eq := loc _ _ _ _ _ _ win
    exact h.finalNoM d win (by rw [show a + (k + 1) - q = a + k by omega,g.text _ (by omega),x0])
  have x1 := (cp _ (by omega)).trans one
  by_cases snd : n = k + 2
  · subst n
    rw [two]
    exact h.nextUp d.toFirstRise g loc (by omega) (show z < x k by omega) x1
  have x2 := (cp _ (by omega)).trans two
  by_cases trd : n = k + 3
  · subst n
    rw [three]
    exact h.localBase d.row.toPreferred g loc
      (show x (k + 1) ≠ x (k + 2) by omega) (show z < x (k + 2) by omega)
  have x3 := (cp _ (by omega)).trans three
  by_cases fth' : n = k + 4
  · subst n
    rw [four]
    exact h.nextUp d.toFirstRise g loc (by omega) (show z < x (k + 2) by omega) x3
  have x4 := (cp _ (by omega)).trans four
  have x5 := (cp _ (by omega)).trans five
  by_cases sth : n = k + 6
  · subst n
    rw [six]
    exact h.selected (h.doubleDecision d.toSoleHigh g o (by omega) x3 x4 x5 loc) d.select
  have fin : n = k + 7 := by omega
  obtain ⟨low,eq⟩ := last fin
  subst n
  have x6 := (cp _ (by omega)).trans six
  have jump := h.finalJumpAt d (lt_of_eq_of_lt ((g.text _ (by omega)).trans x6) low)
  rw [show a + (k + 6) + 1 = a + (k + 7) by omega,g.text _ le_rfl] at jump
  exact jump.trans eq.symm
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingCycle
variable {z v m b s d i n k : ℕ}
def sevenWord (z v m b s d i : ℕ) :=
  if i = 0 then s else
  if (i + 7 - d) % 7 = 0 then m else
  if (i + 7 - d) % 7 = 6 then b else
  if (i + 7 - d) % 7 = 1 ∨ (i + 7 - d) % 7 = 3 then z else v
structure SevenTurn (z v m b s d : ℕ) : Prop where
  small : b < z
  low : z < v
  high : v < m
  offset : (d = 1 ∧ b < s) ∨ (d = 2 ∧ s = m) ∨ (d = 5 ∧ s = m)
def SevenRoot (d k : ℕ) := k = d ∨ k = d + 7 ∨ k = d + 14
namespace SevenTurn
variable (w : SevenTurn z v m b s d)
include w
lemma bounds : 1 ≤ d ∧ d ≤ 5 := by
  have := w.offset
  omega
lemma repeatSeven (pos : 0 < i) :
    sevenWord z v m b s d i = sevenWord z v m b s d (i + 7) := by
  have := w.bounds
  simp only [sevenWord,ite_eq_right pos.ne',ite_eq_right (by omega : i + 7 ≠ 0)]
  rw [show i + 7 + 7 - d = i + 7 - d + 7 by omega,Nat.add_mod_right]
lemma first : sevenWord z v m b s d d = m ∧ sevenWord z v m b s d 7 < s ∧
    (d ≠ 5 → sevenWord z v m b s d 13 = v) := by
  rcases w.offset with ⟨rfl,lt⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,lt,fun _ => rfl⟩
  · exact ⟨rfl,w.high,fun _ => rfl⟩
  exact ⟨rfl,w.high,fun no => (no rfl).elim⟩
lemma mark (pos : 0 < i) (eq : sevenWord z v m b s d i = m) : i % 7 = d := by
  have := w.small
  have := w.low
  have := w.high
  have := w.bounds
  simp only [sevenWord,ite_eq_right pos.ne'] at eq
  split at eq
  · omega
  split at eq
  · omega
  split at eq
  · omega
  omega
lemma rootBefore (start : d < n) (stop : n < 21) :
    ∃ k, SevenRoot d k ∧ k < n ∧ n ≤ k + 7 := by
  have := w.bounds
  unfold SevenRoot
  by_cases small : n ≤ d + 7
  · exact ⟨d,by omega⟩
  by_cases mid : n ≤ d + 14
  · exact ⟨d + 7,by omega⟩
  exact ⟨d + 14,by omega⟩
lemma block (rt : SevenRoot d k) :
    (sevenWord z v m b s d k = m ∧ sevenWord z v m b s d (k + 1) = z ∧
     sevenWord z v m b s d (k + 2) = v ∧ sevenWord z v m b s d (k + 3) = z ∧
     sevenWord z v m b s d (k + 4) = v ∧ sevenWord z v m b s d (k + 5) = v ∧
     sevenWord z v m b s d (k + 6) = b) ∧ sevenWord z v m b s d (k + 7) = m := by
  rcases rt with rfl|rfl|rfl
  all_goals
    rcases w.offset with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
end SevenTurn
end OMA.CurlingCycle

namespace OMA.CurlingCycle
variable {z v m b s d n k q t : ℕ} {x : ℕ → ℕ}
namespace SevenTurn
variable (w : SevenTurn z v m b s d) (u : Test x n q t)
    (start : d < n) (stop : n < 21) (cp : ∀ j, j < n → x j = sevenWord z v m b s d j)
    (top : x (n - q) ≠ m) (sec : t = 1 → x (n - q + 1) ≠ m)
include w u start stop cp top sec
lemma inside : 3 * q < n + 1 + t := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  by_contra! bound
  have zero := u.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,cp _ (by omega),cp _ (by omega)] at zero
  change s = sevenWord z v m b s d q at zero
  have atM := (cp d start).trans w.first.1
  by_cases inside : d + q < n
  · have eq := u.copies d (by omega) inside
    rw [atM,cp _ inside] at eq
    have := w.mark (by omega) eq.symm
    rw [show q = 7 by omega] at zero
    exact w.first.2.1.ne' zero
  have short : n - q < d := by
    by_contra! high
    exact top (by rwa [show n - q = d by omega])
  have eq : s = m := by have := w.offset; omega
  have := w.mark (by omega) (zero.symm.trans eq)
  have width : q = d := by omega
  apply sec (by omega)
  rwa [show n - q + 1 = d by omega]
theorem windowSeven (clip : t = 1 → x (n - q) ≠ v)
    (rt : SevenRoot d k) (l : k < n) (r : n ≤ k + 7) :
    (n = k + 5 ∧ q = 2 ∧ t = 1) ∨ (n = 20 ∧ d = 5 ∧ q = 7 ∧ t = 1) := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  have bound := w.inside u start stop cp top sec
  by_cases seven : q = 7
  · right
    have tag : t = 1 := by omega
    refine ⟨by omega,?_,seven,tag⟩
    by_contra ne
    apply clip tag
    rw [show n - q = 13 by omega,cp 13 (by omega),w.first.2.2 ne]
  left
  obtain ⟨⟨zero,_,_,three,_,five,_⟩,_⟩ := w.block rt
  have atM := (cp _ l).trans zero
  have kd : k % 7 = d := by unfold SevenRoot at rt; omega
  have miss : k + 3 * q < n + 1 + t := by
    by_contra! le
    by_cases early : k + q < n
    · have eq := u.copies k le early
      rw [atM,cp _ early] at eq
      have := w.mark (by omega) eq.symm
      omega
    have eq := u.copies (k - q) (by omega) (by omega)
    rw [show k - q + q = k by omega,atM,cp _ (by omega)] at eq
    have := w.mark (by omega) eq
    omega
  have two : q = 2 := by omega
  by_cases last : k + 6 ≤ n
  · have eq := u.copies (k + 3) (by omega) (by omega)
    rw [show k + 3 + q = k + 5 by omega,cp _ (by omega),cp _ (by omega),three,five] at eq
    exact False.elim (w.low.ne eq)
  exact ⟨by omega,two,by omega⟩
end SevenTurn
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b i k m s v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sevenBan (g : SevenTurn z v m b s k) :
    ¬ Often (weight e) (sevenWord z v m b s k) 21 := by
  intro o
  have lt := h.wordOrder o 0 7 (by decide) (by decide) (by
    intro j l _
    rw [Nat.zero_add,Nat.zero_add,Nat.add_comm 7 j]
    exact g.repeatSeven l)
  change s < sevenWord z v m b s k 7 at lt
  exact g.first.2.1.not_ge lt.le
theorem sevenStop (d : FinalTwo w C e B M z v m b) (g : SevenTurn z v m b s k)
    (seed : Often (weight e) (sevenWord z v m b s k) (k + 1))
    (after : k = 5 → ∀ i, weight e i = m → weight e (i + 1) = z) : False := by
  have := g.bounds
  obtain ⟨n,x,a,lo,hi,o,c,cp,bad⟩ := h.firstChange seed (by omega) (h.sevenBan g)
  by_cases exc : n = 20 ∧ k = 5
  · obtain ⟨rfl,rfl⟩ := exc
    have left : x 19 = m := cp 19 (by decide)
    have right := after rfl (a + 19) ((c.text 19 (by decide)).trans left)
    rw [show a + 19 + 1 = a + 20 by omega,c.text _ le_rfl] at right
    exact bad right
  obtain ⟨j,rt,l,r⟩ := g.rootBefore lo hi
  obtain ⟨block,last⟩ := g.block rt
  apply bad
  refine h.march d c o cp l r block (fun _ => ⟨g.small,last⟩) ?_
  intro j' p s' f q t win
  have := win.pos
  by_cases one : q = 1
  · exact .inl one
  have big : 2 ≤ q := by omega
  obtain ⟨test,top,clip⟩ := h.finalTest d c win big
  have sec : t = 1 → x (n - q + 1) ≠ m := by
    intro tag
    subst t
    exact (h.clippedBelow d.row c big win).2
  rcases g.windowSeven test.toTest lo hi cp top sec clip rt l r with ok|⟨end_,five,_⟩
  · exact .inr ok
  exact False.elim (exc ⟨end_,five⟩)
lemma sevenBefore (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e (i + 1) = m) : weight e i ≤ b := by
  by_contra! gt
  refine h.sevenStop d (s := weight e i) (k := 1) ⟨low,d.lt,d.below,.inl ⟨rfl,gt⟩⟩ ?_ (by omega)
  apply (twoOften (d.row.pair i)).change
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · rfl
  exact eq
lemma sevenPrev (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e (i + 1) = m) : weight e i = b :=
  h.finalLowUnique d (d.row.present i) ((threeOften d.double).present (i := 2) (by decide))
    ((h.sevenBefore d low i eq).trans_lt low) low
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sevenAfter (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e i = m) : weight e (i + 1) = z := by
  rcases h.finalLetters d (i + 1) with lt|yes|right|high
  · have top := h.finalJumpAt d lt
    have next := h.sevenPrev d low (i + 1) top
    apply False.elim
    refine h.sevenStop d (s := m) (k := 2) ⟨low,d.lt,d.below,.inr (.inl ⟨rfl,rfl⟩)⟩
      ((d.row.short i (by decide : 3 ≤ 4)).change ?_) (by omega)
    intro j hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact eq
    · exact next
    exact top
  · exact yes
  · have p := d.row.pair i
    rw [eq,right] at p
    exact False.elim (h.noMV d.toSoleHigh p)
  have := h.sevenPrev d low i high
  have := d.lt
  have := d.below
  omega
lemma sevenShortFromLow (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (i0 : weight e i = m) (i1 : weight e (i + 1) = z)
    (i2 : weight e (i + 2) = v) (i3 : weight e (i + 3) = v)
    (i4 : weight e (i + 4) = b) : False := by
  have i5 := h.finalJumpAt d (lt_of_eq_of_lt i4 low)
  refine h.sevenStop d (s := m) (k := 5) ⟨low,d.lt,d.below,.inr (.inr ⟨rfl,rfl⟩)⟩
    ((d.seen i (n := 6) (by omega)).change ?_) (fun _ => h.sevenAfter d low)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact i0
  · exact i1
  · exact i2
  · exact i3
  · exact i4
  exact i5
theorem sevenEnd (d : FinalTwo w C e B M z v m b) (lo : b < z) :
    SevenEnd w C e B M z v m b :=
  ⟨d,lo,h.sevenPrev d lo,h.sevenAfter d lo,h.sevenShortFromLow d lo⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingCycle
variable {z v m s d i n k : ℕ}
def sixWord (z v m s d i : ℕ) :=
  if i = 0 then s else
  if (i + 6 - d) % 6 = 0 then m else
  if (i + 6 - d) % 6 = 1 ∨ (i + 6 - d) % 6 = 3 then z else v
structure SixTurn (z v m s d : ℕ) : Prop where
  low : z < v
  high : v < m
  changed : s ≠ v
  offset : d = 1 ∨ (d = 2 ∧ s = z) ∨ (d = 4 ∧ s = m)
def SixRoot (d k : ℕ) := k = d ∨ k = d + 6 ∨ k = d + 12
namespace SixTurn
variable (w : SixTurn z v m s d)
include w
lemma bounds : 1 ≤ d ∧ d ≤ 4 := by
  have := w.offset
  omega
lemma repeatSix (pos : 0 < i) : sixWord z v m s d i = sixWord z v m s d (i + 6) := by
  have := w.bounds
  simp only [sixWord,ite_eq_right pos.ne',ite_eq_right (by omega : i + 6 ≠ 0)]
  rw [show i + 6 + 6 - d = i + 6 - d + 6 by omega,Nat.add_mod_right]
lemma first : sixWord z v m s d d = m ∧ sixWord z v m s d 6 = v ∧
    sixWord z v m s d 12 = v ∧ (d = 1 → sixWord z v m s d 11 = v) := by
  rcases w.offset with rfl|⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  · exact ⟨rfl,rfl,rfl,by omega⟩
  exact ⟨rfl,rfl,rfl,by omega⟩
lemma mark (pos : 0 < i) (eq : sixWord z v m s d i = m) : i % 6 = d := by
  have := w.low
  have := w.high
  have := w.bounds
  simp only [sixWord,ite_eq_right pos.ne'] at eq
  split at eq
  · omega
  split at eq
  · omega
  omega
lemma rootBefore (start : d < n) (stop : n < 18) :
    ∃ k, SixRoot d k ∧ k < n ∧ n ≤ k + 6 := by
  have := w.bounds
  unfold SixRoot
  by_cases small : n ≤ d + 6
  · exact ⟨d,by omega⟩
  by_cases mid : n ≤ d + 12
  · exact ⟨d + 6,by omega⟩
  exact ⟨d + 12,by omega⟩
lemma block (rt : SixRoot d k) :
    sixWord z v m s d k = m ∧ sixWord z v m s d (k + 1) = z ∧
    sixWord z v m s d (k + 2) = v ∧ sixWord z v m s d (k + 3) = z ∧
    sixWord z v m s d (k + 4) = v ∧ sixWord z v m s d (k + 5) = v ∧
    sixWord z v m s d (k + 6) = m := by
  rcases rt with rfl|rfl|rfl
  all_goals
    rcases w.offset with rfl|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SixTurn
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a i k m s t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sixNoLow (d : FinalTwo w C e B M z v m m)
    (p : OMA.CurlingWords.Pair (weight e) v t) (lo : t < z) : False := by
  obtain ⟨i,_,_,l,r⟩ := d.double 0
  have one := h.skipAtV d.toSoleHigh (n := 1) l r (by
    intro k lt
    rw [show k = 0 by omega,Nat.add_zero,l]
    exact d.below)
  obtain ⟨j,_,u,mid,last⟩ := (h.lowExit d.toSoleHigh p d.lt lo).1 0
  have two := h.skipAtV d.toSoleHigh u last (by
    intro k lt
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt u d.below
    exact lt_of_eq_of_lt mid (lo.trans (d.lt.trans d.below)))
  have eq : weight e (j + 1) = weight e (i + 1) := h.sameBack d.toSpaced two one (by decide) le_rfl
  have := d.lt
  omega
lemma afterVZ (d : FinalTwo w C e B M z v m m)
    (first : weight e i = v) (second : weight e (i + 1) = z) : weight e (i + 2) = v := by
  rcases h.finalLetters d (i + 2) with low|eq|eq|eq
  · exact False.elim (h.finalFour d first second (low.trans (d.lt.trans d.below)) (h.finalJumpAt d low))
  · exact False.elim (h.finalNoZZ d second eq)
  · exact eq
  have tr := d.row.triple i
  rw [first,second,eq] at tr
  exact False.elim (h.finalNoVZM d tr)
lemma afterMZVZV (d : FinalTwo w C e B M z v m m)
    (i0 : weight e i = m) (i1 : weight e (i + 1) = z) (i2 : weight e (i + 2) = v)
    (i3 : weight e (i + 3) = z) (i4 : weight e (i + 4) = v) : weight e (i + 5) = v := by
  rcases h.finalLetters d (i + 5) with low|eq|eq|eq
  · have p := d.row.pair (i + 4)
    rw [i4] at p
    exact False.elim (h.sixNoLow d p low)
  · have bad := h.ordered i 2 (by decide) (by
      intro j lo hi
      rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
      · exact i1.trans i3.symm
      · exact i2.trans i4.symm
      exact i3.trans eq.symm)
    have := d.below
    omega
  · exact eq
  exact False.elim (h.finalFour d i2 i3 (lt_of_eq_of_lt i4 d.below) eq)
lemma sixBan (d : FinalTwo w C e B M z v m m) (g : SixTurn z v m s k) :
    ¬ Often (weight e) (sixWord z v m s k) 18 := by
  intro o
  have lt := h.wordOrder o 0 6 (by decide) (by decide) (by
    intro j l _
    rw [Nat.zero_add,Nat.zero_add,Nat.add_comm 6 j]
    exact g.repeatSix l)
  change s < sixWord z v m s k 6 at lt
  rw [g.first.2.1] at lt
  obtain ⟨i,_,cp⟩ := o 0
  have last : weight e (i + 18) = sixWord z v m s k 18 := by
    rcases g.offset with rfl|⟨rfl,_⟩|⟨_,eq⟩
    · exact h.afterMZVZV d (i := i + 13) (cp 13 (by decide)) (cp 14 (by decide))
        (cp 15 (by decide)) (cp 16 (by decide)) (cp 17 (by decide))
    · exact h.afterVZ d (i := i + 16) (cp 16 (by decide)) (cp 17 (by decide))
    exact False.elim (g.high.not_ge (eq ▸ lt.le))
  have all (j : ℕ) (l : j ≤ 18) : weight e (i + j) = sixWord z v m s k j := by
    rcases l.eq_or_lt with rfl|lo
    · exact last
    exact cp j lo
  apply h.cube_free (i + 1) 6 (by decide)
  intro j lo
  rw [Nat.add_assoc i 1 j,Nat.add_assoc i (1 + j) 6,all _ (by omega),all _ (by omega)]
  exact g.repeatSix (by omega)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingCycle
variable {z v m s d n k q t : ℕ} {x : ℕ → ℕ}
namespace SixTurn
variable (w : SixTurn z v m s d) (u : Paid x n q t)
    (start : d < n) (stop : n < 18) (cp : ∀ j, j < n → x j = sixWord z v m s d j)
    (top : x (n - q) ≠ m) (clip : t = 1 → x (n - q) ≠ v)
include w u start stop cp top clip
lemma inside : 3 * q < n + 1 + t := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  by_contra! bound
  have zero := u.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,cp _ (by omega),cp _ (by omega)] at zero
  change s = sixWord z v m s d q at zero
  have atM := (cp d start).trans w.first.1
  by_cases inside : d + q < n
  · have eq := u.copies d (by omega) inside
    rw [atM,cp _ inside] at eq
    have := w.mark (by omega) eq.symm
    rw [show q = 6 by omega,w.first.2.1] at zero
    exact w.changed zero
  have short : n - q < d := by
    by_contra! high
    exact top (by rwa [show n - q = d by omega])
  rcases w.offset with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  · have lt := w.low.trans w.high
    rw [show q = 2 by omega,w.first.1] at zero
    exact lt.ne zero
  have last : x (n - q) = v := by
    rw [cp _ (by omega)]
    rcases show n - q = 2 ∨ n - q = 3 by omega with l|l
    · rw [l]
      rfl
    rw [l]
    rfl
  have tag : t ≠ 1 := fun ht => clip ht last
  have := w.mark (by omega) zero.symm
  omega
theorem windowSix (rt : SixRoot d k) (l : k < n) (r : n ≤ k + 6) :
    (n = k + 5 ∧ q = 2 ∧ t = 1) ∨ (n = 17 ∧ d = 4 ∧ q = 6 ∧ t = 1) := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  have bound := w.inside u start stop cp top clip
  by_cases six : q = 6
  · right
    have fin : n = 17 := by omega
    have tag : t = 1 := by omega
    have lt := u.partialSource tag (by omega)
    rw [show n - q + 1 = 12 by omega,show n + 1 - 3 * q = 0 by omega,
      cp 12 (by omega),w.first.2.2.1,cp 0 (by omega)] at lt
    change v < s at lt
    have neq : d ≠ 1 := by
      intro one
      apply clip tag
      rw [show n - q = 11 by omega,cp 11 (by omega),w.first.2.2.2 one]
    have := w.offset
    have := w.low
    exact ⟨fin,by omega,six,tag⟩
  left
  obtain ⟨zero,_,_,three,_,five,_⟩ := w.block rt
  have atM := (cp _ l).trans zero
  have kd : k % 6 = d := by unfold SixRoot at rt; omega
  have miss : k + 3 * q < n + 1 + t := by
    by_contra! le
    by_cases early : k + q < n
    · have eq := u.copies k le early
      rw [atM,cp _ early] at eq
      have := w.mark (by omega) eq.symm
      omega
    have eq := u.copies (k - q) (by omega) (by omega)
    rw [show k - q + q = k by omega,atM,cp _ (by omega)] at eq
    have := w.mark (by omega) eq
    omega
  have two : q = 2 := by omega
  by_cases last : n = k + 6
  · have eq := u.copies (k + 3) (by omega) (by omega)
    rw [show k + 3 + q = k + 5 by omega,cp _ (by omega),cp _ (by omega),three,five] at eq
    exact False.elim (w.low.ne eq)
  exact ⟨by omega,two,by omega⟩
end SixTurn
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a i k m n s v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem sixStop (d : FinalTwo w C e B M z v m m) (g : SixTurn z v m s k)
    (seed : Often (weight e) (sixWord z v m s k) (k + 1))
    (after : k = 4 → ∀ i, weight e i = m → weight e (i + 1) = z) : False := by
  have := g.bounds
  obtain ⟨n,x,a,lo,hi,o,c,cp,bad⟩ := h.firstChange seed (by omega) (h.sixBan d g)
  by_cases exc : n = 17 ∧ k = 4
  · obtain ⟨rfl,rfl⟩ := exc
    have left : x 16 = m := cp 16 (by decide)
    have right := after rfl (a + 16) ((c.text 16 (by decide)).trans left)
    rw [show a + 16 + 1 = a + 17 by omega,c.text _ le_rfl] at right
    exact bad right
  obtain ⟨j,rt,l,r⟩ := g.rootBefore lo hi
  apply bad
  refine h.march d c o cp l (by omega) (g.block rt) (by omega) ?_
  intro j' p s' f q t win
  have := win.pos
  by_cases one : q = 1
  · exact .inl one
  obtain ⟨test,top,clip⟩ := h.finalTest d c win (by omega)
  rcases g.windowSix test lo hi cp top clip rt l r with ok|⟨last,four,_⟩
  · exact .inr ok
  exact False.elim (exc ⟨last,four⟩)
lemma sixPrev (d : FinalTwo w C e B M z v m m) (i : ℕ)
    (eq : weight e (i + 1) = m) : weight e i = v := by
  by_contra ne
  refine h.sixStop d (s := weight e i) (k := 1) ⟨d.lt,d.below,ne,.inl rfl⟩ ?_ (by omega)
  apply (twoOften (d.row.pair i)).change
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · rfl
  exact eq
lemma sixLetters (d : FinalTwo w C e B M z v m m) (i : ℕ) :
    weight e i = z ∨ weight e i = v ∨ weight e i = m := by
  rcases h.finalLetters d i with lo|rest
  · have eq := h.sixPrev d i (h.finalJumpAt d lo)
    have := d.lt
    omega
  exact rest
lemma sixAfter (d : FinalTwo w C e B M z v m m) (i : ℕ)
    (eq : weight e i = m) : weight e (i + 1) = z := by
  rcases h.sixLetters d (i + 1) with yes|v'|m'
  · exact yes
  · have pair := d.row.pair i
    rw [eq,v'] at pair
    exact False.elim (h.noMV d.toSoleHigh pair)
  exact False.elim (d.below.ne ((h.sixPrev d i m').symm.trans eq))
lemma sixTwo (d : FinalTwo w C e B M z v m m) (i : ℕ)
    (l : weight e i = z) (mid : weight e (i + 1) = v)
    (last : weight e (i + 2) = m) : False := by
  refine h.sixStop d (s := z) (k := 2) ⟨d.lt,d.below,d.lt.ne,.inr (.inl ⟨rfl,rfl⟩)⟩
    ((d.row.short i (by decide : 3 ≤ 4)).change ?_) (by omega)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
  · exact l
  · exact mid
  exact last
lemma sixFour (d : FinalTwo w C e B M z v m m) (i : ℕ)
    (i0 : weight e i = m) (i1 : weight e (i + 1) = z) (i2 : weight e (i + 2) = v)
    (i3 : weight e (i + 3) = v) (i4 : weight e (i + 4) = m) : False := by
  refine h.sixStop d (s := m) (k := 4) ⟨d.lt,d.below,d.below.ne',.inr (.inr ⟨rfl,rfl⟩)⟩
    ((d.seen i (n := 5) (by omega)).change ?_) (fun _ => h.sixAfter d)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact i0
  · exact i1
  · exact i2
  · exact i3
  exact i4
end Stream
end OMA.CurlingProof.Isolated

/- The six-trip case -/

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {i m v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sixPrior (d : FinalTwo w C e B M z v m m) (l : weight e (i + 1) = v) :
    weight e i = z ∨ weight e i = v := by
  rcases h.sixLetters d i with eq|eq|eq
  · exact .inl eq
  · exact .inr eq
  exact False.elim (d.lt.ne' (l.symm.trans (h.sixAfter d i eq)))
lemma sixBefore (d : FinalTwo w C e B M z v m m) (pos : 0 < i)
    (l : weight e (i + 1) = z) (r : weight e (i + 2) = v)
    (l' : weight e (i + 3) = z) (r' : weight e (i + 4) = v) : weight e i = m := by
  rcases h.sixLetters d i with eq|eq|eq
  · exact False.elim (h.finalNoZZ d eq l)
  · have bad := h.ordered (i - 1) 2 (by decide) (by
      intro j lo hi
      rw [show i - 1 + 2 = i + 1 by omega]
      rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
      · rw [show i - 1 + 1 = i by omega]
        exact eq.trans r.symm
      · rw [show i - 1 + 2 = i + 1 by omega]
        exact l.trans l'.symm
      rw [show i - 1 + 3 = i + 2 by omega]
      exact r.trans r'.symm)
    rw [show i - 1 + 2 = i + 1 by omega,l] at bad
    have := h.sixLetters d (i - 1)
    have := d.lt
    have := d.below
    omega
  exact eq
theorem sixBack (d : FinalTwo w C e B M z v m m) (pos : 0 < i) (end_ : weight e (i + 6) = m) :
    weight e i = m ∧ ∀ r, r < 6 → weight e (i + r) =
      if r = 0 then m else if r = 1 ∨ r = 3 then z else v := by
  have five := h.sixPrev d (i + 5) end_
  have four := (h.sixPrior d (i := i + 4) five).resolve_left (fun l => h.sixTwo d (i + 4) l five end_)
  have three : weight e (i + 3) = z := by
    rcases h.sixPrior d (i := i + 3) four with yes|no
    · exact yes
    have bad := h.ordered (i + 3) 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact four.trans five.symm)
    exact (bad.ne (no.trans four.symm)).elim
  have two : weight e (i + 2) = v := by
    rcases h.sixLetters d (i + 2) with l|yes|r
    · exact False.elim (h.finalNoZZ d l three)
    · exact yes
    exact False.elim (h.sixFour d (i + 2) r three four five end_)
  have one : weight e (i + 1) = z := by
    rcases h.sixPrior d (i := i + 1) two with yes|no
    · exact yes
    have tr := d.row.triple (i + 1)
    change OMA.CurlingWords.Triple _ (weight e (i + 1)) (weight e (i + 2)) (weight e (i + 3)) at tr
    rw [no,two,three] at tr
    exact False.elim (h.noSVZ d.toSoleHigh tr d.lt)
  have zero := h.sixBefore d pos one two three four
  refine ⟨zero,?_⟩
  intro r lt
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact zero
  · exact one
  · exact two
  · exact three
  · exact four
  exact five
theorem noSix (d : FinalTwo w C e B M z v m m) : False := by
  obtain ⟨j,late,top⟩ := d.row.maximum 19
  let i := j - 18
  have pos : 0 < i := by unfold i; omega
  have last : weight e (i + 12 + 6) = m := by rwa [show i + 12 + 6 = j by unfold i; omega]
  obtain ⟨m2,third⟩ := h.sixBack d (i := i + 12) (by omega) last
  obtain ⟨m1,second⟩ := h.sixBack d (i := i + 6) (by omega) m2
  obtain ⟨_,first⟩ := h.sixBack d pos m1
  apply h.cube_free i 6 (by decide)
  intro r l
  by_cases small : r < 6
  · rw [show i + r + 6 = i + 6 + r by omega]
    exact (first r small).trans (second r small).symm
  rw [show i + r + 6 = i + 12 + (r - 6) by omega,show i + r = i + 6 + (r - 6) by omega]
  exact (second (r - 6) (by omega)).trans (third (r - 6) (by omega)).symm
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q 1 δ)
include h
lemma gate_test (lo : 3 ≤ t) (hi : t ≤ 6)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (pre : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q 1)
    (b : Bid w A e (spanLabel e) z a t i l p s f B q r) :
    q = 1 ∨ t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have := b.positive
  by_cases small : q = 1
  · exact Or.inl small
  right
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,pre q (by omega) (by omega)] at eq
    split at eq
    · exact top eq
    exact one eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have maxi : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.peak_count cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])
theorem gate_bid (live : Often (spanLabel e) z 7)
    (cheap : ∀ j, 3 ≤ j → j < 7 → Cheapest (spanLabel e) price z j)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (win : z 1 = Q 1) (next : z 2 = Q (cap w C S)) :
    ∃ a i l p s f, z 4 = Q (cap w C S) ∧ z 5 = Q 1 ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  have pre : ∀ j, 0 < j → j < 6 → z j = if j%2 = 0 then Q (cap w C S) else Q 1 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro pos hi
      by_cases first : j = 1
      · subst j
        exact win
      by_cases second : j = 2
      · subst j
        exact next
      have old : ∀ k, 0 < k → k < j → z k = if k%2 = 0 then Q (cap w C S) else Q 1 :=
        fun k gt lt => ih k lt gt (by omega)
      have v : Routine w A e price z B j := by
        refine ⟨live.shortenWord (by omega),cheap _ (by omega) (by omega),?_⟩
        intro a i l p s f q r b
        exact (h.gate_test (by omega) (by omega) one top old b).resolve_right (by omega)
      rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl|rfl|rfl
      · exact h.takeW (t := 1) v win next
      · exact h.takeN (t := 2) next (old 3 (by omega) (by omega)) h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q 1 := pre 5 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live win next (pre 3 (by omega) (by omega)) four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,cheap 6 (by omega) (by omega),?_⟩
  intro a i l p s f q r b
  rcases h.gate_test (by omega) le_rfl one top pre b with eq|⟨_,rfl,rfl⟩
  · exact eq
  exact (bad ⟨a,i,l,p,s,f,four,five,b⟩).elim
end Duet
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
theorem no_gate (p₀ : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z n) (fit : t+2 < n)
    (prev : z t = spanLabel e j) (self : counts w C e j = 0)
    (win : z (t+1) = Q 1) (peak : z (t+2) = Q (cap w C S)) : False := by
  obtain ⟨δ,d⟩ := h.duet
  have seed := live.shift (i := t) (k := 3) (by omega)
  obtain ⟨x,v,old,least⟩ := seed.walk h.finite price (k := 7) (by omega)
  have head : x 0 = spanLabel e j := (old 0 (by omega)).trans prev
  have one : x 0 ≠ Q 1 := fun eq => by
    have := h.winner (head.symm.trans eq)
    omega
  have top : x 0 ≠ Q (cap w C S) := fun eq => by
    have := h.peak_count (head.symm.trans eq)
    have := h.cap_two
    omega
  obtain ⟨a,i,l,p,s,f,four,five,u⟩ := d.gate_bid v least one top
    ((old 1 (by omega)).trans win) ((old 2 (by omega)).trans peak)
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,four] at up
  have last := h.escape (t := 4) p₀ mid v four five (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  have pay : Payment w A C e 0 (cap w C S) 0 s :=
    ⟨a,a+4,a+6,(h.count_unique ((u.agree 0 (by omega)).trans head)).trans self,
      h.peak_count ((u.agree 4 (by omega)).trans four),last,split,cp⟩
  have := h.cap_two
  have := h.self_clip pay (by omega)
  omega
end Bank
end OMA.CurlingProof.Alternating
