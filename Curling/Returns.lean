module

public import Curling.Protocol

@[expose] public section

/-!
# An isolated station and its return record

A single isolated end lets us slide the cut onto a two. The resulting constraint is stronger than the absence of three identical return blocks.

Proof credit: @Qwert-ly.
-/

/- An isolated marker and the sequence of return lengths -/

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d t B M L j : ℤ}
structure Layout (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop where
  actual : Actual w B M
  best : StrongPair w A C
  ab : LiveRow w A C R
  ba : LiveRow w C A S
  alone : ¬ S.repeats
  start : 4 * B ≤ L
  live : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w
theorem setup (v : Actual w B M) (g : StrongPair w A C)
    (p : LiveRow w A C R) (q : LiveRow w C A S) (alone : ¬ S.repeats) :
    ∃ L, Layout w A C R S B M L := by
  obtain ⟨l,late⟩ := v.recurrent_tail B
  exact ⟨max (4 * B) l,v,g,p,q,alone,le_max_left _ _,
    fun t h => late t ((le_max_right _ _).trans h)⟩
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma liveAC (u : UntilEnd w A C a b) (l : L ≤ a) : LiveSpan w A C a b :=
  ⟨u,h.live b (l.trans u.later.le) _
    (u.short h.actual.toHistory h.best.toEndPair h.best.oftenA).le⟩
lemma liveCA (u : UntilEnd w C A a b) (l : L ≤ a) : LiveSpan w C A a b :=
  ⟨u,h.live b (l.trans u.later.le) _
    (u.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC).le⟩
lemma fixed (u : UntilEnd w C A a b) (l : L ≤ a) : b - a = S.span := by
  have e := h.liveCA u l
  have le := h.ba.max e
  have copy := h.best.toBestPair.flip.chain e h.ba.line le
  have hit := (u.transfer h.best.toEndPair.flip copy).fromA
  have lit := h.ba.hit.mpr hit
  by_contra ne
  apply h.alone
  have := u.later
  unfold Row.span at le ne
  refine ⟨S.c - (b - a),by omega,by omega,?_⟩
  rw [h.ba.word]
  exact lit
lemma firstA (e : C.ends w a) (l : L ≤ a) : UntilEnd w C A a (a + S.span) := by
  obtain ⟨b,f⟩ := h.best.oftenA.next a
  have u : UntilEnd w C A a b := ⟨f,e⟩
  have := h.fixed u l
  rwa [show a + S.span = b by omega]
lemma firstText (e : C.ends w a) (f : C.ends w c) (l : L ≤ a) (r : L ≤ c) :
    Block w w a c S.span := by
  have u := h.liveCA (h.firstA e l) l
  have v := h.liveCA (h.firstA f r) r
  have copy := h.best.toBestPair.flip.chain u v (by omega)
  have := h.best.right.pos
  intro i lo hi
  rw [show a + i = a + S.span + (i - S.span) by omega,
    show c + i = c + S.span + (i - S.span) by omega]
  exact copy _ (by omega) (by omega)
lemma rest (u : ReturnTo w C a b) (l : L ≤ a) :
    UntilEnd w A C (a + S.span) b := by
  have f := h.firstA u.start l
  have g := h.firstA u.hit (l.trans u.later.le)
  have lt := u.later
  have mid := f.later
  have short : a + S.span < b := by
    rcases lt_trichotomy (a + S.span) b with ok|eq|bad
    · exact ok
    · have := h.best.apart _ _ f.hit u.hit
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := (f.toNextEnd.middle lt.le bad).unique g.toNextEnd
    omega
  exact ⟨u.toNextEnd.middle mid.le short,f.hit⟩
lemma bounds (u : ReturnTo w C a b) (l : L ≤ a) :
    A.len + C.len ≤ b - a ∧ b - a ≤ R.span + S.span ∧ b - a < 2 * B := by
  have p := h.firstA u.start l
  have q := h.rest u l
  have := p.room h.best.toEndPair.flip
  have := q.room h.best.toEndPair
  have := h.ab.max (h.liveAC q (l.trans p.later.le))
  have := p.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := q.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := h.best.right.pos
  have := h.best.left.pos
  omega
lemma terminal (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (le : b - a ≤ d - c) :
    Tail w w b d (b - (a + S.span) + A.len) := by
  have x := h.liveAC (h.rest u l) (l.trans (h.firstA u.start l).later.le)
  have y := h.liveAC (h.rest v r) (r.trans (h.firstA v.start r).later.le)
  exact h.best.toBestPair.chain x y (by omega)
theorem same (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) : SameReturn w a b c d ↔ b - a = d - c := by
  refine ⟨fun e => e.1,fun eq => ⟨eq,?_⟩⟩
  have e := h.terminal u v l r eq.le
  have := h.best.left.pos
  intro i lo hi
  by_cases short : i < S.span
  · exact h.firstText u.start v.start l r _ lo short
  rw [show a + i = b + (a + i - b) by omega,show c + i = d + (a + i - b) by omega]
  exact e _ (by omega) (by omega)
lemma fork (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (ne : b - a ≠ d - c) :
    ∃ j, S.span ≤ j ∧ (ForkAt w C a b c d j ∨ ForkAt w C c d a b j) := by
  obtain ⟨j,e⟩ := h.actual.fork h.best.right u v (h.start.trans l) (h.start.trans r)
    (fun eq => ne eq.1)
  refine ⟨j,?_,e⟩
  by_contra! bad
  have f := h.firstText u.start v.start l r
  rcases e with x|x
  · have := f _ x.nn bad
    rw [x.high,x.low] at this
    omega
  have := f _ x.nn bad
  rw [x.high,x.low] at this
  omega
def cut (S : Row) (a : ℤ) := a + S.span - 1
lemma two (e : C.ends w a) (l : L ≤ a) : w (cut S a) = 2 :=
  (h.firstA e l).hit.low h.best.left
lemma nested (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (le : b - a ≤ d - c) :
    Tail w w (cut S b) (cut S d) (b - a) := by
  have t := h.terminal u v l r le
  have e := h.firstText u.hit v.hit (l.trans u.later.le) (r.trans v.later.le)
  have := h.best.left.pos
  intro i lo hi
  unfold cut
  rw [show b + S.span - 1 + i = b + (S.span - 1 + i) by omega,
    show d + S.span - 1 + i = d + (S.span - 1 + i) by omega]
  by_cases positive : 0 ≤ S.span - 1 + i
  · exact e _ positive (by omega)
  exact t _ (by omega) (by omega)
end Layout
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d B M L : ℤ}
variable {e : ℕ → ℤ} {i j n p : ℕ}
def weight (e : ℕ → ℤ) (i : ℕ) := (e (i + 1) - e i).toNat
structure Stream (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop where
  layout : Layout w A C R S B M L
  late : ∀ i, L ≤ e i
  step : ∀ i, ReturnTo w C (e i) (e (i + 1))
theorem Layout.stream (h : Layout w A C R S B M L) :
    ∃ e, Stream w A C R S B M L e := by
  classical
  have r := h.best.oftenC
  obtain ⟨a,lo,hit⟩ := r L
  choose f hf using fun t => r.next t
  let e : ℕ → ℤ := Nat.rec a (fun _ t => f t)
  have next (i : ℕ) : NextEnd w C (e i) (e (i + 1)) := hf (e i)
  refine ⟨e,h,?_,?_⟩
  · intro i
    induction i with
    | zero => exact lo
    | succ i ih => exact ih.trans (next i).later.le
  intro i
  refine ⟨next i,?_⟩
  cases i with
  | zero => exact hit
  | succ i => exact (next i).hit
namespace Stream
open Layout
variable (h : Stream w A C R S B M L e)
include h
lemma inc : StrictMono e := strictMono_nat_of_lt_succ fun i => (h.step i).later
lemma val (i : ℕ) : (weight e i : ℤ) = e (i + 1) - e i :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (h.step i).later.le)
lemma positive (i : ℕ) : 0 < weight e i := by
  have := h.val i
  have := (h.step i).later
  omega
lemma small (i : ℕ) : (weight e i : ℤ) < 2 * B := by
  rw [h.val]
  exact (h.layout.bounds (h.step i) (h.late i)).2.2
lemma literal (i j : ℕ) :
    SameReturn w (e i) (e (i + 1)) (e j) (e (j + 1)) ↔ weight e i = weight e j := by
  rw [h.layout.same (h.step i) (h.step j) (h.late i) (h.late j)]
  have := h.val i
  have := h.val j
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d j t B M L : ℤ}
variable {e : ℕ → ℤ} {i k : ℕ}
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma lastA (x : ReturnTo w C a b) (l : L ≤ a) :
    ∃ t, a + S.span ≤ t ∧ t < b ∧ A.ends w t ∧
      ∀ u, t < u → A.ends w u → b ≤ u := by
  classical
  have v := h.rest x l
  have ex : ∃ n : ℕ, a + S.span ≤ b - n ∧ b - n < b ∧ A.ends w (b - n) := by
    have := v.later
    refine ⟨(b - (a + S.span)).toNat,by omega,by omega,?_⟩
    rw [show b - ↑(b - (a + S.span)).toNat = a + S.span by omega]
    exact v.fromA
  obtain ⟨lo,hi,hit⟩ := Nat.find_spec ex
  refine ⟨_,lo,hi,hit,?_⟩
  intro u lu atU
  by_contra! bad
  have := Nat.find_min' ex (m := (b - u).toNat)
    ⟨by omega,by omega,by rwa [show b - ↑(b - u).toNat = u by omega]⟩
  omega
theorem split (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (eq : Block w w a c j) :
    ∃ u, c + j < u ∧ u ≤ d - C.len ∧ A.ends w u := by
  obtain ⟨t,lo,hi,hit,last⟩ := h.lastA x l
  have cp := h.terminal x y l r lt.le
  have new := hit.copy cp (by omega) hi.le
  have := h.best.apart _ _ new y.hit
  have := h.best.left.pos
  have span := (h.firstA x.start l).room h.best.toEndPair.flip
  have len : d - (b - t) ≤ d - C.len := by omega
  refine ⟨_,?_,len,new⟩
  by_contra! bad
  have back := new.copy eq.tail.flip (by omega) bad
  have := last _ (by omega) back
  have := h.best.right.pos
  by_cases large : b ≤ a + j
  · have full : Block w w a c (b - a) := fun i il ir => eq i il (by omega)
    exact lt.ne (x.prefix_free y h.best.right lt.le full)
  omega
lemma different (v : ForkAt w C a b c d j) (l : L ≤ a) (r : L ≤ c) :
    b - a ≠ d - c := by
  intro eq
  have cp := ((h.same v.left v.right l r).mpr eq).2
  have := v.bound
  have lit := cp j v.nn (by omega)
  rw [v.high,v.low] at lit
  omega
theorem clippedHigher (v : ForkAt w C a b c d j) (l : L ≤ a) (r : L ≤ c)
    (clip : d < c + j + C.len) : d - c < b - a := by
  rcases lt_or_gt_of_ne (h.different v l r) with short|long
  · obtain ⟨_,lt,le,_⟩ := h.split v.left v.right l r short v.common
    omega
  exact long
end Layout
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clippedHigher (v : ForkAt w C (e i) (e (i + 1)) (e k) (e (k + 1)) j)
    (clip : e (k + 1) < e k + j + C.len) : weight e k < weight e i := by
  have := h.layout.clippedHigher v (h.late i) (h.late k) clip
  have := h.val k
  have := h.val i
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j N : ℤ}
lemma flipStrong (g : StrongPair w A C) : StrongPair w C A := by
  refine ⟨g.toBestPair.flip,?_⟩
  intro D E s
  have := g.late D E s
  omega
def piece (A : Marker) (a c : ℤ) : Marker := ⟨c,c-a+A.len⟩
lemma tail_recur (live : D.recurs w) (same : E.ends w D.stop) (le : E.len ≤ D.len) :
    E.recurs w := by
  intro n
  obtain ⟨u,h,g⟩ := live n
  exact ⟨u,h,same.transfer g le⟩
lemma span_inside (h : LiveSpan w A C a c) (lo : a ≤ b) (hi : b < c)
    (e : A.ends w b) : LiveSpan w A C b c :=
  ⟨⟨h.1.middle lo hi,e⟩,
    tail_recur h.2 ((piece A b c).here w) (show c-b+A.len ≤ c-a+A.len by omega)⟩
structure LateWord (w : Line) (D : Marker) : Prop where
  live : D.recurs w
  pos : 0 < D.len
  low : w (D.stop-1) = 2
  hard : EventuallyHard w D
lemma late_of_hard (h : HardEnd w D) (r : D.recurs w) : LateWord w D :=
  ⟨r,h.pos,h.low,0,fun t _ e => h.hard t e⟩
lemma late_piece (g : EndPair w A C) (u : LiveSpan w A C a c) :
    LateWord w (piece A a c) :=
  late_of_hard ((u.1.clean g).hardEnd g.right) u.2
theorem meet (g : StrongPair w A C) (h : LateWord w D) (k : LateWord w E)
    (big : A.len+C.len < D.len+E.len) (N : ℤ) :
    ∃ x y, N ≤ x ∧ N ≤ y ∧ D.ends w x ∧ E.ends w y ∧ y-E.len < x ∧ x-D.len < y := by
  by_contra no
  refine (not_le_of_gt big) (g.late D E
    ⟨h.live,k.live,h.pos,k.pos,h.low,k.low,h.hard,k.hard,N,?_⟩)
  intro x y lx ly r s
  by_contra! bad
  exact no ⟨x,y,lx,ly,r,s,by omega,by omega⟩
lemma late_clean (h : HardEnd w A) (live : D.recurs w) (le : A.len ≤ D.len)
    (final_ : A.ends w D.stop) (N : ℤ)
    (fits : ∀ t u, N ≤ t → D.ends w t → A.ends w u → u < t → u ≤ t-D.len) :
    LateWord w D := by
  refine ⟨live,h.pos.trans_le le,final_.low h,N,?_⟩
  intro t hi e d sq
  have atT := final_.transfer e le
  obtain ⟨_,prior⟩ := atT.square h sq
  have := sq.1
  have := fits t _ hi e prior (by omega)
  omega
def Head (w : Line) (A C : Marker) (b : ℤ) : Prop :=
  ∃ u, C.ends w u ∧ NextEnd w A u b
lemma piece_head (g : EndPair w A C) (s : UntilEnd w C A a c)
    (h : (piece C a c).ends w t) : Head w A C t := by
  have next := s.transfer g.flip h
  exact ⟨_,next.fromA,next.toNextEnd⟩
structure Slice (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  span : LiveSpan w A C a c
  next : NextEnd w A a b
  internal : b < c
def fragment (a c : ℤ) : Marker := ⟨c,c-a⟩
lemma Slice.room (h : Slice w A C a b c) (g : EndPair w A C) :
    a+A.len ≤ b ∧ b+C.len ≤ c := by
  have l := g.left.distance h.span.1.fromA h.next.hit h.next.later
  have r := g.apart b c h.next.hit h.span.1.hit
  have := h.internal
  have := g.left.pos
  omega
lemma Slice.live (h : Slice w A C a b c) (g : EndPair w A C) :
    (fragment a c).recurs w :=
  tail_recur h.span.2 ((fragment a c).here w)
    (show c-a ≤ c-a+A.len by have := g.left.pos; omega)
lemma Slice.copy (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) : UntilEnd w A C (x-(c-b)) x := by
  have room := (h.room g).1
  have later := h.next.later
  have sub : UntilEnd w A C b c :=
    ⟨h.span.1.middle later.le h.internal,h.next.hit⟩
  exact sub.transfer g (Tail.sub r (show c-b+A.len ≤ c-a by omega))
lemma Slice.source (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) (hit : C.ends w u) (hi : u < x) :
    u-C.len < x-(c-a) := by
  by_contra! le
  have := g.right.pos
  change Tail w w c x (c-a) at r
  have moved := hit.copy (Tail.flip r) le hi.le
  have := h.span.1.first _ (by omega) moved
  omega
lemma Slice.crossing (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) (hit : C.ends w u)
    (lo : x-(c-a) < u) (hi : u < x) : Head w A C (x-(c-b)) := by
  have block := h.copy g r
  have duration := block.later
  have before := h.source g r hit hi
  have room := (h.room g).1
  have pa := g.left.pos
  have sep := g.apart _ _ block.fromA hit
  refine ⟨u,hit,by omega,block.fromA,?_⟩
  intro i left atI
  by_contra! bad
  have := g.apart _ _ atI hit
  have := g.right.pos
  change Tail w w c x (c-a) at r
  have moved := atI.copy (Tail.flip r) (by omega) (by omega)
  have := h.next.first _ (by omega) moved
  omega
structure Inside (w : Line) (A C : Marker) (d x : ℤ) : Prop where
  last : C.ends w x
  earlier : ∃ y, x-d < y ∧ y < x ∧ A.ends w y
  noC : ∀ u, C.ends w u → u < x → u ≤ x-d
  noHead : ∀ y, Head w A C y → y ≤ x → y ≤ x-d
theorem Slice.inside (h : Slice w A C a b c) (g : BestPair w A C)
    (v : Actual w B M)
    (live : ∀ n, n ≤ B → (Marker.mk x n).recurs w)
    (r : (fragment a c).ends w x) (none : ¬ Head w A C (x-(c-b))) :
    Inside w A C (c-a) x := by
  have atB := h.copy g.toEndPair r
  have later := h.next.later
  have early := h.internal
  have pc := g.right.pos
  have pa := g.left.pos
  have prior (u : ℤ) (e : C.ends w u) (lt : u < x) : u ≤ x-(c-a) :=
    le_of_not_gt fun gt => none (h.crossing g.toEndPair r e gt lt)
  refine ⟨atB.hit,⟨x-(c-b),by omega,by omega,atB.fromA⟩,prior,?_⟩
  intro y firstA le
  obtain ⟨u,atU,f⟩ := firstA
  have := g.apart y x f.hit atB.hit
  have fy := f.later
  have before := prior u atU (by omega)
  by_contra! bad
  have next : UntilEnd w A C y x :=
    ⟨⟨by omega,atB.hit,fun j lo e => le_of_not_gt (fun gt => by
      have := prior j e gt
      omega)⟩,f.hit⟩
  have span : LiveSpan w A C y x :=
    ⟨next,live _ (next.short v.toHistory g.toEndPair g.oftenA).le⟩
  have moved := next.transfer g.toEndPair (g.chain span h.span (by omega))
  have lim := h.next.first _ (by omega) moved.fromA
  have right := f.first _ (by omega) atB.fromA
  exact none (by rw [show x-(c-b) = y by omega]; exact ⟨u,atU,f⟩)
lemma Inside.align (h : Inside w A C d x) (g : EndPair w A C)
    (s : UntilEnd w C A a c) (r : (piece C a c).ends w y)
    (left : y-(piece C a c).len < x) (right : x-d < y) :
    y-(c-a) = x := by
  have u := s.transfer g.flip r
  have up : x < y := by
    by_contra! bad
    exact (not_le_of_gt right) (h.noHead _ (piece_head g s r) bad)
  change y-(c-a+C.len) < x at left
  rcases lt_trichotomy (y-(c-a)) x with lo|eq|hi
  · have small := h.noC _ u.fromA lo
    obtain ⟨v,before,early,hit⟩ := h.earlier
    have := u.first _ (by omega) hit
    omega
  · exact eq
  · have := g.right.distance h.last u.fromA hi
    omega
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.F3Trace
structure Trace (w : Line) (A : Marker) (e : ℕ → ℤ) : Prop where
  step : ∀ i, ReturnTo w A (e i) (e (i+1))
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {n q r t : ℕ}
  {j p s f B : ℤ}
lemma Trace.strict (h : Trace w A e) : StrictMono e :=
  strictMono_nat_of_lt_succ (fun i => (h.step i).later)
lemma Trace.cover (h : Trace w A e) {x : ℤ} (atX : A.ends w x)
    (lo : e 0 ≤ x) (hi : x ≤ e n) : ∃ i ≤ n, e i = x := by
  induction n with
  | zero => exact ⟨0, le_rfl, le_antisymm lo hi⟩
  | succ n ih =>
    rcases le_or_gt x (e n) with le | lt
    · obtain ⟨i, l, v⟩ := ih le
      exact ⟨i, by omega, v⟩
    exact ⟨n+1, le_rfl, le_antisymm ((h.step n).first x lt atX) hi⟩
structure Window (w : Line) (A : Marker) (e : ℕ → ℤ) (n : ℕ)
    (j p s f B : ℤ) (q r : ℕ) : Prop where
  trace : Trace w A e
  hard : HardEnd w A
  pay : ReturnPayment w A (e n) (e (n+1)) j p s f B
  late : e 0 < e n+s-3*p
  pos : 0 < q
  le : q ≤ n
  back : e (n-q) = e n-p
  next : f = e (n-q+1)
  clip : (r = 0 ∧ e n-p+s+A.len ≤ f) ∨ (r = 1 ∧ f < e n-p+s+A.len)
lemma Trace.window (h : Trace w A e) (g : HardEnd w A)
    (v : ReturnPayment w A (e n) (e (n+1)) j p s f B)
    (late : e 0 < e n+s-3*p) :
    ∃ q r, Window w A e n j p s f B q r := by
  have := v.inside
  have := v.fork.nn
  obtain ⟨i, il, hi⟩ := h.cover (n := n) v.copied.start (by omega) (by omega)
  have ine : i ≠ n := by
    intro eq
    rw [eq] at hi
    omega
  have after := (h.step i).toNextEnd
  rw [hi] at after
  have en : f = e (i+1) := v.copied.toNextEnd.unique after
  have ix : n-(n-i) = i := by omega
  rcases le_or_gt (e n-p+s+A.len) f with lo | lt
  · exact ⟨n-i, 0, h, g, v, late, by omega, by omega, by rwa [ix],
      by rwa [ix], Or.inl ⟨rfl, lo⟩⟩
  exact ⟨n-i, 1, h, g, v, late, by omega, by omega, by rwa [ix],
    by rwa [ix], Or.inr ⟨rfl, lt⟩⟩
namespace Window
variable (v : Window w A e n j p s f B q r)
include v
lemma small : r ≤ 1 := by
  rcases v.clip with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
lemma rewindStep {i : ℕ} (lt : i < n) (room : e n+s-2*p+A.len ≤ e i) :
    ReturnTo w A (e i-p) (e (i+1)-p) := by
  have il := v.trace.strict (show i < i+1 by omega)
  have ir := v.trace.strict.monotone (show i+1 ≤ n by omega)
  have cp := v.pay.copy
  have move (x : ℤ) (hit : A.ends w x) (lo : e i ≤ x) (hi : x ≤ e n) :
      A.ends w (x-p) := by
    have tr := hit.copy cp.flip (by omega) hi
    rwa [show e n-p-(e n-x) = x-p by omega] at tr
  refine ⟨⟨by omega, move _ (v.trace.step i).hit (by omega) ir, ?_⟩,
    move _ (v.trace.step i).start le_rfl (by omega)⟩
  intro x lo hit
  by_contra! hi
  have tr := hit.copy cp (by omega) (by omega)
  have := (v.trace.step i).first _ (by omega) tr
  omega
lemma rewind {i : ℕ} (hi : i ≤ n) (room : e n+s-2*p+A.len ≤ e i) :
    q ≤ i ∧ e (i-q) = e i-p := by
  have aux (d : ℕ) : ∀ b, n-b = d → b ≤ n → e n+s-2*p+A.len ≤ e b →
      q ≤ b ∧ e (b-q) = e b-p := by
    induction d with
    | zero =>
      intro b diff le _
      rw [show b = n by omega]
      exact ⟨v.le, v.back⟩
    | succ d ih =>
      intro b diff le rb
      have up := v.trace.strict (show b < b+1 by omega)
      obtain ⟨ql, eq⟩ := ih (b+1) (by omega) (by omega) (by omega)
      have ret := v.rewindStep (i := b) (by omega) rb
      have := v.late
      have := v.hard.pos
      have := v.pay.period v.hard
      obtain ⟨k, _, ek⟩ := v.trace.cover (n := b) ret.start (by omega) (by omega)
      have nx := (v.trace.step k).toNextEnd
      rw [ek] at nx
      have ind := v.trace.strict.injective (nx.unique ret.toNextEnd |>.trans eq.symm)
      have sub : b-q = k := by omega
      exact ⟨by omega, by rwa [sub]⟩
  exact aux _ i rfl hi room
lemma firstRoom : e n-p+s+A.len ≤ e (n-q+1+r) := by
  have en := v.next
  rcases v.clip with ⟨rfl, lo⟩ | ⟨rfl, _⟩
  · rw [Nat.add_zero, ← en]
    exact lo
  have := (v.trace.step (n-q+1)).span v.hard
  have := v.pay.fork.before
  omega
lemma room {i : ℕ} (lo : n+1+r ≤ i+2*q) : e n+s-2*p+A.len ≤ e i := by
  have ql := v.le
  by_cases big : n < i+q
  · have := v.trace.strict.monotone (show n-q+1 ≤ i by omega)
    have := v.pay.fork.before
    have := v.pay.period v.hard
    have := v.next
    omega
  have := v.trace.strict.monotone (show n-q+1+r ≤ i+q by omega)
  have := v.firstRoom
  have := v.pay.period v.hard
  have := v.hard.pos
  obtain ⟨_, eq⟩ := v.rewind (i := i+q) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at eq
  omega
lemma fits : 3*q ≤ n+r := by
  by_contra! bad
  have := v.small
  have lo := v.room (i := q) (by omega)
  have eq := (v.rewind v.le lo).2
  rw [Nat.sub_self] at eq
  have := v.late
  have := v.hard.pos
  omega
lemma matched {i : ℕ} (lo : n+1+r ≤ i+3*q) (hi : i+q < n) :
    SameReturn w (e i) (e (i+1)) (e (i+q)) (e (i+q+1)) := by
  have rl := v.room (i := i+q) (by omega)
  have rr := v.room (i := i+q+1) (by omega)
  have l := (v.rewind (by omega) rl).2
  have u := (v.rewind (by omega) rr).2
  rw [Nat.add_sub_cancel] at l
  rw [show i+q+1-q = i+1 by omega] at u
  have := v.trace.strict.monotone (show i+q+1 ≤ n by omega)
  have := v.hard.pos
  refine ⟨by omega, ?_⟩
  intro a al au
  have copy := v.pay.copy (e (i+q)-e n+a) (by omega) (by omega)
  rw [show e n-p+(e (i+q)-e n+a) = e i+a by omega,
    show e n+(e (i+q)-e n+a) = e (i+q)+a by omega] at copy
  exact copy
end Window
end OMA.CurlingProof.F3Trace

namespace OMA.CurlingProof.F3Trace
structure Restored (w : Line) (a b d : ℤ) : Prop where
  pos : 0 < d
  copy : Tail w w a b d
  low : w (b-d) = 2
  maximal : ∀ k, d < k → Tail w w a b k → w (b-k) ≠ 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {n q r : ℕ}
  {j p s f B M a b d t x y k : ℤ}
lemma Restored.left (h : Restored w a b d) : w (a-d) = 2 := by
  rw [sub_eq_add_neg, h.copy _ le_rfl (by have := h.pos; omega), ← sub_eq_add_neg]
  exact h.low
lemma Restored.le (h : Restored w a b d) (cp : Tail w w a b k) (lo : w (b-k) = 2) :
    k ≤ d := le_of_not_gt fun lt => h.maximal _ lt cp lo
lemma Restored.unique (h : Restored w a b d) (v : Restored w a b k) : d = k :=
  le_antisymm (v.le h.copy h.low) (h.le v.copy v.low)
lemma restoreBefore (act : Actual w B M) (good : B ≤ t)
    (cp : CuAt w (t+3*p) p) (low : w (t+2*p) = 2)
    (early : t < a) (late : b ≤ t+3*p)
    (step : b = a+p ∨ b = a+2*p) : Restored w a b (a-t) := by
  have pp := cp.1
  have inside (i : ℤ) (l : t ≤ i) (h : i < t+2*p) : w i = w (i+p) :=
    cp.2 _ (by omega) (by omega)
  have turn (i : ℤ) (l : t ≤ i) (h : i < t+p) : w i = w (i+2*p) := by
    rw [inside i l (by omega), inside (i+p) (by omega) (by omega)]
    congr 1
    omega
  have first : w (t+p) = 2 := by
    rw [inside (t+p) (by omega) (by omega), show t+p+p = t+2*p by omega, low]
  have root : w t = 2 := (inside t le_rfl (by omega)).trans first
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i il ih
    rcases step with eq | eq
    · rw [show b+i = a+i+p by omega]
      exact inside _ (by omega) (by omega)
    rw [show b+i = a+i+2*p by omega]
    exact turn _ (by omega) (by omega)
  · rcases step with eq | eq
    · rwa [show b-(a-t) = t+p by omega]
    rwa [show b-(a-t) = t+2*p by omega]
  intro m longer more earlier
  let u := max (a-m) (t-p)
  have ue : u = max (a-m) (t-p) := rfl
  have ul : t-p ≤ u := by omega
  have uh : u < t := by omega
  have added (i : ℤ) (l : u ≤ i) (h : i < t) : w i = w (i+p) := by
    have e := more (i-a) (by omega) (by omega)
    rw [show a+(i-a) = i by omega] at e
    rcases step with eq | eq
    · rwa [show b+(i-a) = i+p by omega] at e
    have mid := inside (i+p) (by omega) (by omega)
    rw [show b+(i-a) = i+p+p by omega] at e
    exact e.trans mid.symm
  have atU : w u = 2 := by
    by_cases le : t-p ≤ a-m
    · rw [show u = a + -m by omega, more _ le_rfl (by omega), ← sub_eq_add_neg, earlier]
    rw [added u le_rfl uh, show u+p = t by omega, root]
  have nn : 0 ≤ u := by
    by_contra! neg
    rw [act.pad _ neg] at atU
    omega
  have move : CuAt w (u+3*p) p := by
    refine ⟨pp, ?_⟩
    intro i il ih
    rcases lt_or_ge i t with lt | le
    · exact added _ (by omega) lt
    exact inside _ le (by omega)
  have bottom : w (u+3*p) = 2 := by
    have agree := turn (u+p) (by omega) (by omega)
    rw [show u+3*p = u+p+2*p by omega, ← agree, ← added u le_rfl uh, atU]
  have := act.force _ _ (by omega) (by omega) move
  omega
namespace Window
variable (v : Window w A e n j p s f B q r)
include v
lemma source (full : 1+r ≤ q) :
    e (n+1+r-3*q) = e (n-q+1+r)-2*p := by
  have ql := v.le
  have room := v.firstRoom
  have := v.pay.period v.hard
  have := v.hard.pos
  obtain ⟨_, fst⟩ := v.rewind (i := n-q+1+r) (by omega) (by omega)
  obtain ⟨_, snd⟩ := v.rewind (i := n-q+1+r-q) (by omega) (by omega)
  rw [show n+1+r-3*q = n-q+1+r-q-q by omega, snd, fst]
  omega
lemma complete (c : r = 0) : e (n+1-3*q) = f-2*p := by
  have eq := v.source (by have := v.pos; omega)
  rw [c, Nat.add_zero, Nat.add_zero, ← v.next] at eq
  exact eq
lemma partialEnd (c : r = 1) (big : 2 ≤ q) :
    e (n+2-3*q) = e (n-q+2)-2*p := by
  have eq := v.source (by omega)
  rw [c] at eq
  exact eq
lemma restore (act : Actual w B M) (good : B ≤ e 0) :
    Restored w (e (n+1+r-3*q)) (e (min n (n-q+1+r)))
      (e (n+1+r-3*q) - (e n+s-3*p)) := by
  have ql := v.le
  have qpos := v.pos
  have rs := v.small
  have late := v.late
  have nn := v.pay.fork.nn
  have before := v.pay.inside
  have hs := v.hard.pos
  have copy := v.pay.endpoint.least.1
  have low := v.pay.fork.low
  apply restoreBefore (t := e n+s-3*p) act (by omega)
    (p := p) (by rwa [sub_add_cancel]) (by
      rw [show e n+s-3*p+2*p = e n-p+s by omega]
      exact low)
  · rcases le_or_gt (1+r) q with le | gt
    · have := v.source le
      have := v.firstRoom
      omega
    rw [show n+1+r-3*q = n-q by omega, v.back]
    omega
  · have := v.trace.strict.monotone (show min n (n-q+1+r) ≤ n from min_le_left _ _)
    omega
  rcases le_or_gt (1+r) q with le | gt
  · have := v.source le
    rw [min_eq_right (show n-q+1+r ≤ n by omega)]
    exact Or.inr (by omega)
  rw [min_eq_left (show n ≤ n-q+1+r by omega), show n+1+r-3*q = n-q by omega, v.back]
  exact Or.inl (by omega)
lemma restoreC (act : Actual w B M) (good : B ≤ e 0) (c : r = 0) :
    Restored w (e (n+1-3*q)) f (f-(e n-p+s)) := by
  have := v.le
  have := v.pos
  have h := v.restore act good
  rw [c, Nat.add_zero, Nat.add_zero, min_eq_right (by omega), ← v.next] at h
  rwa [show e (n+1-3*q) - (e n+s-3*p) = f-(e n-p+s)
    by have := v.complete c; omega] at h
lemma restoreP (act : Actual w B M) (good : B ≤ e 0) (c : r = 1) (big : 2 ≤ q) :
    Restored w (e (n+2-3*q)) (e (n-q+2)) (e (n-q+2)-(e n-p+s)) := by
  have := v.le
  have h := v.restore act good
  rw [c, min_eq_right (show n-q+1+1 ≤ n by omega)] at h
  change Restored w (e (n+2-3*q)) (e (n-q+2)) (e (n+2-3*q)-(e n+s-3*p)) at h
  rwa [show e (n+2-3*q) - (e n+s-3*p) = e (n-q+2)-(e n-p+s)
    by have := v.partialEnd c big; omega] at h
lemma restoreOne (act : Actual w B M) (good : B ≤ e 0) (c : r = 1) (one : q = 1) :
    Restored w (e (n-1)) (e n) (2*p-s) := by
  have := v.le
  have h := v.restore act good
  rw [min_eq_left (show n ≤ n-q+1+r by omega), show n+1+r-3*q = n-1 by omega] at h
  have eq := v.back
  rw [one] at eq
  rwa [show e (n-1) - (e n+s-3*p) = 2*p-s by omega] at h
end Window
end OMA.CurlingProof.F3Trace

namespace OMA.CurlingProof.Isolated
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g t u k m B M L : ℤ}
theorem preceded (v : Actual w B M) (h : StrongPair w A C)
    (live : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)
    (atA : A.ends w a) (late : L ≤ a) : w (a - A.len - 1) = 2 := by
  let D := Marker.mk a (A.len + 1)
  have pos := h.left.pos
  have size := h.oftenA.short v.toHistory h.left
  have freq : D.recurs w := live a late (A.len+1) (by omega)
  have ext (x : ℤ) (cp : D.ends w x) : w (a - A.len - 1) = w (x - A.len - 1) := by
    change Tail w w a x (A.len + 1) at cp
    have eq := cp (-(A.len + 1)) le_rfl (by omega)
    rwa [show a + -(A.len + 1) = a - A.len - 1 by omega,
      show x + -(A.len + 1) = x - A.len - 1 by omega] at eq
  by_contra bad
  have clean : LateWord w D := by
    apply late_clean h.left freq (show A.len ≤ A.len + 1 by omega) atA L
    intro x y _ cp hit lt
    change y ≤ x - (A.len + 1)
    have := h.left.distance hit (atA.transfer cp (show A.len ≤ A.len + 1 by omega)) lt
    by_contra! close
    apply bad
    rw [ext x cp,show x - A.len - 1 = y - 1 by omega,hit.low h.left]
  obtain ⟨x,y,_,_,cp,hit,lo,hi⟩ :=
    meet h clean (late_of_hard h.right h.oftenC)
      (show A.len + C.len < A.len + 1 + C.len by omega) L
  change x - (A.len + 1) < y at hi
  have := h.apart x y (atA.transfer cp (show A.len ≤ A.len + 1 by omega)) hit
  apply bad
  rw [ext x cp,show x - A.len - 1 = y - 1 by omega,hit.low h.right]
lemma joinLeft (s : Tail w w b d k)
    (old : Tail w w a c m) (same : b - a = d - c) (fit : b - a ≤ k)
    (lo : w (a - m - 1) = 2) (hi : w (c - m - 1) = 2) :
    Tail w w b d (b - a + m + 1) := by
  intro n lower upper
  by_cases last : a ≤ b + n
  · exact s n (by omega) upper
  by_cases edge : b + n = a - m - 1
  · rw [edge,show d + n = c - m - 1 by omega,lo,hi]
  have cp := old (b - a + n) (by omega) (by omega)
  rwa [show a + (b - a + n) = b + n by omega,
    show c + (b - a + n) = d + n by omega] at cp
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma noLonger (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (cp : Tail w w d b (d - (c + S.span) + A.len)) : False := by
  have v := h.rest y r
  have le := (v.clean h.best.toEndPair).2.2 a b cp x.start x.later
  change a ≤ b - (d - (c + S.span) + A.len) at le
  have := h.best.left.pos
  have := (h.firstA x.start l).first _ (by omega) (v.transfer h.best.toEndPair cp).fromA
  omega
lemma equalRoom (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (eq : b - a = d - c)
    (z : Restored w b d k) : d - c + C.len + 1 ≤ k := by
  have cp := ((h.same x y l r).mpr eq).2.tail
  rw [show a + (b - a) = b by omega,show c + (b - a) = d by omega] at cp
  have pa := preceded h.actual (flipStrong h.best) h.live x.start l
  have pc := preceded h.actual (flipStrong h.best) h.live y.start r
  have joined := joinLeft cp (x.start.same y.start) eq le_rfl pa pc
  rw [eq] at joined
  exact z.le joined (by rwa [show d - (d - c + C.len + 1) = c - C.len - 1 by omega])
theorem slot (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (z : Restored w b d k) :
    b - (a + S.span) + A.len < k ∧ k < d - (c + S.span) + A.len := by
  have t := h.terminal x y l r lt.le
  have f := h.firstA x.start l
  have u := (h.rest x l).transfer h.best.toEndPair t
  have pc := preceded h.actual h.best h.live f.hit (l.trans f.later.le)
  have span := f.later
  have pd := preceded h.actual h.best h.live u.fromA (by omega)
  have pos := h.best.left.pos
  have long := joinLeft t (f.hit.same u.fromA) (by omega) (by omega) pc pd
  constructor
  · have := z.le long (by
      rwa [show d - (b - (a + S.span) + A.len + 1) =
        d - (b - (a + S.span)) - A.len - 1 by omega])
    omega
  by_contra! bad
  exact h.noLonger x y l r lt (z.copy.flip.sub bad)
end Layout
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.F3Trace
variable {α : Type*} {x : ℕ → α} {w : Line} {A : Marker} {e : ℕ → ℤ}
  {i j q r u n : ℕ} {B M a b c d p s f l : ℤ}
structure Coding (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → α) : Prop
    extends Trace w A e where
  hard : HardEnd w A
  code : ∀ i j, x i = x j ↔ SameReturn w (e i) (e (i+1)) (e j) (e (j+1))
def Trail (x : ℕ → α) (u q : ℕ) : Prop :=
  ∀ i, u < i → i+q < u+3*q → x i = x (i+q)
lemma Window.trail (v : Window w A e n l p s f B q r)
    (h : Coding w A e x) (full : r = 0) (atU : u+3*q = n) : Trail x u q := by
  intro i il ih
  exact (h.code _ _).mpr (v.matched (by omega) (by omega))
lemma Window.fork (v : Window w A e n l p s f B q r) :
    ForkAt w A (e n) (e (n+1)) (e (n-q)) (e (n-q+1)) s := by
  rw [v.back, ← v.next]
  exact v.pay.fork
lemma Coding.travel (h : Coding w A e x) (le : i ≤ j)
    (hist : ∀ k, i ≤ k → k < j → x k = x (k+q))
    (start : e (i+q) = e i+p) :
    e (j+q) = e j+p ∧ ∀ y, e i ≤ y → y < e j → w y = w (y+p) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact ⟨start, fun y yl yr => by omega⟩
  | succ j ih =>
    rcases eq_or_lt_of_le le with eq | lt
    · subst i
      exact ⟨start, fun y yl yr => by omega⟩
    obtain ⟨eq, cp⟩ := ih (by omega) (fun k kl kr => hist k kl (by omega))
    obtain ⟨len, blk⟩ := (h.code _ _).mp (hist j (by omega) (by omega))
    rw [show j.succ+q = j+q+1 by omega]
    refine ⟨by omega, ?_⟩
    intro y yl yr
    rcases lt_or_ge y (e j) with left | right
    · exact cp y yl left
    have m := blk (y-e j) (by omega) (by omega)
    rwa [show e j+(y-e j) = y by omega, show e (j+q)+(y-e j) = y+p by omega] at m
lemma buildCube (pos : 0 < p) (ab : b = a+p) (cd : d = c+p)
    (body : ∀ y, a ≤ y → y < c → w y = w (y+p))
    (left : Tail w w a b (b-(c-p)-s))
    (right : Block w w c d s) : CuAt w (d+s) p := by
  refine ⟨pos, ?_⟩
  intro i lo hi
  rcases lt_or_ge i a with lt | ge
  · have cp := left (i-a) (by omega) (by omega)
    rwa [show a+(i-a) = i by omega, show b+(i-a) = i+p by omega] at cp
  rcases lt_or_ge i c with lt | ge'
  · exact body _ ge lt
  have cp := right (i-c) (by omega) (by omega)
  rwa [show c+(i-c) = i by omega, show d+(i-c) = i+p by omega] at cp
lemma Coding.force (h : Coding w A e x) (act : Actual w B M)
    (good : B ≤ e 0) (lag : -1 ≤ s) (pos : 0 < q) (path : Trail x u q)
    (left : Tail w w (e (u+1)) (e (u+q+1)) (e (u+q+1)-e (u+q)-s))
    (right : Block w w (e (u+2*q)) (e (u+3*q)) s)
    (enough : e (u+q+1)-e (u+q)-s ≤ e (u+1)) :
    3 ≤ w (e (u+3*q)+s) := by
  let p := e (u+q+1)-e (u+1)
  have top : e (u+q+1) = e (u+1)+p := by dsimp [p]; omega
  have pp : 0 < p := by
    have := h.strict (show u+1 < u+q+1 by omega)
    omega
  have start : e (u+1+q) = e (u+1)+p := by rwa [show u+1+q = u+q+1 by omega]
  have mid := (h.travel (j := u+q) (by omega)
    (fun k kl kr => path k (by omega) (by omega)) start).1
  rw [show u+q+q = u+2*q by omega] at mid
  obtain ⟨last, body⟩ := h.travel (j := u+2*q) (by omega)
    (fun k kl kr => path k (by omega) (by omega)) start
  rw [show u+2*q+q = u+3*q by omega] at last
  have cube := buildCube pp top last body (s := s)
    (by rwa [show e (u+2*q)-p = e (u+q) by omega]) right
  have fit : 3*p ≤ e (u+3*q)+s := by omega
  have := h.strict (show 0 < u+3*q by omega)
  exact act.force _ _ (by omega) (by omega) cube
lemma Coding.leading (h : Coding w A e x) (same : x i = x j) :
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j+1) := by
  obtain ⟨le, cp⟩ := (h.code _ _).mp same
  intro a lo hi
  by_cases top : a = -(e (j+1)-e j+1)
  · rw [show e (i+1)+a = e i-1 by omega, show e (j+1)+a = e j-1 by omega,
      (h.step i).start.low h.hard, (h.step j).start.low h.hard]
  have b := cp (e (i+1)-e i+a) (by omega) (by omega)
  rwa [show e i+(e (i+1)-e i+a) = e (i+1)+a by omega,
    show e j+(e (i+1)-e i+a) = e (j+1)+a by omega] at b
lemma Coding.noCube (h : Coding w A e x) (act : Actual w B M)
    (good : B ≤ e 0) (u q : ℕ) (pos : 0 < q)
    (copy : ∀ i, i < 2*q → x (u+i) = x (u+i+q)) : False := by
  have path : Trail x u q := by
    intro i il ih
    have eq := copy (i-u) (by omega)
    rwa [show u+(i-u) = i by omega] at eq
  have same : x u = x (u+q) := by simpa using copy 0 (by omega)
  have le := ((h.code _ _).mp same).1
  have := h.strict.monotone (show 0 ≤ u by omega)
  have := act.bp
  have high := h.force act good (s := -1) le_rfl pos path
    (by rw [sub_neg_eq_add]; exact h.leading same)
    (by intro i lo hi; omega) (by omega)
  rw [← sub_eq_add_neg, (h.step (u+3*q)).start.low h.hard] at high
  omega
end OMA.CurlingProof.F3Trace

/- How much of a repeated block is visible at a least continuation -/

namespace OMA.CurlingComb
variable {α : Type*} {f : ℕ → α} {N p q x z v g n l : ℕ}
def HasStep (f : ℕ → α) (N p : ℕ) : Prop :=
  ∀ i, i + p < N → f i = f (i + p)
def NoCube (f : ℕ → α) (N : ℕ) : Prop :=
  ∀ a p, 0 < p → a + 3 * p ≤ N →
    (∀ i, a ≤ i → i < a + 2 * p → f i = f (i + p)) → False
end OMA.CurlingComb
namespace OMA.CurlingLeast
variable {α : Type*} {f : ℕ → α} {r : α → α → Prop} {a t n p b : ℕ}
def Least (f : ℕ → α) (r : α → α → Prop) (t n : ℕ) : Prop :=
  ∀ i, n ≤ i → i < t →
    (∀ k, k < n → f (t - 1 - k) = f (i - 1 - k)) → ¬ r (f i) (f t)
structure Test (f : ℕ → α) (r : α → α → Prop) (t p b : ℕ) : Prop where
  pos : 0 < p
  fits : 3 * p ≤ t + b
  before : p ≤ t
  smaller : r (f (t - p)) (f t)
  periodic : ∀ i, t + b ≤ i + 2 * p → i < t → f i = f (i - p)
theorem Test.bound (h : Test f r t p b) (m : Least f r t n) :
    2 * p < n + b := by
  have hp := h.pos
  have fit := h.fits
  have room := h.before
  by_contra! le
  refine m (t - p) (by omega) (by omega) ?_ h.smaller
  intro k hk
  exact (h.periodic (t - 1 - k) (by omega) (by omega)).trans
    (congrArg f (by omega))
end OMA.CurlingLeast
namespace OMA.CurlingCycle
variable {α : Type*} {d : ℕ → α} {m : α} {n h p r : ℕ}
structure Test (d : ℕ → α) (n p r : ℕ) : Prop where
  tag : r ≤ 1
  long : 2 ≤ p
  fits : 2 * p ≤ n + r
  copies : ∀ i, n + 1 + r ≤ i + 3 * p → i + p < n → d i = d (i + p)
  varies : ∀ i, i + 2 < n → d i = d (i+1) → d (i+1) ≠ d (i+2)

/-- Both return codes come from actual cube-free records. In particular
the visible prefix cannot contain three equal letters in a row. -/
theorem varies_of_coding {x : ℕ → α} {a : ℕ}
    (read : ∀ i, i ≤ n → x (a+i) = d i)
    (free : ∀ u q, 0 < q → (∀ j, j < 2*q → x (u+j) = x (u+j+q)) → False) :
    ∀ i, i + 2 < n → d i = d (i+1) → d (i+1) ≠ d (i+2) := by
  intro i hi e f
  apply free (a+i) 1 (by decide)
  intro j hj
  rw [Nat.add_assoc a i j,Nat.add_assoc a,read _ (by omega),read _ (by omega)]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact e
  exact f

/-- Reindex a visible suffix, retaining the same comparison. -/
theorem Test.suffix {x : ℕ → α} (t : Test d n p r) (a : ℕ)
    (fit : 2*p+a ≤ n+r) (read : ∀ i, i+a < n → d (i+a) = x i) :
    Test x (n-a) p r := by
  have := t.long
  have := t.tag
  refine ⟨t.tag,t.long,by omega,?_,?_⟩
  · intro i lo hi
    rw [← read i (by omega),← read (i+p) (by omega),show i+p+a = i+a+p by omega]
    exact t.copies _ (by omega) (by omega)
  intro i hi
  rw [← read i (by omega),← read (i+1) (by omega),← read (i+2) (by omega),
    show i+1+a = i+a+1 by omega,show i+2+a = i+a+2 by omega]
  exact t.varies _ (by omega)

theorem Test.prefix_eq {x : ℕ → α} (t : Test d n p r)
    (read : ∀ i, i < n → d i = x i) : Test x n p r :=
  t.suffix 0 t.fits read

structure Spelling (d : ℕ → α) (m : α) (n h : ℕ) : Prop where
  size : 3 ≤ h
  stop : n ≤ 3 * h
  initial : d 1 ≠ m
  changed : d 0 ≠ d h
  unique : ∀ i p, 0 < i → i + p < n → d i ≠ m → d i = d (i + p) → h ∣ p
theorem Test.one_turn (t : Test d n p r) (sz : 3 ≤ h) (stop : n ≤ 3 * h)
    (div : h ∣ p) : p = h := by
  obtain ⟨k, hk⟩ := div
  have long := t.long
  have fits := t.fits
  have tag := t.tag
  by_cases k0 : k = 0
  · rw [k0, Nat.mul_zero] at hk
    omega
  by_cases k1 : k = 1
  · rw [k1, Nat.mul_one] at hk
    exact hk
  have bound := Nat.mul_le_mul_left h (show 2 ≤ k by omega)
  omega
theorem Test.inside (t : Test d n p r) (first : d 0 ≠ d p) : 3*p ≤ n+r := by
  have := t.tag
  have := t.fits
  have := t.long
  by_contra! bad
  exact first (by simpa using t.copies 0 (by omega) (by omega))

/-- Every position in an internal comparison has a partner a distance p
away. Near the right end we use the copy on the left. -/
theorem Test.partner (t : Test d n p r) (inside : 3*p ≤ n+r) {i : ℕ}
    (lo : n+1+r ≤ i+3*p) (hi : i < n) :
    ∃ j, 0 < j ∧ j+p < n ∧ d j = d i ∧ d j = d (j+p) := by
  have := t.long
  have := t.tag
  by_cases early : i+p < n
  · exact ⟨i,by omega,early,rfl,t.copies i lo early⟩
  have eq := t.copies (i-p) (by omega) (by omega)
  exact ⟨i-p,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : p ≤ i)] at eq,eq⟩

/-- An internal comparison covers at least three positions even if one
copy is clipped. They cannot all have the exceptional label m. A match
of any other label fixes the phase and hence the period. Otherwise the
comparison reaches index zero, where the first letter may be exceptional. -/
theorem Test.cover (t : Test d n p r) (m : α) (sz : 3 ≤ h) (stop : n ≤ 3*h)
    (lock : ∀ i, 0 < i → i+p < n → d i ≠ m → d i = d (i+p) → h ∣ p) :
    (p = h ∧ 3*h ≤ n+r) ∨
    (d 0 = d p ∧ ∀ i, 0 < i → i+p < n → d i ≠ m → p = h) := by
  have := t.long
  have := t.fits
  have := t.tag
  by_cases inside : 3*p ≤ n+r
  · left
    suffices p = h from ⟨this,by omega⟩
    by_contra ne
    have flat (i : ℕ) (lo : n+1+r ≤ i+3*p) (hi : i < n) : d i = m := by
      obtain ⟨j,pos,fit,same,copy⟩ := t.partner inside lo hi
      by_contra bad
      exact ne (t.one_turn sz stop (lock j pos fit (same ▸ bad) copy))
    apply t.varies (n-3) (by omega)
    · rw [flat (n-3) (by omega) (by omega),flat (n-3+1) (by omega) (by omega)]
    rw [flat (n-3+1) (by omega) (by omega),flat (n-3+2) (by omega) (by omega)]
  right
  refine ⟨by simpa using t.copies 0 (by omega) (by omega),?_⟩
  exact fun i pos fit ne => t.one_turn sz stop (lock i pos fit ne (t.copies i (by omega) fit))

/-- A start that cannot repeat rules out the boundary alternative. Before
three full turns, only the last clipped comparison can survive. -/
theorem Test.last (t : Test d n p r) (m : α) (sz : 3 ≤ h) (stop : n < 3*h)
    (start : d 0 ≠ d p)
    (lock : ∀ i, 0 < i → i+p < n → d i ≠ m → d i = d (i+p) → h ∣ p) :
    p = h ∧ n+1 = 3*h ∧ r = 1 := by
  have := t.tag
  rcases t.cover m sz stop.le lock with ok|⟨eq,_⟩
  · omega
  exact (start eq).elim

theorem Test.window (t : Test d n p r) (s : Spelling d m n h) :
    (n = 3 ∧ p = 2 ∧ r = 1 ∧ d 0 = d 2) ∨
    (p = h ∧ 3 * h ≤ n + r) := by
  rcases t.cover m s.size s.stop (fun i => s.unique i p) with ok|⟨zero,atPos⟩
  · exact .inr ok
  have := t.tag
  have := t.long
  have := t.fits
  have short : ¬ 1+p < n := fun fit =>
    s.changed (zero.trans (congrArg d (atPos 1 (by omega) fit s.initial)))
  exact .inl ⟨by omega,by omega,by omega,zero.trans (congrArg d (by omega))⟩
end OMA.CurlingCycle
namespace OMA.CurlingRotation
open OMA.CurlingComb
variable {α : Type*} {f : ℕ → α} {b : ℕ → ℕ} {a n d p N : ℕ}
def Loop (f : ℕ → α) (d : ℕ) : Prop :=
  ∀ i, f (i + d) = f i
def Agree (f : ℕ → α) (p n : ℕ) : Prop :=
  ∀ i, i < n → f i = f (i + p)
def tally (b : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tally b s j + b (s + j)
theorem tally_move (b : ℕ → ℕ) (s n : ℕ) :
    tally b (s + 1) n + b s = tally b s n + b (s + n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [show s + 1 + n = s + (n + 1) by omega]
    omega
theorem Loop.tally_eq (h : Loop b d) (s : ℕ) :
    tally b s d = tally b 0 d := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have eq := tally_move b s d
    rw [h s] at eq
    omega
theorem Agree.tally_eq (h : Agree b p n) :
    tally b 0 n = tally b p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pre : Agree b p n := fun i hi => h i (by omega)
    have eq := ih pre
    have last := h n (by omega)
    simp only [tally, Nat.zero_add, eq, last]
    rw [Nat.add_comm p n]
theorem Loop.last (h : Loop b (n + 1)) (eq : Agree b p n) :
    b n = b (n + p) := by
  have sums := h.tally_eq p
  have pre := eq.tally_eq
  simp only [tally, Nat.zero_add] at sums
  rw [Nat.add_comm p n] at sums
  omega
theorem Loop.last_two (h : Loop b (n + 2)) (eq : Agree b p n) :
    b n + b (n + 1) = b (n + p) + b (n + 1 + p) := by
  have sums := h.tally_eq p
  have pre := eq.tally_eq
  simp only [tally, Nat.zero_add] at sums
  rw [Nat.add_comm p n, Nat.add_comm p (n + 1)] at sums
  omega
theorem Loop.all (h : Loop f d) (pos : 0 < d) (eq : Agree f p d) :
    ∀ i, f i = f (i + p) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < d
    · exact eq i small
    calc
      f i = f (i - d + d) := congrArg f (by omega)
      _ = f (i - d) := h _
      _ = f (i - d + p) := ih _ (by omega)
      _ = f (i - d + p + d) := (h _).symm
      _ = f (i + p) := congrArg f (by omega)
theorem Loop.one_left (h : Loop f (n + 1)) (eq : Agree f p n) :
    ∀ i, f i = f (i + p) := by
  classical
  let c : ℕ → ℕ := fun i => if f i = f n then 1 else 0
  have hc : Loop c (n + 1) := by
    intro i
    simp only [c, h i]
  have ec : Agree c p n := by
    intro i hi
    simp only [c, eq i hi]
  have last := hc.last ec
  have final : f n = f (n + p) := by
    by_contra ne
    simp [c, Ne.symm ne] at last
  apply h.all (by omega)
  intro i hi
  by_cases lt : i < n
  · exact eq i lt
  have same : i = n := by omega
  rw [same]
  exact final
theorem Loop.two_values (h : Loop f (n + 2)) (eq : Agree f p n)
    (bad : f n ≠ f (n + p)) :
    ∀ i, f i = f n ∨ f i = f (n + 1) := by
  classical
  let a : ℕ → ℕ := fun j => if f j = f n then 1 else 0
  have ha : Loop a (n + 2) := by
    intro j
    simp only [a, h j]
  have ea : Agree a p n := by
    intro j hj
    simp only [a, eq j hj]
  have bal := ha.last_two ea
  have diff : f (n + 1) ≠ f n := by
    intro e
    by_cases ex : f (n + 1 + p) = f n
    · simp [a, e, Ne.symm bad, ex] at bal
    · simp [a, e, Ne.symm bad, ex] at bal
  have swap : f (n + 1 + p) = f n := by
    by_contra ne
    simp [a, diff, Ne.symm bad, ne] at bal
  intro i
  by_contra! other
  let c : ℕ → ℕ := fun j => if f j = f i then 1 else 0
  have hc : Loop c (n + 2) := by
    intro j
    simp only [c, h j]
  have ec : Agree c p n := by
    intro j hj
    simp only [c, eq j hj]
  have zero : c n = 0 := ite_eq_right (Ne.symm other.1)
  have zero' : c (n + 1) = 0 := ite_eq_right (Ne.symm other.2)
  have both := hc.last_two ec
  have shift : ∀ j, c j = c (j + p) := by
    apply hc.all (by omega)
    intro j hj
    by_cases lt : j < n
    · exact ec j lt
    rcases show j = n ∨ j = n + 1 by omega with rfl | rfl
    · omega
    · omega
  have adjacent : ∀ k, c (n + k) = c (n + 1 + k) := by
    intro k
    let b : ℕ → ℕ := fun j => if f j = f n then c (j + k) else 0
    have hb : Loop b (n + 2) := by
      intro j
      simp only [b, h j, show j + (n + 2) + k = j + k + (n + 2) by omega, hc (j + k)]
    have eb : Agree b p n := by
      intro j hj
      simp only [b, eq j hj, show j + p + k = j + k + p by omega, ← shift (j + k)]
    have pair := hb.last_two eb
    simpa only [b, ite_eq_right diff, ite_eq_right (Ne.symm bad), ite_eq_left swap, ite_eq_left rfl,
      Nat.zero_add, Nat.add_zero, show n + 1 + p + k = n + 1 + k + p by omega,
      ← shift (n + 1 + k)] using pair
  have vanish : ∀ k, c (n + k) = 0 := by
    intro k
    induction k with
    | zero => exact zero
    | succ k ih =>
      rw [show n + (k + 1) = n + 1 + k by omega, ← adjacent k]
      exact ih
  have at_i : c i = 0 := by
    rw [← hc i, show i + (n + 2) = n + (i + 2) by omega]
    exact vanish _
  simp [c] at at_i
theorem Loop.early (h : Loop f d) (pos : 0 < d) (eq : Agree f p n)
    (bad : f n ≠ f (n + p)) : n + 1 < d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  by_contra! late
  have pre : Agree f p k := fun i hi => eq i (by omega)
  exact bad (h.one_left pre n)
theorem Loop.near (h : Loop f d) (pos : 0 < d) (eq : Agree f p n)
    (room : d ≤ n + 2) :
    (∀ i, f i = f (i + p)) ∨ ∃ x y, ∀ i, f i = x ∨ f i = y := by
  by_cases next : f n = f (n + p)
  · left
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    apply h.one_left
    intro i hi
    by_cases lt : i < n
    · exact eq i lt
    rw [show i = n by omega]
    exact next
  have limit := h.early pos eq next
  have size : d = n + 2 := by omega
  subst d
  exact Or.inr ⟨f n, f (n + 1), h.two_values eq next⟩
def wrap (f : ℕ → α) (d : ℕ) (i : ℕ) : α := f (i % d)
theorem wrap_loop (f : ℕ → α) (d : ℕ) : Loop (wrap f d) d := by
  intro i
  unfold wrap
  rw [Nat.add_mod_right]
theorem wrap_eq (h : HasStep f N d) (pos : 0 < d) :
    ∀ i, i < N → wrap f d i = f i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases small : i < d
    · exact congrArg f (Nat.mod_eq_of_lt small)
    calc
      wrap f d i = wrap f d (i - d + d) := congrArg (wrap f d) (by omega)
      _ = wrap f d (i - d) := wrap_loop f d _
      _ = f (i - d) := ih _ (by omega) (by omega)
      _ = f (i - d + d) := h _ (by omega)
      _ = f i := congrArg f (by omega)
theorem wrap_agree (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n ≤ N) : Agree (wrap f d) p n := by
  intro i hi
  rw [wrap_eq h pos i (by omega), wrap_eq h pos (i + p) (by omega)]
  exact eq i hi
theorem early (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n < N) (bad : f n ≠ f (n + p)) :
    n + 1 < d := by
  apply (wrap_loop f d).early pos (wrap_agree h pos eq room.le)
  rw [wrap_eq h pos n (by omega), wrap_eq h pos (n + p) (by omega)]
  exact bad
theorem near (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n ≤ N) (hits : d ≤ n + 2) :
    (∀ i, wrap f d i = wrap f d (i + p)) ∨
    ∃ x y, ∀ i, i < N → f i = x ∨ f i = y := by
  rcases (wrap_loop f d).near pos (wrap_agree h pos eq room) hits with same | two
  · exact Or.inl same
  obtain ⟨x, y, hs⟩ := two
  right
  refine ⟨x, y, ?_⟩
  intro i hi
  rw [← wrap_eq h pos i hi]
  exact hs i
theorem aligned (h : HasStep f N d) (pos : 0 < d) (le : d ≤ N)
    (pp : 0 < p) (lp : p ≤ N)
    (same : ∀ i, wrap f d i = wrap f d (i + p)) :
    HasStep f N p ∧ f (N - p) = f (N - d) := by
  constructor
  · intro i hi
    rw [← wrap_eq h pos i (by omega), ← wrap_eq h pos (i + p) hi]
    exact same i
  · calc
      f (N - p) = wrap f d (N - p) := (wrap_eq h pos _ (by omega)).symm
      _ = wrap f d (N - p + p) := same _
      _ = wrap f d (N - d + d) := congrArg (wrap f d) (by omega)
      _ = wrap f d (N - d) := wrap_loop f d _
      _ = f (N - d) := wrap_eq h pos _ (by omega)
theorem complete_exclusion (h : HasStep f N d) (pos : 0 < d) (le : d ≤ N)
    (pp : 0 < p) (lp : p ≤ N)
    (eq : Agree f p n) (room : p + n ≤ N) (hits : d ≤ n + 2)
    (forbid : HasStep f N p → f (N - p) ≠ f (N - d))
    (many : d = n + 2 → ∀ x y, ∃ i, i < N ∧ f i ≠ x ∧ f i ≠ y) : False := by
  have full : ∀ i, wrap f d i = wrap f d (i + p) := by
    by_cases edge : d = n + 2
    · rcases near h pos eq room hits with same | ⟨x,y,two⟩
      · exact same
      obtain ⟨i, hi, hx, hy⟩ := many edge x y
      exact False.elim ((two i hi).elim hx hy)
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    subst d
    have pre : Agree f p k := fun i hi => eq i (by omega)
    exact (wrap_loop f (k + 1)).one_left (wrap_agree h pos pre (by omega))
  obtain ⟨a, b⟩ := aligned h pos le pp lp full
  exact forbid a b
end OMA.CurlingRotation
namespace OMA.CurlingLeast
variable {α : Type*} {w : ℕ → α} {r : α → α → Prop} {a t p b : ℕ}
theorem Test.internal (h : Test w r t p b) (m : Least w r t (t - a))
    (width : b ≤ 2)
    (prior : a < t) (last : ∀ i, a < i → i < t → w i ≠ w a)
    (exception : p < b → w (t - p) ≠ w a) :
    3 * p < t - a + b := by
  have hp := h.pos
  have lim := h.bound m
  by_contra! bad
  have close : t ≤ a + p := by
    by_contra! early
    have eq := h.periodic (a + p) (by omega) early
    exact last (a + p) (by omega) early (eq.trans (congrArg w (by omega)))
  have tiny : p < b := by omega
  have le := h.before
  exact exception tiny (congrArg w (by omega))
end OMA.CurlingLeast
namespace OMA.CurlingCycle
structure Paid (d : ℕ → ℕ) (n p r : ℕ) : Prop extends Test d n p r where
  partialSource : r = 1 → 3 * p ≤ n + 1 → d (n - p + 1) < d (n + 1 - 3 * p)
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d k B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {i n q r t u : ℕ}
lemma Layout.longer (h : Layout w A C R S B M L)
    (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (m : L ≤ c) (z : Restored w b d k)
    (lo : d - c ≤ k) (hi : k < d - c + C.len) : d - c < b - a := by
  rcases lt_trichotomy (b - a) (d - c) with less|eq|more
  · have := (h.slot x y l m less z).2
    have := (h.firstA y.start m).room h.best.toEndPair.flip
    omega
  · have := h.equalRoom x y l m eq z
    omega
  exact more
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma coding : Coding w C e (weight e) :=
  ⟨⟨h.step⟩,h.layout.best.right,fun i j => (h.literal i j).symm⟩
lemma good : B ≤ e 0 := by
  have := h.layout.start.trans (h.late 0)
  have := h.layout.actual.bp
  omega
lemma trail (v : F3Trace.Window w C e n j p s f B q r)
    (l : n + 1 + r ≤ i + 3 * q) (u' : i + q < n) :
    weight e i = weight e (i + q) :=
  (h.literal _ _).mp (v.matched l u')
lemma higher (v : F3Trace.Window w C e n j p s f B q 1) :
    weight e (n - q) < weight e n := by
  rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
  · omega
  apply h.clippedHigher v.fork
  rwa [v.back,← v.next]
lemma after (v : F3Trace.Window w C e n j p s f B q 1) (big : 2 ≤ q) :
    weight e (n - q + 1) < weight e (n + 1 - 3 * q) := by
  have fit := v.fits
  have rest := v.restoreP h.layout.actual h.good rfl big
  rw [show n + 2 - 3 * q = n + 1 - 3 * q + 1 by omega] at rest
  have hi : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
    · omega
    exact clip
  have := v.next
  have := v.pay.fork.before
  rw [show n - q + 2 = n - q + 1 + 1 by omega] at rest
  have cmp := h.layout.longer (h.step (n + 1 - 3 * q)) (h.step (n - q + 1))
    (h.late _) (h.late _) rest (by omega) (by omega)
  have := h.val (n - q + 1)
  have := h.val (n + 1 - 3 * q)
  omega
lemma oneAfter (v : F3Trace.Window w C e n j p s f B 1 1) :
    weight e (n - 1) < weight e (n - 2) := by
  have fit := v.fits
  have back := v.back
  have next := v.next
  have same : f = e n := by rwa [show n - 1 + 1 = n by omega] at next
  have rest := v.restoreOne h.layout.actual h.good rfl rfl
  have lo := v.pay.inside
  have hi : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
    · omega
    exact clip
  have atSource := h.step (n - 2)
  have atComp := h.step (n - 1)
  rw [show n - 2 + 1 = n - 1 by omega] at atSource
  rw [show n - 1 + 1 = n by omega] at atComp
  have cmp := h.layout.longer atSource atComp (h.late _) (h.late _) rest (by omega) (by omega)
  have s1 := h.val (n - 1)
  have s2 := h.val (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at s2
  rw [show n - 1 + 1 = n by omega] at s1
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingWords
abbrev Seq := ℕ → ℕ
def Often (D x : Seq) (n : ℕ) : Prop :=
  ∀ N, ∃ a, N ≤ a ∧ ∀ i, i < n → D (a + i) = x i
def FiniteLetters (D : Seq) : Prop := ∃ b, ∀ i, D i < b
def Present (D : Seq) (a : ℕ) : Prop := ∀ N, ∃ i, N ≤ i ∧ D i = a
def Pair (D : Seq) (a b : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b
def Triple (D : Seq) (a b c : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b ∧ D (i + 2) = c
def Four (D : Seq) (a b c d : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b ∧ D (i + 2) = c ∧ D (i + 3) = d
def Next (D x : Seq) (n y : ℕ) : Prop :=
  ∀ N, ∃ a, N ≤ a ∧ (∀ i, i < n → D (a + i) = x i) ∧ D (a + n) = y
def Cheapest (D price x : Seq) (n : ℕ) : Prop :=
  ∀ y, Next D x n y → price (x n) ≤ price y
variable {D x y price : Seq} {a b c d n i j k : ℕ}
lemma Often.shortenWord (u : Often D x n) (le : k ≤ n) : Often D x k := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun i l => f i (l.trans_le le)⟩
lemma Often.change (u : Often D x n) (eq : ∀ i, i < n → x i = y i) : Often D y n := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun i l => (f i l).trans (eq i l)⟩
lemma Often.shift (u : Often D x n) (fit : i + k ≤ n) :
    Often D (fun j => x (i + j)) k := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  refine ⟨a + i,by omega,?_⟩
  intro j l
  rw [Nat.add_assoc]
  exact f _ (by omega)
lemma Often.present (u : Often D x n) (l : i < n) : Present D (x i) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a + i,by omega,f i l⟩
lemma Often.pair (u : Often D x n) (l : i + 1 < n) : Pair D (x i) (x (i + 1)) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a + i,by omega,f _ (by omega),by rw [Nat.add_assoc]; exact f _ l⟩
lemma Often.triple (u : Often D x n) (l : i + 2 < n) :
    Triple D (x i) (x (i + 1)) (x (i + 2)) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  refine ⟨a + i,by omega,f _ (by omega),?_,?_⟩
  · rw [Nat.add_assoc]
    exact f _ (by omega)
  rw [Nat.add_assoc]
  exact f _ l
lemma Often.next (u : Often D x n) (l : i < n) : Next D x i (x i) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun j m => f _ (m.trans l),f i l⟩
lemma Next.change (u : Next D x n a) (eq : ∀ i, i < n → x i = y i) : Next D y n a := by
  intro N
  obtain ⟨j,h,f,g⟩ := u N
  exact ⟨j,h,fun i l => (f i l).trans (eq i l),g⟩
lemma Cheapest.change (u : Cheapest D price x n) (eq : ∀ i, i ≤ n → x i = y i) :
    Cheapest D price y n := by
  intro a v
  rw [← eq n le_rfl]
  exact u a (v.change fun i l => (eq i l.le).symm)
theorem FiniteLetters.settled (h : FiniteLetters D) (k : ℕ) :
    ∃ N, ∀ a, N ≤ a → Often D (fun i => D (a + i)) k := by
  classical
  obtain ⟨b,cap⟩ := h
  let F := Fin k → Fin b
  let word (i : ℕ) : F := fun r => ⟨D (i + r.val),cap _⟩
  have single (u : F) : ∃ t, ∀ i, t ≤ i → word i = u →
      ∀ L, ∃ j, L ≤ j ∧ word j = u := by
    by_cases yes : ∀ L, ∃ j, L ≤ j ∧ word j = u
    · exact ⟨0,fun _ _ _ => yes⟩
    push Not at yes
    obtain ⟨t,no⟩ := yes
    exact ⟨t,fun i l eq => False.elim (no i l eq)⟩
  choose bound hb using single
  refine ⟨Finset.univ.sup bound,?_⟩
  intro i large L
  have le : bound (word i) ≤ Finset.univ.sup bound :=
    Finset.le_sup (f := bound) (Finset.mem_univ _)
  obtain ⟨j,l,e⟩ := hb (word i) i (le.trans large) rfl L
  exact ⟨j,l,fun r hr => congrArg Fin.val (congrFun e ⟨r,hr⟩)⟩
lemma Often.extend (u : Often D x n) (finite : FiniteLetters D) (price : Seq) :
    ∃ y, Often D y (n + 1) ∧ (∀ i, i < n → y i = x i) ∧ Cheapest D price y n := by
  classical
  obtain ⟨N,settled⟩ := finite.settled (n + 1)
  obtain ⟨a,l,eq⟩ := u N
  have ex : ∃ k, ∃ c, Next D x n c ∧ price c = k :=
    ⟨_,_,((settled a l).next (i := n) (by omega)).change eq,rfl⟩
  obtain ⟨c,hc,cost⟩ := Nat.find_spec ex
  obtain ⟨i,hi,before,last⟩ := hc N
  refine ⟨_,settled i hi,before,?_⟩
  intro d hd
  have e := hd.change (y := x) before
  change price (D (i + n)) ≤ price d
  rw [last,cost]
  exact Nat.find_min' ex ⟨d,e,rfl⟩
theorem Often.walk (u : Often D x n) (finite : FiniteLetters D) (price : Seq)
    (len : n ≤ k) :
    ∃ y, Often D y k ∧ (∀ i, i < n → y i = x i) ∧
      ∀ i, n ≤ i → i < k → Cheapest D price y i := by
  induction k with
  | zero => exact ⟨x,u.shortenWord (by omega),fun _ _ => rfl,by intros; omega⟩
  | succ k ih =>
    by_cases same : n = k + 1
    · exact ⟨x,u.shortenWord (by omega),fun _ _ => rfl,by intros; omega⟩
    obtain ⟨y,v,agree,choices⟩ := ih (by omega)
    obtain ⟨z,w,old,last⟩ := v.extend finite price
    refine ⟨z,w,fun i hi => (old i (by omega)).trans (agree i hi),?_⟩
    intro i l r
    by_cases stop : i = k
    · subst i
      exact last
    exact (choices i l (by omega)).change (fun j h => (old j (by omega)).symm)
end OMA.CurlingWords

namespace OMA.CurlingProof
section OneSource
variable {w : Line} {B M a b p q k : ℤ}
lemma Tail.last_gap (h : Tail w w a b k) (pos : 0 < k) (low : w (a-k) = 2) :
    ∃ m, GapAtEnd w a m ∧ GapAtEnd w b m := by
  obtain ⟨m,len,gap⟩ := gap_label (x:=w) (t:=a) (B:=k) ⟨_,le_rfl,by omega,low⟩
  have := gap.1
  refine ⟨m,gap,gap.1,?_,?_⟩
  · rw [sub_eq_add_neg,← h _ (by omega) (by omega),← sub_eq_add_neg]
    exact gap.2.1
  intro i l r t
  have e := h (i-b) (by omega) (by omega)
  rw [show b+(i-b) = i by omega,t] at e
  exact gap.2.2 _ (by omega) (by omega) e
lemma ExitAt.same_tail (u : ExitAt w a p) (z : ExitAt w b q) (v : Actual w B M)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (pos : 0 < k) (low : w (a-k) = 2) (same : Tail w w a b k) : a = b := by
  obtain ⟨m,h,g⟩ := same.last_gap pos low
  exact ExitAt.same_charge v u z late eq h g
end OneSource
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open OMA.F1.EventWidth
variable {α : Type} {x : ℕ → α} {w : Line} {e t src : ℕ → ℤ}
  {pay : ℕ → Prop} {i j a b n k : ℕ} {B M p : ℤ}
def Spells (w : Line) (e : ℕ → ℤ) (x : ℕ → α) : Prop :=
  ∀ i j, x i = x j → SameReturn w (e i) (e (i+1)) (e j) (e (j+1))
lemma Spells.past (h : Spells w e x) (ha : k ≤ a) (hb : k ≤ b)
    (same : PastEq x a b k) :
    e a-e (a-k) = e b-e (b-k) ∧ Tail w w (e a) (e b) (e a-e (a-k)) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    refine ⟨by omega,?_⟩
    intro i lo hi
    omega
  | succ k ih =>
    obtain ⟨len,match_⟩ := ih (by omega) (by omega) (fun i l => same i (by omega))
    obtain ⟨span,copy⟩ := h _ _ (same k (by omega))
    rw [show a-(k+1)+1 = a-k by omega] at span copy
    rw [show b-(k+1)+1 = b-k by omega] at span
    refine ⟨by omega,?_⟩
    intro i lo hi
    by_cases left : e a+i < e (a-k)
    · have eq := copy (e a+i-e (a-(k+1))) (by omega) (by omega)
      rwa [show e (a-(k+1))+(e a+i-e (a-(k+1))) = e a+i by omega,
        show e (b-(k+1))+(e a+i-e (a-(k+1))) = e b+i by omega] at eq
    exact match_ i (by omega) hi
/-- A cube accounting for a discrepancy must reach beyond the shared
history. This applies to the two station cases with the same offset. -/
lemma Spells.conflict {s : ℤ} (word : Spells w e x) (v : Actual w B M)
    (step : StrictMono e) (start : B ≤ e 0) (ha : k ≤ a) (hb : k ≤ b)
    (past : PastEq x a b k) (nn : 0 ≤ s) (same : Block w w (e a) (e b) s)
    (low : w (e b+s) = 2) (cube : CuAt w (e a+s) p)
    (room : e (a-k) ≤ e a+s-3*p) : False := by
  obtain ⟨len,tail⟩ := word.past ha hb past
  have cp : Tail w w (e a+s) (e b+s) (3*p) := by
    intro z l r
    rw [add_assoc,add_assoc]
    by_cases pos : 0 ≤ s+z
    · exact same _ pos (by omega)
    exact tail _ (by omega) (by omega)
  have := start.trans (step.monotone (Nat.zero_le (b-k)))
  have := step.monotone (show b-k ≤ b by omega)
  have := v.bp
  have := v.force _ _ (by omega) (by omega) (cp.cube cube le_rfl)
  omega

structure Lower (w : Line) (e t : ℕ → ℤ) (a b : ℕ) : Prop where
  nonneg : e a ≤ t a
  same : Block w w (e a) (e b) (t a-e a)
  low : w (e b+(t a-e a)) = 2
structure Receipt (w : Line) (e t src : ℕ → ℤ) (pay : ℕ → Prop) (B : ℤ)
    (n i : ℕ) : Prop where
  prior : i ≤ n
  occupied : pay i
  room : e (i-1) ≤ src i
  exit : ∃ p, ExitAt w (t n) p ∧ 2*B ≤ t n-3*p ∧ t n-3*p = src i
lemma Receipt.conflict (u : Receipt w e t src pay B a i)
    (v : Actual w B M) (step : StrictMono e) (start : B ≤ e 0)
    (word : Spells w e x) (match_ : PastEq x a b (k+1)) (ha : k+1 ≤ a)
    (hb : k+1 ≤ b) (near : a ≤ i+k) (fork : Lower w e t a b) : False := by
  obtain ⟨p,exit_,_,eq⟩ := u.exit
  have early := step.monotone (show a-(k+1) ≤ i-1 by omega)
  have := u.room
  have := fork.nonneg
  exact word.conflict (s := t a-e a) (p := p) v step start ha hb match_ (by omega) fork.same fork.low
    (by rw [show e a+(t a-e a) = t a by omega]; exact exit_.least.1) (by omega)

/-- The label identifying the source can vary between applications.
The rule transferring a short receipt needs only the last common symbol. -/
theorem no_receipts [Fintype α] {link : ℕ → ℕ → Prop}
    (v : Actual w B M) (step : StrictMono e) (start : B ≤ e 0)
    (word : Spells w e x) (ban : NoCube x n) (h : Sources pay link n)
    (bill : ∀ a i, n ≤ a → pay a → link a i → Receipt w e t src pay B a i)
    (differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
      (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)) : False := by
  apply h.impossible ban
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  by_contra ne
  rcases differs a b (by omega) (by omega) (past 0 (by omega)) ne with ⟨pa,l⟩|⟨pb,l⟩
  · obtain ⟨i,u⟩ := h.issue a (by omega) pa
    exact (bill a i (by omega) pa u).conflict v step start word past
      (by omega) (by omega) (sa pa i u) l
  obtain ⟨i,u⟩ := h.issue b (by omega) pb
  exact (bill b i (by omega) pb u).conflict v step start word past.symm
    (by omega) (by omega) (sb pb i u) l

structure Charges (w : Line) (e t src : ℕ → ℤ) (x : ℕ → α)
    (pay : ℕ → Prop) (B : ℤ) (n : ℕ) : Prop where
  step : StrictMono e
  start : B ≤ e 0
  spell : Spells w e x
  ban : NoCube x n
  issue : ∀ a ≥ n, pay a → ∃ i, Receipt w e t src pay B a i
  differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
    (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)
  locate : ∀ a b, n ≤ a → n ≤ b → pay a → pay b → t a = t b → a = b
  common : ∀ a b i, n ≤ a → n ≤ b → pay a → pay b →
    Receipt w e t src pay B a i → Receipt w e t src pay B b i →
    ∃ d, 0 < d ∧ w (t a-d) = 2 ∧ Tail w w (t a) (t b) d
lemma Charges.unique (h : Charges w e t src x pay B n) (v : Actual w B M)
    (ha : n ≤ a) (hb : n ≤ b) (pa : pay a) (pb : pay b)
    (u : Receipt w e t src pay B a i) (z : Receipt w e t src pay B b i) : a = b := by
  obtain ⟨d,lo,low,same⟩ := h.common _ _ _ ha hb pa pb u z
  obtain ⟨p,f,late,eq⟩ := u.exit
  obtain ⟨q,g,_,other⟩ := z.exit
  exact h.locate a b ha hb pa pb (f.same_tail g v late (eq.trans other.symm) lo low same)
theorem Charges.impossible [Fintype α] (h : Charges w e t src x pay B n)
    (v : Actual w B M) : False := by
  have links : Sources pay (Receipt w e t src pay B) n :=
    ⟨h.issue,fun _ _ _ _ u => ⟨u.prior,u.occupied⟩,fun _ _ _ => h.unique v⟩
  exact no_receipts v h.step h.start h.spell h.ban links (fun _ _ _ _ u => u) h.differs
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.F3Trace
variable {α : Type*} {x : ℕ → α} {w : Line} {A : Marker} {e : ℕ → ℤ}
  {i j u q n r : ℕ} {B M a b c d s t p l f : ℤ}
lemma Trace.beyond (h : Trace w A e) (L : ℤ) : ∃ n, L ≤ e n := by
  have lower (k : ℕ) : e 0 + k ≤ e k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (h.step k).later
      omega
  exact ⟨(L-e 0).toNat, by have := lower (L-e 0).toNat; omega⟩
lemma Trace.recurs (h : Trace w A e) : A.recurs w := by
  intro L
  obtain ⟨n, lo⟩ := h.beyond L
  exact ⟨e n, lo, (h.step n).start⟩
def Offers (w : Line) (A : Marker) (e : ℕ → ℤ) (B : ℤ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ i l, ForkAt w A (e n) (e (n+1)) (e i) (e (i+1)) l →
    ∃ p s f q r, Window w A e n l p s f B q r
lemma Trace.offers (h : Trace w A e) (act : Actual w B M)
    (g : HardEnd w A) (base : 4*B ≤ e 0) : ∃ N, Offers w A e B N := by
  obtain ⟨T, _, pay⟩ := act.late_payments (e 0)
  obtain ⟨N, late⟩ := h.beyond T
  refine ⟨N, ?_⟩
  intro n le i l fork
  obtain ⟨p,s,f,v,raw⟩ := pay A _ _ _ _ _ (late.trans (h.strict.monotone le))
    (base.trans (h.strict.monotone (Nat.zero_le i))) g h.recurs fork
  obtain ⟨q,r,u⟩ := h.window g v raw
  exact ⟨p,s,f,q,r,u⟩
lemma forkUnique (u : ForkAt w A a b c d s) (v : ForkAt w A a b c d t) :
    s = t := by
  rcases lt_trichotomy s t with lt | eq | gt
  · have := v.common s u.nn lt
    have := u.low
    have := u.high
    omega
  · exact eq
  have := u.common t v.nn gt
  have := v.low
  have := v.high
  omega
lemma forkOpposite (u : ForkAt w A a b c d s) (v : ForkAt w A c d a b t) :
    False := by
  rcases lt_trichotomy s t with lt | eq | gt
  · have := v.common s u.nn lt
    have := u.low
    have := u.high
    omega
  · subst t
    have := u.low
    have := v.high
    omega
  have := u.common t v.nn gt
  have := v.low
  have := v.high
  omega
lemma Coding.different (h : Coding w A e x)
    (u : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) : x i ≠ x j := by
  intro eq
  have := u.bound
  have := ((h.code _ _).mp eq).2 s u.nn (by omega)
  have := u.low
  have := u.high
  omega
lemma Coding.forkZero (h : Coding w A e x) (hi : w (e i) = 3) (lo : w (e j) = 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) 0 := by
  refine ⟨h.step i, h.step j, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (h.step i).later
  · simpa using (h.step j).later
  · intro t tl tr
    omega
  · simpa using hi
  simpa using lo
lemma Coding.extended (h : Coding w A e x)
    (cp : Restored w (e (i+1)) (e (j+1)) d)
    (len : d ≤ e (j+1)-e j) : x i ≠ x j := by
  intro eq
  have low : w (e (j+1)-(e (j+1)-e j+1)) = 2 := by
    rw [show e (j+1)-(e (j+1)-e j+1) = e j-1 by omega]
    exact (h.step j).start.low h.hard
  have := cp.le (h.leading eq) low
  omega
lemma fitsOfLow (act : Actual w B M) (cp : Tail w w a b d)
    (pos : 0 < d) (low : w (b-d) = 2) : d ≤ a := by
  have hit := cp (-d) le_rfl (by omega)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, low] at hit
  by_contra! bad
  rw [act.pad _ (by omega)] at hit
  omega
lemma Window.completeFrom (v : Window w A e n l p s f B q r)
    (act : Actual w B M) (good : B ≤ e 0) (c : r = 0) (start : n = u+3*q) :
    Restored w (e (u+1)) (e (n-q+1)) (e (n-q+1)-e (n-q)-s) := by
  have cp := v.restoreC act good c
  rw [show n+1-3*q = u+1 by omega, v.next, ← v.back] at cp
  rw [show e (n-q+1)-(e (n-q)+s) = e (n-q+1)-e (n-q)-s by omega] at cp
  exact cp
end OMA.CurlingProof.F3Trace

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L x : ℤ}
variable {e : ℕ → ℤ} {a i j n r : ℕ}
def printed (C : Marker) (e : ℕ → ℤ) (i n : ℕ) :=
  piece C (e i) (e (i + n))
def Seen (D : ℕ → ℕ) (i n : ℕ) := Often D (fun r => D (i + r)) n
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma printedCopy (eq : ∀ r, r < n → weight e (i + r) = weight e (j + r)) :
    (printed C e i n).ends w (e (j + n)) := by
  have code : Spells w e (weight e) := fun i j => (h.literal i j).mpr
  have past : OMA.F1.EventWidth.PastEq (weight e) (i + n) (j + n) n := by
    intro r lt
    rw [show i + n - (r + 1) = i + (n - (r + 1)) by omega,
      show j + n - (r + 1) = j + (n - (r + 1)) by omega]
    exact eq _ (by omega)
  obtain ⟨len,tail⟩ := code.past (by omega) (by omega) past
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at len
  rw [Nat.add_sub_cancel] at tail
  have start := (h.step i).start.same (h.step j).start
  change Tail w w (e (i + n)) (e (j + n)) (e (i + n) - e i + C.len)
  intro t lo hi
  by_cases right : e i ≤ e (i + n) + t
  · exact tail t (by omega) hi
  have hit := start (e (i + n) - e i + t) (by omega) (by omega)
  rwa [show e i + (e (i + n) - e i + t) = e (i + n) + t by omega,
    show e j + (e (i + n) - e i + t) = e (j + n) + t by omega] at hit
lemma printedLive (u : Seen (weight e) i n) : (printed C e i n).recurs w := by
  intro T
  obtain ⟨b,late⟩ := h.coding.toTrace.beyond T
  obtain ⟨j,l,eq⟩ := u b
  exact ⟨_,late.trans (h.inc.monotone (show b ≤ j + n by omega)),
    h.printedCopy (fun r lt => (eq r lt).symm)⟩
lemma printedEnd (d : (printed C e i n).ends w x) (le : r ≤ n) :
    C.ends w (x - (e (i + n) - e (i + r))) := by
  change Tail w w (e (i + n)) x (e (i + n) - e i + C.len) at d
  have := h.inc.monotone (show i ≤ i + r by omega)
  exact (h.step (i + r)).start.copy d (by omega) (h.inc.monotone (by omega))
lemma printedStep (d : (printed C e i n).ends w x) (lt : r < n) :
    NextEnd w C (x - (e (i + n) - e (i + r))) (x - (e (i + n) - e (i + (r + 1)))) := by
  have lo := h.inc.monotone (show i ≤ i + r by omega)
  have mid := h.inc (show i + r < i + (r + 1) by omega)
  have hi := h.inc.monotone (show i + (r + 1) ≤ i + n by omega)
  refine ⟨by omega,h.printedEnd d (by omega),?_⟩
  intro t after hit
  by_contra! early
  change Tail w w (e (i + n)) x (e (i + n) - e i + C.len) at d
  have cp := hit.copy d.flip (by omega) (by omega)
  have := (h.step (i + r)).first _ (by omega) cp
  rw [Nat.add_assoc i r 1] at this
  omega
theorem readPrinted (d : (printed C e i n).ends w x)
    (late : e 1 + (printed C e i n).len ≤ x) :
    ∃ a, 0 < a ∧ e (a + n) = x ∧ e a = x - (e (i + n) - e i) ∧
      ∀ r, r < n → weight e (a + r) = weight e (i + r) := by
  change e 1 + (e (i + n) - e i + C.len) ≤ x at late
  have pos := h.layout.best.right.pos
  have start := h.printedEnd d (Nat.zero_le n)
  rw [Nat.add_zero] at start
  have up := h.inc (show 0 < 1 by decide)
  obtain ⟨t,high⟩ := h.coding.toTrace.beyond (x - (e (i + n) - e i))
  obtain ⟨a,_,eq⟩ := h.coding.toTrace.cover start (by omega) high
  have ap : 0 < a := by
    by_contra! bad
    rw [show a = 0 by omega] at eq
    omega
  have cuts (r : ℕ) (le : r ≤ n) : e (a + r) = x - (e (i + n) - e (i + r)) := by
    induction r with
    | zero => exact eq
    | succ r ih =>
      have step := (h.step (a + r)).toNextEnd
      rw [ih (by omega)] at step
      exact step.unique (h.printedStep d le)
  refine ⟨a,ap,by simpa using cuts n le_rfl,eq,?_⟩
  intro r lt
  have one := cuts r lt.le
  have two := cuts (r + 1) lt
  rw [← Nat.add_assoc,← Nat.add_assoc] at two
  have := h.val (a + r)
  have := h.val (i + r)
  omega
end Stream
end OMA.CurlingProof.Isolated
