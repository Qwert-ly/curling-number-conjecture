module

public import Curling.Switch

@[expose] public section

/-!
# The mixed preference arguments

Deal with high and low exits. The finite alphabet of returns permits a local rule on stretches whose sources stay close.

Proof credit: @Qwert-ly.
-/

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d b y α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma Stream.reopen (h : Stream w A C R S B M L e) (u : LiveSpan w C A c b) :
    ∃ i z, counts w C e i = depth w C c b ∧
      Tour w A C (e i) (e (i+1)) z ∧ e (i+1)-z = b-c ∧
      Block w w z c (b-c) := by
  obtain ⟨i,_,eq⟩ := h.realize (depth_pos u) (h.upper u) 0
  obtain ⟨z,v⟩ := h.positive (i := i) (by rw [eq]; exact depth_pos u)
  have tie := (tour_tally v).symm.trans eq
  have len := (depth_eq h.best.toBestPair v.back u).mp tie
  have cp := h.best.toBestPair.flip.chain u v.back len.ge
  have := h.best.right.pos
  refine ⟨i,z,eq,v,len,?_⟩
  apply Tail.block
  rw [show c+(b-c) = b by omega,show z+(b-c) = e (i+1) by omega]
  exact cp.flip.sub (by omega)
lemma Book.minimal_suffix (h : Book w A C R S B M L e price Q H)
    (u : LiveSpan w C A c b) (v : LiveSpan w C A d y)
    (best : depth w C c b = H) (nn : 0 ≤ α) (hi : c+α < b) (lo : d+α < y)
    (cp : Block w w c d α) (high : w (c+α) = 3) (low : w (d+α) = 2) : False := by
  obtain ⟨i,x,eq,p,len,f⟩ := h.reopen u
  obtain ⟨j,z,_,q,size,g⟩ := h.reopen v
  have direct := direct_copy h.best.toBestPair p.out q.out
  have same := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have label := h.atCount (eq.trans best) h.pos
  apply h.cheapest label (h.step j) (h.strict.monotone (Nat.zero_le _))
    (s := x-e i+α)
  refine ⟨h.step i,h.step j,by omega,by omega,by omega,?_,?_,?_⟩
  · intro k left right
    rcases lt_or_ge k (x-e i) with lt|ge
    · exact direct _ left lt
    rw [show e i+k = x+(k-(x-e i)) by omega,
        show e j+k = z+(k-(x-e i)) by omega]
    exact (f _ (by omega) (by omega)).trans
      ((cp _ (by omega) (by omega)).trans (g _ (by omega) (by omega)).symm)
  · rw [show e i+(x-e i+α) = x+α by omega]
    exact (f _ nn (by omega)).trans high
  rw [show e j+(x-e i+α) = z+α by omega]
  exact (g _ nn (by omega)).trans low
lemma Book.cannot_pass (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) d)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β)
    (hit : C.ends w b) (start : c ≤ b)
    (best : depth w C b (e (i+1)) = H) : e i+β < b := by
  by_contra! le
  have := (p.len h.best.toEndPair).1
  have later := p.out.later
  have end_ := fo.bound
  have past := fo.before
  have atD := moveEnd fo.common hit (by omega) le
  have next := q.out.first _ (by omega) atD
  have u := span_inside p.back start (by omega) hit
  have v := span_inside q.back next (by omega) atD
  apply h.minimal_suffix u v best (α := e i+β-b) (by omega) (by omega) (by omega)
  · intro t tl tr
    rw [show b+t = e i+(b-e i+t) by omega,show e j+(b-e i)+t = e j+(b-e i+t) by omega]
    exact fo.common _ (by omega) (by omega)
  · rw [show b+(e i+β-b) = e i+β by omega]
    exact fo.high
  rw [show e j+(b-e i)+(e i+β-b) = e j+β by omega]
  exact fo.low
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H J k : ℕ}
lemma twoParts (w : Line) (C : Marker) (left : a < c) (right : c ≤ b) :
    tally w C a (c-1) + depth w C c b ≤ tally w C a b := by
  classical
  have sub : spots w C (c-1) b ⊆ spots w C a b := by
    intro k hk
    obtain ⟨l,hit⟩ := spot.mp hk
    exact spot.mpr ⟨by omega,hit⟩
  have bound : (spots w C a (c-1)).card ≤
      (spots w C a b \ spots w C (c-1) b).card := by
    apply Finset.card_le_card_of_injOn (fun k => k+(b-(c-1)).toNat)
    · intro k hk
      obtain ⟨lo,hit⟩ := spot.mp hk
      change k+(b-(c-1)).toNat ∈ spots w C a b \ spots w C (c-1) b
      rw [Finset.mem_sdiff,spot,spot,
        show b-↑(k+(b-(c-1)).toNat) = c-1-k by omega]
      exact ⟨⟨lo,hit⟩,fun g => by have := g.1; omega⟩
    exact fun _ _ _ _ eq => Nat.add_right_cancel eq
  unfold depth tally
  have := Finset.card_sdiff_add_card_eq_card sub
  omega
lemma Book.twice (h : Book w A C R S B M L e price Q H)
    (g : Greatest (spanLabel e) price J) (v : Exit w A e J (Q H) (Q k) i s)
    (high : H < k) (le : k ≤ cap w C S) : 2*H ≤ k+1 := by
  have lo := h.winner v.two
  have hi := h.identifies (h.pos.trans high) le v.next
  obtain ⟨d,u⟩ := h.positive (i := i+2) (by rw [lo]; exact h.pos)
  obtain ⟨c,p⟩ := h.positive (i := i+3) (by omega)
  obtain ⟨t,dt,last⟩ := u.endLeg h.ready (h.late _)
  have lag := (h.last_lag g v last).1
  have size := (u.len h.best.toEndPair).1
  have dep : H < depth w C c (e (i+3+1)) := by
    rw [← tour_tally p]
    exact lt_of_lt_of_eq high hi.symm
  obtain ⟨a,b,before,cut,level⟩ := proper_depth h.best.toLivePair p.back h.pos dep
  have cb := before.trans cut.next.later.le
  have limit := h.cannot_pass p u v.fork cut.next.hit cb level
  have pr := copy_count h.best.toEndPair (h.step (i+2)) last
    (v.fork.common.flip.sub (show t-C.len-e (i+2) ≤ s by omega))
    (by omega) (y := b-1) (by omega)
  have split := twoParts w C (a := e (i+3)) (b := e (i+3+1)) (c := b)
    (p.out.later.trans_le cb) cut.internal.le
  unfold counts at lo hi
  omega
theorem Book.topRoom (h : Book w A C R S B M L e price Q H)
    (v : BreakAt w A e price Q J H (cap w C S)) (high : H < cap w C S) :
    2*H ≤ cap w C S+1 := by
  obtain ⟨_,_,_,ex⟩ := v.live 0
  exact h.twice v.greatest ex high le_rfl
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F1Rows.Projection F3Trace OMA.CurlingWords
structure Interior (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Book w A C R S B M L e price Q H where
  sw : Switches w A C
  pref : Preferred w C A (cap w C S) H
  two : 2 ≤ H
  high : H < cap w C S
  peak : Greatest (spanLabel e) price J
structure UpperCase (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Interior w A C R S B M L e price Q H J where
  top : BreakAt w A e price Q J H (cap w C S)
  room : 2*H ≤ cap w C S+1
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q : Seq} {H J k d : ℕ}
theorem Both.interior (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) :
    ∃ e price Q J,
      (∃ α β, Interior w A C R S B M L e price Q 2 J ∧
        LowCase w A C R S B M L e price Q J α β) ∨
      ∃ H, UpperCase w A C R S B M L e price Q H J := by
  obtain ⟨H,two,pref,f,p,U,b⟩ := h.one_side sw other
  obtain ⟨j,alt⟩ := b.branches two
  refine ⟨f,p,U,j,?_⟩
  rcases alt with ⟨rfl,g⟩|⟨lt,g⟩
  · obtain ⟨α,β,u⟩ := b.low_case g
    exact Or.inl ⟨α,β,⟨b,sw,pref,two,u.notTop,g.greatest⟩,u⟩
  exact Or.inr ⟨H,⟨b,sw,pref,two,lt,g.greatest⟩,g,b.topRoom g lt⟩
lemma Interior.valley_end (h : Interior w A C R S B M L e price Q H J)
    (lt : H < k) (size : 2 ≤ d)
    (v : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S :=
  h.valley h.pref h.sw h.two lt size v
lemma Interior.top_count (h : Interior w A C R S B M L e price Q H J)
    {i : ℕ} (v : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (h.pos.trans h.high) le_rfl v
lemma Interior.short_self (h : Interior w A C R S B M L e price Q H J) : J < Q H := by
  obtain ⟨i,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,v⟩ := h.head 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by rw [h.winner v]; exact h.pos)
  rwa [x,v] at lt
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Crown (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Interior w A C R S B M L e price Q H J where
  sole : Sole w C e J
  highJ : ∀ i, spanLabel e i = J → w (e i) = 3
  row : cap w A R = 2
  whole : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (Q H : ℤ)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j H J a k : ℕ}
namespace Interior
variable (h : Interior w A C R S B M L e price Q H J)
include h
lemma crown_of_double (hot : H < counts w C e a)
    (one : spanLabel e (a+1) = Q H) (two : spanLabel e (a+2) = Q H) :
    Crown w A C R S B M L e price Q H J := by
  have hit := h.winner one
  have gt : counts w C e (a+1) < counts w C e a := by omega
  have high := h.afterDouble gt (one.trans two.symm)
  have sole := h.uniqueSelf h.peak high
  have self : counts w C e (a+3) = 0 := by
    by_contra! ne
    have := h.lowTour (i := a+3) (by omega)
    omega
  refine ⟨h,sole,?_,h.shortRow sole,?_⟩
  · intro i eq
    exact (h.begins (eq.trans (sole _ self).symm)).trans high
  intro i j eq big
  have cp := h.plateau gt (one.trans two.symm) (by rw [hit]; exact h.pos)
  rw [h.labelSize one] at cp
  exact h.switchK (i := a+1) (j := a) cp.swapEnds gt (one.trans eq.symm) (by omega)
lemma crown (v : OMA.CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q H) (Q H)) :
    Crown w A C R S B M L e price Q H J := by
  obtain ⟨a,_,x,y,z⟩ := v 0
  exact h.crown_of_double (a := a) (by rw [h.top_count x]; exact h.high) y z
lemma after_top (v : Often (spanLabel e) y 3)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (eq : y 2 = Q k)
    (big : H < k) (le : k ≤ cap w C S) : k = cap w C S := by
  apply h.valley_end big (d := 2) (by omega)
  intro N
  obtain ⟨a,late,g⟩ := v N
  have mid := h.winner ((g 1 (by omega)).trans one)
  refine ⟨a,late,h.top_count ((g 0 (by omega)).trans x),
    by rw [mid]; exact h.pos,h.identifies (h.pos.trans big) le ((g 2 (by omega)).trans eq),?_⟩
  intro i lo hi
  rw [show i = 1 by omega,mid]
lemma top_choice (v : Often (spanLabel e) y 3) (cheap : Cheapest (spanLabel e) price y 2)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (ne : y 2 ≠ Q H) :
    y 2 = Q (cap w C S) ∧ ∃ a l p s f,
      spanLabel e a = Q (cap w C S) ∧ spanLabel e (a+1) = Q H ∧
      spanLabel e (a+2) = Q (cap w C S) ∧ F3Trace.Window w A e (a+2) l p s f B 1 1 := by
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid v cheap ne 0
  have := d.positive
  have := d.tag
  have := d.width
  have : q = 1 := by omega
  subst q
  have mid := (d.agree 1 (by omega)).trans one
  have end_ := d.agree 2 le_rfl
  have z : r = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    have lt := h.order h.pos h.high le_rfl
    exact lt.ne (one.symm.trans (eq.symm.trans x))
  subst r
  have high := h.winner mid
  have more := h.partial_target d.win (by
    rw [show a+2-1 = a+1 by omega,high]
    exact h.pos)
  rw [show a+2-1 = a+1 by omega,high] at more
  have label := h.names (a+2) (h.pos.trans more)
  have same := h.after_top v x one (end_.symm.trans label) more (h.count_bound _)
  rw [same] at label
  exact ⟨end_.symm.trans label,a,l,p,s,f,(d.agree 0 (by omega)).trans x,mid,label,d.win⟩
end Interior
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L β s : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j H J a t k Z : ℕ}
namespace Interior
variable (h : Interior w A C R S B M L e price Q H J)
include h
lemma k_at_J (v : Exit w A e J (Q H) Z a β)
    (sj : spanLabel e i = J) (gt : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q H : ℤ)-β) := by
  have := h.isSelf h.peak v.begin_
  have := h.winner v.two
  have := h.pos
  have cp := v.restore
  rw [h.labelSize v.two] at cp
  exact h.switchK (i := a) (j := a+2) cp (by omega)
    (v.begin_.trans sj.symm) (by omega)
lemma lag_at_J (v : Exit w A e J (Q H) Z a β)
    (u : Exit w A e J (Q H) k i s) : s = β := by
  have cp := h.k_at_J v u.begin_ (j := i+2) (by rw [h.winner u.two]; exact h.pos)
  have := cp.unique u.restore
  have := h.labelSize u.two
  have : e (i+2+1) = e (i+3) := rfl
  omega
lemma afterJWW (g : BreakAt w A e price Q J H k) (v : Routine w A e price y B (t+3))
    (x : y t = J) (z : y (t+1) = Q H) (u : y (t+2) = Q H) :
    y (t+3) = Q k := by
  obtain ⟨_,_,_,f⟩ := g.live 0
  have key := h.key_of_turn g.turn h.short_self (fun _ _ d => h.lag_at_J f d)
  exact h.nextTurn v g.turn (fun _ _ _ d => h.lag_at_J f d) key x z u
lemma shortSplit (g : BreakAt w A e price Q J H k) (top : spanLabel e i = Q k)
    (win : spanLabel e j = Q H)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    e j+s+A.len < e (j+1) := by
  obtain ⟨a,β,_,v⟩ := g.live 0
  have tie := forkUnique fo
    (h.relocate v.fork (v.next.trans top.symm) (v.two.trans win.symm))
  have := h.atLeast (h.step a).hit (h.step (a+2)).hit
    (h.late (a+1)) (h.late (a+3)) v.restore
  have len := ((h.literal.code _ _).mp (v.two.trans win.symm)).1
  have : e (a+2+1) = e (a+3) := rfl
  omega
end Interior
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma tripleTop : OMA.CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q H) (Q H) := by
  obtain ⟨y,v,eq,least⟩ := (often_pair h.follows_top).extend h.finite price
  have start : y 0 = Q (cap w C S) := eq 0 (by omega)
  have mid : y 1 = Q H := eq 1 (by omega)
  have last : y 2 = Q H := by
    by_contra ne
    obtain ⟨_,a,l,p,s,f,_,u,x,d⟩ := h.top_choice v least start mid ne
    have fo := d.fork
    have back := d.back
    have len := d.next
    rw [show a+2-1 = a+1 by omega] at fo back len
    have := h.shortSplit h.top x u fo
    have := (d.clip.resolve_left (by omega)).2
    omega
  intro N
  obtain ⟨a,le,r⟩ := v N
  exact ⟨a,le,(r 0 (by omega)).trans start,(r 1 (by omega)).trans mid,
    (r 2 (by omega)).trans last⟩
lemma settledTop : Crown w A C R S B M L e price Q H J := h.crown h.tripleTop
end UpperCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {n t k i j a H J q r : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noTiny (d : F3Trace.Window w A e (a+2) l p s f B 1 1)
    (mid : spanLabel e (a+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_one d (by rw [win]; exact h.pos)
  have cp := d.restoreOne h.actual h.basic rfl rfl
  have back := d.back
  rw [show a+2-1 = a+1 by omega] at cp back
  have len := h.labelSize mid
  have : e (a+1+1) = e (a+2) := rfl
  have equal := (h.whole (a+1) a mid (by omega)).unique cp.swapEnds
  have := d.pay.inside
  omega
lemma noLater (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_many d big (by rw [win]; exact h.pos)
  have cp := d.restoreP h.actual h.basic rfl big
  have := d.fits
  rw [show n+2-3*q = n+1-3*q+1 by omega] at cp
  have eq := (h.whole _ _ mid (by omega : H < counts w C e (n+1-3*q))).unique cp.swapEnds
  have len := h.labelSize mid
  have := d.pay.fork.before
  have := d.next
  have : e (n-q+1+1) = e (n-q+2) := rfl
  omega
lemma nextW (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q H) (mid : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  have win := d.win
  have eq := (d.agree (t+1) (by omega)).trans mid
  rw [← Nat.add_assoc] at win eq
  exact h.noTiny win eq
lemma noMax (d : F3Trace.Window w A e n l p s f B q 1)
    (mid : spanLabel e (n-q) = Q (cap w C S)) : False := by
  have eq := h.top_count mid
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound n
  omega
lemma nextMax (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q (cap w C S)) (mid : y (t+1) = Q (cap w C S)) :
    y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  apply h.noMax d.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,d.agree _ (by omega),mid]
lemma nextJ (v : Often (spanLabel e) y (t+4)) (gt : H < k) (le : k ≤ cap w C S)
    (hot : y t = Q k) (one : y (t+1) = Q H) (two : y (t+2) = Q H) : y (t+3) = J := by
  obtain ⟨a,_,g⟩ := v 0
  have first := h.identifies (h.pos.trans gt) le ((g t (by omega)).trans hot)
  have u := (g (t+1) (by omega)).trans one
  have z := (g (t+2) (by omega)).trans two
  have last := g (t+3) (by omega)
  rw [← Nat.add_assoc] at u z last
  have := h.winner u
  have high := h.afterDouble (i := a+t) (by omega) (u.trans z.symm)
  refine last.symm.trans (h.sole _ ?_)
  by_contra! bad
  have := h.lowTour (i := a+t+3) (by omega)
  omega
end Crown
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t z l : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H : ℕ}
lemma beforeSwitch (g : EndPair w A C) (r : Slice w C A c d b)
    (u : LiveSpan w C A t b) (cp : Block w w c t l) (le : c+l ≤ d) :
    t+l < b := by
  by_contra! bad
  have := u.1.room g.flip
  have := u.1.later
  have hit := moveEnd cp.flip u.1.hit (by omega) (by omega)
  have := r.span.1.first _ (by omega) hit
  have := r.internal
  omega
lemma Book.challenge (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (level : depth w C c (e (i+1)) = H) (r : Slice w C A c d (e (i+1)))
    (lo : c ≤ t) (u : LiveSpan w C A t (e (i+1))) :
    (∃ z, Slice w C A t z (e (i+1)) ∧ SameReturn w c d t z) ∨
    (∃ z l, ForkAt w C t z c d l ∧ t+l < e (i+1)) := by
  obtain ⟨z,next⟩ := h.best.oftenC.next t
  have first : ReturnTo w C c d := ⟨r.next,p.out.hit⟩
  have second : ReturnTo w C t z := ⟨next,u.1.fromA⟩
  by_cases same : SameReturn w c d t z
  · have fit := beforeSwitch h.best.toEndPair r u same.2 (by omega)
    have := same.1
    exact Or.inl ⟨z,⟨u,next,by omega⟩,same⟩
  have := h.late i
  have := h.base
  have := p.out.later
  obtain ⟨s,fo|fo⟩ := h.actual.fork h.best.right first second (by omega) (by omega) same
  · have fit := beforeSwitch h.best.toEndPair r u fo.common fo.bound.le
    exact (h.minimal_suffix p.back u level fo.nn (fo.bound.trans r.internal)
      fit fo.common fo.high fo.low).elim
  exact Or.inr ⟨z,s,fo,beforeSwitch h.best.toEndPair r u fo.common.flip fo.before.le⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingSix
open CurlingWords CurlingCycle
def six (X W J N δ : ℕ) : Seq := fun i =>
  if i = 0 then X else if (i+δ)%6 = 0 then N else if (i+δ)%6 = 3 then J else W
structure Pattern (X W J N : ℕ) : Prop where
  first : X ≠ W
  second : X ≠ J
  third : X ≠ N
  small : J < W
  big : W < N
variable {X W J N δ i t q r : ℕ}
lemma repeats (pos : 0 < i) :
    six X W J N δ i = six X W J N δ (i+6) := by
  unfold six
  rw [ite_eq_right pos.ne',ite_eq_right (show i+6 ≠ 0 by omega),show (i+6+δ)%6 = (i+δ)%6 by omega]
namespace Pattern
variable (h : Pattern X W J N)
include h
lemma unique (pos : 0 < i) : six X W J N δ 0 ≠ six X W J N δ i := by
  unfold six
  rw [ite_eq_left rfl,ite_eq_right pos.ne']
  split_ifs
  · exact h.third
  · exact h.second
  exact h.first
lemma aligned (pos : 0 < i) (eq : six X W J N δ i = six X W J N δ (i+q)) :
    q%6 = 0 ∨ ((i+δ)%3 ≠ 0 ∧ (i+q+δ)%3 ≠ 0) := by
  have := h.small
  have := h.big
  unfold six at eq
  rw [ite_eq_right pos.ne',ite_eq_right (show i+q ≠ 0 by omega)] at eq
  split_ifs at eq <;> omega
lemma window (stop : t ≤ 18) (test : Test (six X W J N δ) t q r) :
    q = 6 ∧ 18 ≤ t+r := by
  have := test.fits
  have := test.tag
  have := test.long
  have lb : 3*q < t+1+r := by
    by_contra! bad
    exact h.unique (by omega : 0 < 0+q) (test.copies 0 (by omega) (by omega))
  let a := t+1+r-3*q
  have one := h.aligned (by omega : 0 < a) (test.copies a (by omega) (by omega))
  have two := h.aligned (by omega : 0 < a+1) (test.copies (a+1) (by omega) (by omega))
  by_cases small : q = 2
  · omega
  have three := h.aligned (by omega : 0 < a+2) (test.copies (a+2) (by omega) (by omega))
  omega
end Pattern
end OMA.CurlingSix

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a n t i X H J q r δ : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noHigh (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H ∨ spanLabel e (n-q+1) = Q (cap w C S)) :
    False := by
  rcases mid with win|top
  · exact h.noLater d big win
  have eq := h.top_count top
  have := h.partial_many d big (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound (n+1-3*q)
  omega
lemma sixPay (pat : Pattern X (Q H) J (Q (cap w C S))) (shift : δ = 0 ∨ δ = 5)
    (stop : t ≤ 18) (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    t = 18 ∧ q = 6 ∧ r = 0 := by
  have test := v.test h.literal big
  have obs : OMA.CurlingCycle.Test (six X (Q H) J (Q (cap w C S)) δ) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← pre k (by omega),← pre (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨rfl,bound⟩ := pat.window stop obs
  have := v.tag
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  exfalso
  apply h.noHigh v.win big
  rw [show a+t-6+1 = a+(t-6+1) by omega,v.agree _ (by omega),pre _ (by omega)]
  rcases shift with rfl|rfl <;> rcases (show t = 17 ∨ t = 18 by omega) with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  exact Or.inr rfl
lemma sixLocal (pat : Pattern X (Q H) J (Q (cap w C S))) (shift : δ = 0 ∨ δ = 5)
    (stop : t < 18) (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  have := v.positive
  by_contra! bad
  have := (h.sixPay pat shift stop.le pre v (by omega)).1
  omega
end Crown
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {t X H J δ : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma laterSix (v : Routine w A e price y B (t+4))
    (pre : ∀ k, k < t+4 → y k = six X (Q H) J (Q (cap w C S)) δ k) :
    y (t+4) = six X (Q H) J (Q (cap w C S)) δ (t+4) := by
  have c := h.settledTop
  have lt := h.order h.pos h.high le_rfl
  have low := h.short_self
  have jw (k : ℕ) (pos : 0 < k) (le : k < t+4)
      (x : (k+δ)%6 ≠ 0) (z : (k+δ)%6 ≠ 3) : y k = Q H := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_right x,ite_eq_right z]
  have j (k : ℕ) (pos : 0 < k) (le : k < t+4) (x : (k+δ)%6 = 3) : y k = J := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_right (by omega),ite_eq_left x]
  have n (k : ℕ) (pos : 0 < k) (le : k < t+4) (x : (k+δ)%6 = 0) :
      y k = Q (cap w C S) := by
    rw [pre _ le,six,ite_eq_right pos.ne',ite_eq_left x]
  rw [six,ite_eq_right (by omega)]
  split_ifs with top self
  · exact h.afterJWW (t := t+1) h.top v
      (j _ (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
  · exact c.nextJ (t := t+1) v.live h.high le_rfl
      (n _ (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
      (jw _ (by omega) (by omega) (by omega) (by omega))
  rcases (show (t+4+δ)%6 = 1 ∨ (t+4+δ)%6 = 2 ∨
      (t+4+δ)%6 = 4 ∨ (t+4+δ)%6 = 5 by omega) with u|u|u|u
  · refine c.nextMax (t := t+2) v ?_ (n _ (by omega) (by omega) (by omega))
    rw [jw (t+2) (by omega) (by omega) (by omega) (by omega)]
    exact lt.ne
  · refine c.nextW (t := t+2) v ?_ (jw _ (by omega) (by omega) (by omega) (by omega))
    rw [n (t+2) (by omega) (by omega) (by omega)]
    exact lt.ne'
  · exact h.nextGreatest (t := t+3) h.peak v (j _ (by omega) (by omega) (by omega))
  refine c.nextW (t := t+2) v ?_ (jw _ (by omega) (by omega) (by omega) (by omega))
  rw [j (t+2) (by omega) (by omega) (by omega)]
  exact low.ne
lemma startSix (pat : Pattern X (Q H) J (Q (cap w C S)))
    (mode : (δ = 0 ∧ ∃ k, H < k ∧ k < cap w C S ∧ X = Q k) ∨ δ = 5)
    (le : 2 ≤ t) (v : Routine w A e price y B t)
    (pre : ∀ k, k < t → y k = six X (Q H) J (Q (cap w C S)) δ k) :
    y t = six X (Q H) J (Q (cap w C S)) δ t := by
  have c := h.settledTop
  rcases (show t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl|rfl|big
  · rcases mode with ⟨rfl,_⟩|rfl
    · exact c.nextW (t := 0) v (fun eq => pat.first ((pre 0 (by omega)).symm.trans eq)) (pre 1 (by omega))
    exact c.nextMax (t := 0) v (fun eq => pat.third ((pre 0 (by omega)).symm.trans eq)) (pre 1 (by omega))
  · rcases mode with ⟨rfl,k,gt,lt,rfl⟩|rfl
    · exact c.nextJ (t := 0) v.live gt lt.le (pre 0 (by omega)) (pre 1 (by omega))
        (pre 2 (by omega))
    refine c.nextW (t := 1) v ?_ (pre 2 (by omega))
    exact fun eq => pat.big.ne (eq.symm.trans (pre 1 (by omega)))
  obtain ⟨a,rfl⟩ : ∃ a, t = a+4 := ⟨t-4,by omega⟩
  exact h.laterSix v pre
end UpperCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
structure SixBreak (w : Line) (A : Marker) (e : ℕ → ℤ) (y : Seq) (a : ℕ) (s : ℤ) :
    Prop where
  live : Often (spanLabel e) y 19
  copy : ∀ i, i ≤ 18 → spanLabel e (a+i) = y i
  fork : ForkAt w A (e (a+18)) (e (a+19)) (e (a+12)) (e (a+13)) s
  rest : Restored w (e (a+1)) (e (a+13)) (e (a+13)-e (a+12)-s)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {k X H J δ : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma sixBreak (pat : Pattern X (Q H) J (Q (cap w C S)))
    (mode : (δ = 0 ∧ ∃ k, H < k ∧ k < cap w C S ∧ X = Q k) ∨ δ = 5)
    (start : Often (spanLabel e) (six X (Q H) J (Q (cap w C S)) δ) 2) :
    ∃ z a s, SixBreak w A e z a s ∧
      ∀ i, i < 18 → z i = six X (Q H) J (Q (cap w C S)) δ i := by
  have c := h.settledTop
  have shift : δ = 0 ∨ δ = 5 := mode.imp_left And.left
  obtain ⟨z,live,agree,cheap⟩ := start.walk h.finite price (k := 19) (by omega)
  have pre : ∀ t, t < 18 → z t = six X (Q H) J (Q (cap w C S)) δ t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro stop
      by_cases small : t < 2
      · exact agree _ small
      have prev : ∀ i, i < t → z i = six X (Q H) J (Q (cap w C S)) δ i :=
        fun i lt => ih i lt (by omega)
      have v : Routine w A e price z B t :=
        ⟨live.shortenWord (by omega),cheap t (by omega) (by omega),
          fun {_ _ _ _ _ _ _ _} d => c.sixLocal pat shift stop prev d⟩
      exact h.startSix pat mode (by omega) v prev
  by_cases ok : Routine w A e price z B 18
  · have last := h.startSix pat mode (by omega) ok pre
    have all : Often (spanLabel e) (six X (Q H) J (Q (cap w C S)) δ) 19 := by
      apply live.change
      intro t hi
      by_cases small : t < 18
      · exact pre _ small
      rwa [show t = 18 by omega]
    obtain ⟨a,_,copy⟩ := all 0
    exfalso
    apply h.literal.noCube h.actual h.basic (a+1) 6 (by omega)
    intro i hi
    rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
    exact OMA.CurlingSix.repeats (by omega)
  by_contra fail
  apply ok
  refine ⟨live,cheap _ (by omega) (by omega),?_⟩
  intro a i l p s f q r d
  by_contra! bad
  have := d.positive
  obtain ⟨_,rfl,rfl⟩ := c.sixPay pat shift le_rfl pre d (by omega)
  have fo := d.win.fork
  have cp := d.sourceC h.actual h.basic rfl (by omega)
  rw [show a+18-6 = a+12 by omega] at fo cp
  exact fail ⟨z,a,s,⟨live,d.agree,fo,cp⟩,pre⟩
lemma highBreak (gt : H < k) (lt : k < cap w C S) :
    ∃ z a s, SixBreak w A e z a s ∧
      ∀ i, i < 18 → z i = six (Q k) (Q H) J (Q (cap w C S)) 0 i := by
  have small := h.short_self
  have mid := h.order h.pos gt lt.le
  have diff := h.order (h.pos.trans gt) lt le_rfl
  refine h.sixBreak ⟨mid.ne',(small.trans mid).ne',diff.ne,small,mid.trans diff⟩
    (Or.inl ⟨rfl,k,gt,lt,rfl⟩) ?_
  apply (often_pair (h.follows_high gt lt.le)).change
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
end UpperCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d f s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u v H J : ℕ}
lemma Stream.restShort (h : Stream w A C R S B M L e)
    (lt : counts w C e i < counts w C e j)
    (cp : Tail w w (e (i+1)) (e (j+1)) d) : d < e (j+1)-e j := by
  obtain ⟨c,tour⟩ := h.positive (i := j) (by omega)
  have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) (h.longer lt) cp
  have := (tour.len h.best.toEndPair).1
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma restLong (pos : 0 < counts w C e i) (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) d) : e (i+1)-e i ≤ d := by
  apply cp.swapEnds.le (h.higherTail lt).flip
  rw [show e (i+1)-(e (i+1)-e i) = e i by omega]
  exact h.lowTour pos
end Book
lemma Crown.positiveChoice (h : Crown w A C R S B M L e price Q H J)
    (gt : 0 < counts w C e j) (pos : 0 < s)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e i := by
  by_contra! bad
  have hi := h.highJ _ (h.sole i (by omega))
  have lo := h.lowTour gt
  have same := fo.common 0 le_rfl pos
  rw [add_zero,add_zero,lo,hi] at same
  omega
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
def Payment (w : Line) (A C : Marker) (e : ℕ → ℤ) (k m b : ℕ) (s : ℤ) : Prop :=
  ∃ i j u, counts w C e i = k ∧ counts w C e j = m ∧ counts w C e u = b ∧
    ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {k H J a : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma targetLow (lt : k < cap w C S) (start : 0 < k)
    (v : SixBreak w A e y a s)
    (head : y 0 = Q k) (top : y 12 = Q (cap w C S))
    (one : y 16 = Q H) (two : y 17 = Q H) :
    0 < counts w C e (a+18) ∧ counts w C e (a+18) < H := by
  have first := h.identifies (i := a) start lt.le ((v.copy 0 (by omega)).trans head)
  have mid := h.top_count ((v.copy 12 (by omega)).trans top)
  have bound := h.restShort (i := a) (j := a+12) (by omega) v.rest.copy
  have : e (a+12+1) = e (a+13) := rfl
  have pos := h.settledTop.positiveChoice (i := a+18) (j := a+12) (by omega) (by omega) v.fork
  refine ⟨pos,?_⟩
  have less := (h.rank.lower (a+12) (a+18)).mpr ⟨s,v.fork⟩
  by_contra! ge
  rcases eq_or_lt_of_le ge with eq|gt
  · rw [h.atCount eq.symm h.pos] at less
    exact less.not_ge (h.minimum _)
  have same : counts w C e (a+18) = cap w C S := by
    apply h.final_max h.pos gt
    intro N
    obtain ⟨b,late,g⟩ := v.live N
    have last := h.count_unique ((g 18 (by omega)).trans (v.copy 18 le_rfl).symm)
    exact ⟨b+16,by omega,h.winner ((g 16 (by omega)).trans one),
      h.winner ((g 17 (by omega)).trans two),last⟩
  have := h.pos.trans h.high
  rw [h.atCount same this,h.atCount mid this] at less
  exact lt_irrefl _ less
lemma egressWord (gt : H < k) (lt : k < cap w C S) :
    ∃ b s z, 0 < b ∧ b < H ∧ Payment w A C e k (cap w C S) b s ∧
      Often (spanLabel e) z 19 ∧ z 18 = Q b ∧
      ∀ i, i < 18 → z i = six (Q k) (Q H) J (Q (cap w C S)) 0 i := by
  obtain ⟨z,a,s,v,pre⟩ := h.highBreak gt lt
  have start := h.pos.trans gt
  have hit : z 0 = Q k := pre _ (by omega)
  have top : z 12 = Q (cap w C S) := pre _ (by omega)
  have first := h.identifies start lt.le ((v.copy 0 (by omega)).trans hit)
  have mid := h.top_count ((v.copy 12 (by omega)).trans top)
  obtain ⟨pos,small⟩ := h.targetLow lt start v hit top (pre 16 (by omega)) (pre 17 (by omega))
  exact ⟨_,s,z,pos,small,⟨a,a+12,a+18,first,mid,rfl,v.fork,v.rest⟩,v.live,
    (v.copy 18 le_rfl).symm.trans (h.names _ pos),pre⟩
lemma egress (gt : H < k) (lt : k < cap w C S) :
    ∃ b, 0 < b ∧ b < H ∧ ∃ s, Payment w A C e k (cap w C S) b s := by
  obtain ⟨b,s,_,pos,small,f,_⟩ := h.egressWord gt lt
  exact ⟨b,pos,small,s,f⟩
end UpperCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z r l s k : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H : ℕ}
lemma cancelRestored (u : Restored w x y k) (eq : x-a = y-b)
    (pos : 0 ≤ x-a) (large : x-a < k) : Restored w a b (k-(x-a)) := by
  have cp := u.copy.back pos
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at cp
  refine ⟨by omega,cp,?_,?_⟩
  · rw [show b-(k-(x-a)) = y-k by omega]
    exact u.low
  intro t hi sub low
  apply u.maximal (x-a+t) (by omega) (putTail u.copy sub eq large.le)
  rwa [show y-(x-a+t) = b-t by omega]
lemma Both.changeEntry (h : Both w A C R S B M L)
    (u : Direct w A C a b) (v : Direct w A C x y) (p : Slice w C A c d z)
    (cp : Restored w b d k) : Restored w y d k := by
  have same := h.best.toBestPair.chain u.span v.span (u.unique h.best.toBestPair v).le
  have bound := (sharpSelf p u (flipStrong h.best) h.actual h.ac h.left cp.copy.flip).2
  refine cp.replaceLeft same bound.le ?_
  intro j _ f _
  exact (sharpSelf p v (flipStrong h.best) h.actual h.ac h.left f.flip).2.le.trans
    (by have := u.unique h.best.toBestPair v; omega)
lemma Book.cancelTour (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (piece : LiveSpan w C A d (e (j+1)))
    (eq : counts w C e i = depth w C d (e (j+1)))
    (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    Restored w c d (d-e j-s) := by
  have pos := tour_pos p
  have size := (depth_eq h.best.toBestPair p.back piece).mp ((tour_tally p).symm.trans eq)
  have := h.restLong pos lt cp
  have := p.out.later
  have := p.back.1.later
  rw [show d-e j-s = e (j+1)-e j-s-(e (i+1)-c) by omega]
  exact cancelRestored cp size (by omega) (by omega)
lemma fork_before (u : ForkAt w A a b x y l) (v : ForkAt w A c d a b s)
    (early : s < l) : ForkAt w A c d x y s := by
  have := u.before
  exact ⟨v.left,u.right,v.nn,v.bound,by omega,
    fun i lo hi => (v.common i lo hi).trans (u.common i lo (hi.trans early)),
    v.high,(u.common _ v.nn early).symm.trans v.low⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a c d s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {k m b j H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma payHere (v : Payment w A C e k m b s)
    (start : 0 < k) (lt : k < m) (here : counts w C e j = m) :
    0 < s ∧ ∃ i u, counts w C e i = k ∧ counts w C e u = b ∧
      ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
      Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s) := by
  obtain ⟨i,t,u,x,y,z,fo,cp⟩ := v
  have gt := start.trans lt
  have eq := (h.atCount y gt).trans (h.atCount here gt).symm
  have len := ((h.literal.code _ _).mp eq).1
  have less : counts w C e i < counts w C e t := by omega
  have := h.restShort less cp.copy
  refine ⟨by omega,i,u,x,z,h.relocate fo rfl eq,?_⟩
  rw [← len]
  exact h.replaceLater cp less (by omega)
lemma charge (v : Payment w A C e k m b s)
    (head : Direct w A C a c) (here : counts w C e j = m)
    (piece : LiveSpan w C A d (e (j+1))) (dep : depth w C d (e (j+1)) = k)
    (lt : k < m) :
    0 < s ∧ Restored w c d (d-e j-s) ∧
      ∃ u, counts w C e u = b ∧ ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s := by
  have pos := depth_pos piece
  obtain ⟨early,i,u,x,y,fo,cp⟩ := h.payHere v (by omega) lt here
  obtain ⟨z,p⟩ := h.positive (i := i) (by omega)
  obtain ⟨r,q⟩ := h.positive (i := j) (by omega)
  have size : depth w C d (e (j+1)) < depth w C r (e (j+1)) := by
    rw [← tour_tally q]
    change depth w C d (e (j+1)) < counts w C e j
    omega
  have dist : r < d := by
    by_contra! bad
    exact size.not_ge ((depth_le h.best.toBestPair q.back piece).mpr (by omega))
  obtain ⟨t,_,sl⟩ := previous q.back piece.1.fromA dist piece.1.later
  have suffix_ := h.cancelTour p piece (by omega) (by omega) cp
  exact ⟨early,h.changeEntry p.out head sl suffix_,u,y,fo⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker}
  {a b c d x y z l : ℤ}
lemma beforeCount (g : EndPair w A C) (p : ReturnTo w A a b)
    (cp : Block w w a x l) (lo : a < c)
    (short : c ≤ a+l) (fit : x+l < y) :
    tally w C a b - depth w C c b ≤
      tally w C x y - depth w C (x+(c-a)) y := by
  classical
  have ss (i j k : ℤ) (lt : i < j) : spots w C (j-1) k ⊆ spots w C i k := by
    intro m hm
    obtain ⟨before,hit⟩ := spot.mp hm
    exact spot.mpr ⟨by omega,hit⟩
  unfold depth tally
  rw [← Finset.card_sdiff_of_subset (ss a c b lo),
    ← Finset.card_sdiff_of_subset (ss x (x+(c-a)) y (by omega))]
  let F (k : ℕ) := (y-(x+(b-k-a))).toNat
  have seen (k : ℕ) (hk : k ∈ spots w C a b \ spots w C (c-1) b) :
      a < b-k ∧ b-k < c ∧ C.ends w (b-k) ∧ y-(F k : ℤ) = x+(b-k-a) := by
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨left,hit⟩ := spot.mp m
    have : b-k < c := by
      by_contra! bad
      exact n (spot.mpr ⟨by omega,hit⟩)
    exact ⟨left,this,hit,by unfold F; omega⟩
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    obtain ⟨left,right,hit,eq⟩ := seen k hk
    have := g.apart _ _ p.start hit
    have := g.left.pos
    have := g.right.pos
    have moved := moveEnd cp hit (by omega) (by omega)
    apply Finset.mem_sdiff.mpr
    refine ⟨spot.mpr ⟨by omega,by rwa [eq]⟩,?_⟩
    intro bad
    have := (spot.mp bad).1
    omega
  intro k hk j hj same
  have f := (seen k hk).2.2.2
  have r := (seen j hj).2.2.2
  rw [same] at f
  omega
lemma equalBefore (g : EndPair w A C) (p : ReturnTo w A a b) (q : ReturnTo w A x y)
    (cp : Block w w a x l) (lo : a < c) (short : c ≤ a+l)
    (fit : x+l < y) (fit' : a+l < b) :
    tally w C a b - depth w C c b =
      tally w C x y - depth w C (x+(c-a)) y := by
  apply le_antisymm (beforeCount g p cp lo short fit)
  have v := beforeCount g q cp.flip (c := x+(c-a)) (by omega) (by omega) fit'
  rwa [show a+(x+(c-a)-x) = c by omega] at v
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Roof (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J i j : ℕ) (c l : ℤ) : Prop
    extends UpperCase w A C R S B M L e price Q H J where
  chosen : spanLabel e i = Q H
  tourW : Tour w A C (e i) (e (i+1)) c
  level : depth w C c (e (i+1)) = H
  maximal : counts w C e j = cap w C S
  split : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) l
  early : ∀ d, c ≤ d → LiveSpan w C A d (e (i+1)) →
    2 ≤ depth w C d (e (i+1)) → d < e i+l
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma UpperCase.roof (h : UpperCase w A C R S B M L e price Q H J) (N : ℕ) :
    ∃ i j c l, N ≤ i ∧ Roof w A C R S B M L e price Q H J i j c l := by
  obtain ⟨u,s,le,v⟩ := h.top.live N
  have lo := h.winner v.two
  have hi := h.top_count v.next
  obtain ⟨x,p⟩ := h.positive (i := u+2) (by rw [lo]; exact h.pos)
  obtain ⟨t,ct,last⟩ := p.endLeg h.ready (h.late _)
  have lag := (h.last_lag h.peak v last).1
  refine ⟨u+2,u+3,x,s,by omega,h,v.two,p,(tour_tally p).symm.trans lo,hi,v.fork,?_⟩
  intro d _ piece two
  have lt : d < t := by
    rcases lt_trichotomy d t with lt|eq|gt
    · exact lt
    · subst d
      have := depth_one last h.best.toEndPair
      omega
    exact (last.empty _ gt piece.1.later piece.1.fromA).elim
  have := h.best.right.distance piece.1.fromA last.fromA lt
  omega
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma copyDepth (lo : c < d) (p : LiveSpan w C A d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    LiveSpan w C A (e j+(d-e i)) (e (j+1)) ∧
    cap w C S - depth w C (e j+(d-e i)) (e (j+1)) =
      H - depth w C d (e (i+1)) := by
  have early := h.early d lo.le p two
  have := (h.tourW.len h.best.toEndPair).1
  have later := h.tourW.out.later
  have fit := h.split.bound
  have hit := moveEnd h.split.common.flip p.1.fromA (by omega) early.le
  obtain ⟨x,q⟩ := h.positive (i := j) (by rw [h.maximal]; exact h.pos.trans h.high)
  have start := q.out.first _ (by omega) hit
  refine ⟨span_inside q.back start (by omega) hit,?_⟩
  rw [← h.maximal,← h.winner h.chosen]
  exact (equalBefore h.best.toEndPair (h.step i) (h.step j) h.split.common.flip
    (c := d) (by omega) early.le fit h.split.before).symm
end Roof
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u H J : ℕ}
lemma Stream.afterEntry (h : Stream w A C R S B M L e)
    (pos : 0 < counts w C e u)
    (v : Tour w A C (e i) (e (i+1)) c)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s) :
    c ≤ e i+s := by
  obtain ⟨x,p⟩ := h.positive pos
  by_contra! bad
  have eq := direct_copy h.best.toBestPair v.out p.out s fo.nn (by omega)
  rw [fo.low,fo.high] at eq
  omega
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma inside (lo : c < d) (p : LiveSpan w C A d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u < H ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧ c ≤ e i+s ∧
      Restored w c d (d-e i-s) := by
  have low : depth w C d (e (i+1)) < H := by
    rw [← h.level]
    exact lt_of_not_ge (fun le =>
      (show e (i+1)-d < e (i+1)-c by omega).not_ge
        ((depth_le h.best.toBestPair h.tourW.back p).mp le))
  obtain ⟨piece,eq⟩ := h.copyDepth lo p two
  have := h.room
  have bound := h.upper piece
  obtain ⟨b,pos,short,s,v⟩ := h.egress
    (k := depth w C (e j+(d-e i)) (e (j+1))) (by omega) (by omega)
  obtain ⟨early,cp,u,ct,fo⟩ := h.charge v h.tourW.out h.maximal piece rfl (by omega)
  have late := h.early _ lo.le p two
  have len := cp.pos
  have choice := fork_before h.split fo (by omega)
  refine ⟨u,s,by omega,by omega,choice,h.afterEntry (by omega) h.tourW choice,?_⟩
  have later := h.tourW.out.later
  have pref := (h.split.common.sub (show d-e i ≤ l by omega)).tail
  rw [show e i+(d-e i) = d by omega] at pref
  rw [show e j+(d-e i)-e j-s = d-e i-s by omega] at cp
  refine (cp.swapEnds.carry pref (by omega) ?_).swapEnds
  rw [show e j+(d-e i)-(d-e i) = e j by omega]
  exact h.lowTour (by rw [h.maximal]; exact h.pos.trans h.high)
lemma site (lo : c ≤ t) (p : Slice w C A t d (e (i+1)))
    (two : 2 ≤ depth w C d (e (i+1))) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u < H ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧ c ≤ e i+s ∧
      t-C.len < e i+s ∧ Restored w c d (d-e i-s) := by
  obtain ⟨u,s,a,b,fo,good,cp⟩ := h.inside (lo.trans_lt p.next.later) p.piece two
  have := (sharpSelf p h.tourW.out (flipStrong h.best)
    h.actual h.ac h.left cp.copy.flip).1
  exact ⟨u,s,a,b,fo,good,by omega,cp⟩
end Roof
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Opening (w : Line) (A C : Marker) (c d t b : ℤ) : Prop where
  first : Slice w C A c d b
  second : Slice w C A d t b
  same : SameReturn w c d d t
  low : w c = 2
  high : w t = 3
  exactK : Restored w c d (d-c)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t k l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Opening.next (v : Opening w A C c d t b) : w d = 2 := by
  have eq := v.same.2 0 le_rfl (by have := v.first.next.later; omega)
  rwa [add_zero,add_zero,v.low,eq_comm] at eq
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma firstK (eq : spanLabel e i = Q H) (p : Tour w A C (e i) (e (i+1)) c)
    (r : Slice w C A c d (e (i+1))) (cp : Restored w c d k) : d-c ≤ k := by
  have same := (r.suffix (flipStrong h.best) h.actual h.ac h.left p.out).2.2
  apply cp.swapEnds.le (same.sub (le_max_left _ _))
  have low := h.lowFirst eq p
  have := r.next.later
  have atD := same (-(d-c)) (by omega) (by omega)
  rw [show d+ -(d-c) = c by omega,low] at atD
  rwa [sub_eq_add_neg,eq_comm]
lemma opening :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H →
      ∀ c d k, Tour w A C (e i) (e (i+1)) c → Slice w C A c d (e (i+1)) →
        Restored w c d k → k ≤ d-c → ∃ t, Opening w A C c d t (e (i+1)) := by
  obtain ⟨N,pay⟩ := h.insidePay
  refine ⟨N,?_⟩
  intro i le eq c d k p r cp bound
  have low := h.lowFirst eq p
  have exact_ := le_antisymm bound (h.firstK eq p r cp)
  subst k
  have level := (tour_tally p).symm.trans (h.winner eq)
  rcases h.challenge p level r r.next.later.le r.piece with ⟨z,q,same⟩|⟨z,s,fo,fit⟩
  · have := h.late i
    have := h.base
    have := h.actual.bp
    have := p.out.later
    have := q.next.later
    have size := same.1
    refine ⟨z,r,q,same,low,?_,cp⟩
    rcases h.actual.after_two (i := z) (by omega) (q.next.hit.low h.best.right) with bad|ok
    · exfalso
      apply forbid_step h.actual (by omega) r.next.later low cp.copy
      intro a lo hi
      by_cases small : a < d-c
      · exact same.2 a lo small
      have mid := same.2 0 le_rfl (by have := r.next.later; omega)
      rw [add_zero,add_zero,low] at mid
      rw [show c+a = d by omega,show d+a = z by omega,bad,← mid]
    exact ok
  have p' := pay i le eq c d z s p r fo fit
  have := cp.unique p'
  have := fo.before
  omega
end Book
lemma UpperCase.hasOpening (h : UpperCase w A C R S B M L e price Q H J)
    (three : 3 ≤ H) (N : ℕ) :
    ∃ i j c l d t, N ≤ i ∧ Roof w A C R S B M L e price Q H J i j c l ∧
      Opening w A C c d t (e (i+1)) := by
  obtain ⟨n,go⟩ := h.opening
  obtain ⟨a,r,x,s,le,v⟩ := h.roof (max n N)
  have := v.level
  obtain ⟨y,p⟩ := split_depth h.best.toLivePair v.tourW.back (by omega)
  have := depth_step p
  obtain ⟨_,u,_,_,_,late,cp⟩ := v.inside p.next.later p.piece (by omega)
  obtain ⟨z,q⟩ := go a (by omega) v.chosen x y _ v.tourW p cp (by omega)
  exact ⟨a,r,x,s,y,z,by omega,v,q⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y u p s l f : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H i : ℕ}
lemma Opening.earlier (v : Opening w A C c d t b) (hit : C.ends w u)
    (lo : c ≤ u) (hi : u < t) : w u = 2 := by
  rcases eq_or_lt_of_le lo with eq|gt
  · rw [← eq,v.low]
  have le := v.first.next.first _ gt hit
  have : u = d := by
    by_contra! ne
    have := v.second.next.first _ (by omega) hit
    omega
  rw [this,v.next]
lemma rewindHigh (g : EndPair w A C) (a : ℤ) (tour : Tour w A C a b c)
    (v : Opening w A C c d t b) (start : a < x-p)
    (pos : 0 < p) (lt : t < x) (hi : x < b)
    (cp : Tail w w (x-p) x (x-t+C.len)) : False := by
  have pt := g.right.pos
  have pa := g.left.pos
  have hit := v.second.next.hit.copy cp.flip (by omega) (by omega)
  rw [show x-p-(x-t) = t-p by omega] at hit
  have later : a < t-p := by
    by_contra! bad
    have := g.apart _ _ tour.out.fromA hit
    have mid := tour.out.fromA.copy cp (by omega) (by omega)
    have := (tour.step g).first _ (by omega) mid
    omega
  have le := tour.out.first _ later hit
  have low := v.earlier hit le (by omega)
  have same := cp (t-x) (by omega) (by omega)
  rw [show x-p+(t-x) = t-p by omega,show x+(t-x) = t by omega,low,v.high] at same
  omega
lemma fullAtHigh (v : ReturnPayment w C x y l p s f B)
    (fo : ForkAt w C x y c d l) (low : w c = 2) (high : w (x-p) = 3) :
    Tail w w (x-p) x (2*p) := by
  have zero : l = 0 := by
    have := fo.nn
    have := v.shift
    by_contra! ne
    have a := fo.common 0 le_rfl (by omega)
    have b := v.fork.common 0 le_rfl (by omega)
    rw [add_zero,add_zero,low] at a
    rw [add_zero,add_zero,high] at b
    omega
  have cu := v.witness.1
  rw [zero,add_zero] at cu
  intro j lo hi
  have eq := cu.2 (x-p+j) (by omega) (by omega)
  rwa [show x-p+j+p = x+j by omega] at eq
lemma Book.pastHigh (h : Book w A C R S B M L e price Q H)
    (eq : spanLabel e i = Q H) (tour : Tour w A C (e i) (e (i+1)) c)
    (o : Opening w A C c d t (e (i+1))) (lt : t < x)
    (fo : ForkAt w C x y c d l) (fit : x+l < e (i+1))
    (v : ReturnPayment w C x y l p s f B) (late : e 0 < x+s-3*p) :
    t < x-p := by
  have := tour.out.later
  have := o.first.next.later
  have := o.second.next.later
  have := fo.nn
  have start := h.stay eq (by omega) v late fit
  have pos := v.endpoint.least.1.1
  by_contra! bad
  apply rewindHigh h.best.toEndPair _ tour o start pos lt (by omega)
  rcases eq_or_lt_of_le bad with same|before
  · have := v.period h.best.right
    exact (fullAtHigh v fo o.low (by rw [same,o.high])).sub (by omega)
  have := h.best.right.distance v.copied.start o.second.next.hit before
  have := v.inside
  exact v.copy.sub (by omega)
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Beyond (w : Line) (e : ℕ → ℤ) (i : ℕ) (d : ℤ) (u : ℕ) : Prop where
  copy : Block w w (e i) (e u) (d+1-e i)
  fit : e u+(d+1-e i) < e (u+1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i u v H : ℕ}
lemma beyondFork (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (late : d < e i+s) : Beyond w e i d u :=
  ⟨fo.common.flip.sub (by omega),by have := fo.bound; omega⟩
lemma depth_start (g : HardEnd w C) (hit : C.ends w c) :
    depth w C (c-C.len+1) b = depth w C c b := by
  have := g.pos
  have eq : spots w C (c-C.len+1-1) b = spots w C (c-1) b := by
    ext k
    rw [spot,spot]
    refine ⟨?_,fun h => ⟨by have := h.1; omega,h.2⟩⟩
    rintro ⟨lo,p⟩
    refine ⟨?_,p⟩
    by_contra! bad
    have := g.distance p hit (by omega)
    omega
  unfold depth tally
  rw [eq]
lemma Stream.kept (h : Stream w A C R S B M L e)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (hit : C.ends w c) (lo : e i < c)
    (late : c-C.len < e i+s) :
    counts w C e i ≤ counts w C e u + depth w C c (e (i+1)) := by
  have := h.best.apart _ _ (h.step i).start hit
  have := h.best.left.pos
  have cp := beforeCount h.best.toEndPair (h.step i) fo.common.flip
    (c := c-C.len+1) (by omega) (by omega) fo.bound
  rw [depth_start h.best.right hit] at cp
  unfold counts
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sharedLow (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (cd : c < d) (a : Beyond w e i d u)
    (q : Tour w A C (e u) (e (u+1)) b) : w b = 2 := by
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have cp := a.copy (c-e i) (by omega) (by omega)
  rw [show e i+(c-e i) = c by omega,show e u+(c-e i) = b by omega,low] at cp
  exact cp.symm
lemma skipOne (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (r : Slice w C A c d (e (i+1))) (a : Beyond w e i d u) (b : Beyond w e i d v)
    (pos : 0 < counts w C e v) (diff : counts w C e u = counts w C e v + 1) :
    False := by
  obtain ⟨x,q⟩ := h.positive (i := u) (by omega)
  obtain ⟨y,z⟩ := h.positive pos
  have size := (tour_tally q).symm.trans diff
  obtain ⟨t,sl⟩ := split_depth h.best.toLivePair q.back (by omega)
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have := r.next.later
  have := (r.room h.best.toEndPair.flip).1
  have hit := moveEnd a.copy r.next.hit (by omega) (by omega)
  have := sl.next.first _ (by omega) hit
  have copy : Block w w (e u) (e v) (d+1-e i) :=
    fun j lo hi => (a.copy j lo hi).symm.trans (b.copy j lo hi)
  have same := first_overlap h.best.toBestPair q z sl diff copy b.fit (by omega)
  have tail := (sl.suffix (flipStrong h.best) h.actual h.ac h.left q.out).2.2
  have := h.actual.bp
  have := h.base
  have := h.late u
  have := q.out.later
  exact forbid_step h.actual (by omega) sl.next.later (h.sharedLow p low r.next.later a q)
    (tail.flip.sub (le_max_left _ _)) same
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t x y l s k : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j u n : ℕ}
lemma Book.fullEntry (h : Book w A C R S B M L e price Q H)
    (v : Tour w A C (e i) (e (i+1)) c)
    (p : Slice w C A x y (e (i+1))) (cp : Restored w c y k) :
    c-e i ≤ k := by
  have same := (p.suffix (flipStrong h.best) h.actual h.ac h.left v.out).2.2
  apply cp.swapEnds.le (same.sub (le_max_right _ _))
  rw [show c-(c-e i) = e i by omega]
  exact h.lowTour (i := i) (tour_pos v)
namespace Roof
variable (h : Roof w A C R S B M L e price Q H J i j c l)
include h
lemma skipTwo (v : Opening w A C c d t (e (i+1)))
    (a : Beyond w e i d u) (pos : 0 < counts w C e u)
    (two : H = counts w C e u + 2) : False := by
  obtain ⟨b,q⟩ := h.positive pos
  have low := h.sharedLow h.tourW v.low v.first.next.later a q
  have := h.level
  have := depth_step v.first
  have := depth_step v.second
  have dep := (tour_tally q).symm
  change depth w C b (e (u+1)) = counts w C e u at dep
  have same := (depth_eq h.best.toBestPair q.back v.second.piece).mp (by omega)
  have cp := h.best.toBestPair.flip.chain q.back v.second.piece same.le
  have := h.best.right.pos
  have := q.back.1.later
  have eq := cp (b-e (u+1)) (by omega) (by omega)
  rw [show e (u+1)+(b-e (u+1)) = b by omega,
      show e (i+1)+(b-e (u+1)) = t by omega,low,v.high] at eq
  omega
lemma narrow (v : Opening w A C c d t (e (i+1)))
    (a : Beyond w e i d u) (pos : 0 < counts w C e u)
    (lt : counts w C e u < H) : counts w C e u + 3 ≤ H := by
  have := v.second.next.later
  have := v.second.internal
  have self : Beyond w e i d i := ⟨fun _ _ _ => rfl,by omega⟩
  have win := h.winner h.chosen
  have ne : H ≠ counts w C e u+1 :=
    fun eq => h.skipOne h.tourW v.low v.first self a pos (win.trans eq)
  have ne' : H ≠ counts w C e u+2 := h.skipTwo v a pos
  omega
lemma shortSite (v : Opening w A C c d t (e (i+1)))
    (p : Slice w C A x y (e (i+1))) (dep : depth w C y (e (i+1)) = n)
    (lo : 2 ≤ n) (hi : n+3 ≤ H) :
    ∃ u s, 0 < counts w C e u ∧ counts w C e u + 3 ≤ H ∧
      H ≤ counts w C e u + n+1 ∧ Beyond w e i d u ∧
      ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s ∧
      x-C.len < e i+s ∧ e i+s ≤ y-C.len ∧ Restored w c y (y-e i-s) := by
  have first := v.first.next.later
  have := h.level
  have := depth_step v.first
  have := depth_step p
  have dx : d < x := by
    by_contra! bad
    have := (depth_le h.best.toBestPair v.first.piece p.span).mpr (by omega)
    omega
  obtain ⟨a,r,pos,small,fo,_,late,cp⟩ := h.site (by omega) p (by omega)
  have := h.best.right.distance v.first.next.hit p.span.1.fromA dx
  have match_ := beyondFork (d := d) fo (by omega)
  have := (h.tourW.len h.best.toEndPair).1
  have := h.fullEntry h.tourW p cp
  have := h.tourW.out.later
  have := h.kept fo p.span.1.fromA (by omega) late
  have := h.winner h.chosen
  exact ⟨a,r,pos,h.narrow v match_ pos small,by omega,match_,fo,late,by omega,cp⟩
end Roof
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma Roof.five (h : Roof w A C R S B M L e price Q H J i j c l)
    (v : Opening w A C c d t (e (i+1))) : H ≤ 5 := by
  by_contra! large
  have := h.level
  obtain ⟨x,y,_,p,lv⟩ := proper_depth h.best.toLivePair h.tourW.back
    (n := 3) (by omega) (by omega)
  obtain ⟨z,q⟩ := split_depth h.best.toLivePair p.piece (by omega)
  have := depth_step q
  obtain ⟨a,r,pa,fa,ga,ua,fo,_,late,_⟩ := h.shortSite v p lv (by omega) (by omega)
  obtain ⟨b,s,pb,fb,gb,ub,go,early,_,_⟩ :=
    h.shortSite v q (n := 2) (by omega) (by omega) (by omega)
  have ne : counts w C e a ≠ counts w C e b := by
    intro eq
    have same := (h.names a pa).trans ((congrArg Q eq).trans (h.names b pb).symm)
    have := forkUnique (h.relocate fo same (r := b) (t := i) rfl) go
    omega
  exact h.skipOne h.tourW v.low v.first ub ua pa (by omega)
theorem UpperCase.five (h : UpperCase w A C R S B M L e price Q H J) : H ≤ 5 := by
  by_cases small : H < 3
  · omega
  obtain ⟨_,_,_,_,_,_,_,p,v⟩ := h.hasOpening (by omega) 0
  exact p.five v
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def LaterPay (w : Line) (C : Marker) (B b c d t : ℤ) : Prop :=
  ∀ x y l, t < x → ForkAt w C x y c d l → x+l < b →
    ∃ p s f, ReturnPayment w C x y l p s f B ∧ t < x-p ∧ B ≤ x+s-3*p
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y z p s l f r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Book.laterPay (h : Book w A C R S B M L e price Q H) :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = Q H → ∀ c d t,
      Tour w A C (e i) (e (i+1)) c → Opening w A C c d t (e (i+1)) →
      LaterPay w C B (e (i+1)) c d t := by
  obtain ⟨K,_,pay⟩ := h.actual.late_payments (e 0)
  obtain ⟨N,bound⟩ := h.beyond K
  refine ⟨N,?_⟩
  intro i le eq c d t tour o x y l lt fo fit
  have := h.strict.monotone le
  have := h.base
  have := h.late i
  have := tour.out.later
  have := o.first.next.later
  have := o.second.next.later
  obtain ⟨p,s,f,v,late⟩ := pay C _ _ _ _ _ (by omega) (by omega)
    h.best.right h.best.oftenC fo
  exact ⟨p,s,f,v,h.pastHigh eq tour o lt fo fit v late,h.basic.trans late.le⟩
lemma Roof.fourth (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t)
    (third : Slice w C A t x (e (i+1))) :
    ∃ y, Slice w C A x y (e (i+1)) ∧ SameReturn w c d x y := by
  have := o.first.next.later
  have := o.second.next.later
  have lt := third.next.later
  rcases h.challenge h.tourW h.level o.first (by omega) third.piece with same|⟨z,l,fo,fit⟩
  · exact same
  obtain ⟨p,s,f,v,after_,_⟩ := pay _ _ _ lt fo fit
  have := third.next.first _ after_ v.copied.start
  have := v.endpoint.least.1.1
  omega
lemma UpperCase.notFour (h : UpperCase w A C R S B M L e price Q H J) :
    H ≠ 4 := by
  intro four
  obtain ⟨N,pay⟩ := h.laterPay
  obtain ⟨a,b,x,s,y,z,le,v,o⟩ := h.hasOpening (by omega) N
  have := v.level
  have := depth_step o.first
  have := depth_step o.second
  obtain ⟨u,t⟩ := split_depth h.best.toLivePair o.second.piece (by omega)
  obtain ⟨r,q,_⟩ := v.fourth o (pay a le v.chosen x y z v.tourW o) t
  have := depth_step t
  have := depth_step q
  have := depth_pos q.piece
  omega
lemma oneRest (act : Actual w B M) (v : ReturnPayment w C y z l p s f B)
    (fo : ForkAt w C y z c d l) (start : y-p = x)
    (past : NextEnd w C x y) (eq : SameReturn w c d x y)
    (good : B ≤ y+s-3*p) : Restored w x y (2*(y-x)-l) := by
  have old := v.copied.toNextEnd
  rw [start] at old
  have same : f = y := old.unique past
  have tie := v.noSlide fo (Or.inr (by rw [start,same]; exact eq.flip))
  have := v.inside
  have := v.fork.nn
  have := v.endpoint.least.1.1
  rw [show 2*(y-x)-l = x-(y+s-3*p) by omega]
  exact restoreBefore (t := y+s-3*p) act good
    (p := p) (by rw [sub_add_cancel]; exact v.endpoint.least.1)
    (by rw [show y+s-3*p+2*p = y-p+s by omega]; exact v.fork.low)
    (by omega) (by omega) (Or.inl (by omega))
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L b c d t x y z l r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
lemma Roof.fifth (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t)
    (third : Slice w C A t x (e (i+1))) (fourth : Slice w C A x y (e (i+1)))
    (same : SameReturn w c d x y) (one : depth w C y (e (i+1)) = 1) :
    ∃ z l, ForkAt w C y z c d l ∧ y+l < e (i+1) ∧
      Restored w x y (2*(y-x)-l) := by
  have := o.first.next.later
  have := o.second.next.later
  have := third.next.later
  have := fourth.next.later
  rcases h.challenge h.tourW h.level o.first (by omega) fourth.piece with
    ⟨_,p,_⟩|⟨z,l,fo,fit⟩
  · have := depth_step p
    have := depth_pos p.piece
    omega
  obtain ⟨p,s,f,v,past,good⟩ := pay _ _ _ (by omega) fo fit
  have := third.next.first _ past v.copied.start
  have := v.endpoint.least.1.1
  have exact_ : y-p = x := by
    by_contra! ne
    have := fourth.next.first _ (by omega) v.copied.start
    omega
  exact ⟨z,l,fo,fit,oneRest h.actual v fo exact_ fourth.next same good⟩
lemma fifthFork {a f u v : ℤ} (g : BestPair w A C)
    (p : Tour w A C a b c) (q : Tour w A C f u v)
    (o : Opening w A C c d t b)
    (short : LiveSpan w C A x b)
    (sz : depth w C x b = depth w C v u) (same : SameReturn w c d x y)
    (fo : ForkAt w C y z c d l) (fit : y+l < b) :
    ForkAt w A f u a b (d-a+l) := by
  have len := (depth_eq g short q.back).mp sz
  have cp := g.flip.chain short q.back len.le
  have eq := p.out.unique g q.out
  have low := fo.nn
  have up := fo.before
  have lt := p.out.later
  have := o.first.next.later
  have := o.second.internal
  have := o.same.1
  have := same.1
  have := g.right.pos
  have lift (i : ℤ) (lo : c-a ≤ i) (hi : i ≤ d-a+l) :
      w (f+i) = w (x+(i-(c-a))) := by
    have h := cp (f+i-u) (by omega) (by omega)
    rwa [show b+(f+i-u) = x+(i-(c-a)) by omega,show u+(f+i-u) = f+i by omega,eq_comm] at h
  refine ⟨q.step g.toEndPair,p.step g.toEndPair,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i lo hi
    rcases lt_or_ge i (c-a) with before|after_
    · have pr := direct_copy g q.out p.out
      exact pr _ lo (by omega)
    rw [lift i after_ hi.le]
    rcases lt_or_ge i (d-a) with early|late
    · rw [← same.2 (i-(c-a)) (by omega) (by omega),show c+(i-(c-a)) = a+i by omega]
    rw [show x+(i-(c-a)) = y+(i-(d-a)) by omega,
        fo.common (i-(d-a)) (by omega) (by omega),o.same.2 (i-(d-a)) (by omega) (by omega),
        show d+(i-(d-a)) = a+i by omega]
  · rw [lift (d-a+l) (by omega) le_rfl,show x+(d-a+l-(c-a)) = y+l by omega,fo.high]
  rw [show a+(d-a+l) = d+l by omega,← o.same.2 l low (by omega),fo.low]
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d t x y z p q l r s k : ℤ}
lemma shortSquare (g : HardEnd w C) (u : C.ends w t) (v : C.ends w x)
    (tx : t < x) (pos : x-t < y-x) (small : y-x-(x-t) < C.len)
    (cp : Tail w w x y (2*(y-x)-(x-t))) : False := by
  let gap := y-x-(x-t)
  have sq : SqAt w t gap := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    have f := cp (j-x) (by omega) (by omega)
    have h := v.same u (y+(j-x)-x) (by omega) (by omega)
    rw [show x+(j-x) = j by omega] at f
    rw [show x+(y+(j-x)-x) = y+(j-x) by omega,show t+(y+(j-x)-x) = j+gap by omega] at h
    exact f.trans h
  exact small.not_ge (g.hard t u gap sq)
lemma Both.sameRest (h : Both w A C R S B M L)
    (head : Direct w A C a c) (o : Opening w A C c d t b)
    (four : Slice w C A x y b) (same : SameReturn w c d x y) :
    Restored w c y (d-c) := by
  have len := same.1
  have cp := same.2.tail
  rw [show c+(d-c) = d by omega,show x+(d-c) = y by omega] at cp
  have full := putTail cp (o.first.span.1.fromA.same four.span.1.fromA) len le_rfl
  have := h.best.right.pos
  refine (o.exactK.swapEnds.replaceLeft full (by omega) ?_).swapEnds
  intro j _ eq _
  have := (sharpSelf four head (flipStrong h.best) h.actual h.ac h.left eq).1
  omega
lemma Both.threeEnds (h : Both w A C R S B M L)
    (head : Direct w A C a c) (o : Opening w A C c d t b)
    (third : Slice w C A t x b) (four : Slice w C A x y b)
    (same : SameReturn w c d x y)
    (late : t-C.len < d+l) (early : c+l < d)
    (xz : Restored w c x (x-d-l)) (xy : Restored w x y (2*(y-x)-l)) :
    False := by
  have len := same.1
  have len' := o.same.1
  have cy := h.sameRest head o four same
  have cx := cy.swapEnds.carry xy.copy.flip (by omega) xy.low
  have := xz.unique cx.swapEnds
  have eq : l = x-t := by omega
  rw [eq] at xy
  exact shortSquare h.best.right third.span.1.fromA third.next.hit third.next.later (by omega) (by omega) xy.copy
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t r : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {H J i j : ℕ}
lemma Roof.notFive (h : Roof w A C R S B M L e price Q H J i j c r)
    (o : Opening w A C c d t (e (i+1)))
    (pay : LaterPay w C B (e (i+1)) c d t) (size : H = 5) : False := by
  have := h.level
  have := depth_step o.first
  have := depth_step o.second
  obtain ⟨x,third⟩ := split_depth h.best.toLivePair o.second.piece (by omega)
  obtain ⟨y,four,same⟩ := h.fourth o pay third
  have := depth_step third
  have := depth_step four
  obtain ⟨z,l,fo,fit,xy⟩ := h.fifth o pay third four same (by omega)
  obtain ⟨u,s,pos,low,large,_,a,late,_,cx⟩ :=
    h.shortSite o third (n := 2) (by omega) (by omega) (by omega)
  obtain ⟨v,q⟩ := h.positive pos
  have dep : depth w C v (e (u+1)) = counts w C e u := (tour_tally q).symm
  have shift := forkUnique a (fifthFork h.best.toBestPair h.tourW q o third.piece
    (by omega) same fo fit)
  rw [show x-e i-s = x-d-l by omega] at cx
  exact h.threeEnds h.tourW.out o third four same (by omega) fo.before cx xy
theorem UpperCase.notFive (h : UpperCase w A C R S B M L e price Q H J) :
    H ≠ 5 := by
  intro eq
  obtain ⟨N,pay⟩ := h.laterPay
  obtain ⟨a,b,x,s,y,z,le,v,o⟩ := h.hasOpening (by omega) N
  exact v.notFive o (pay a le v.chosen x y z v.tourW o) eq
theorem UpperCase.small (h : UpperCase w A C R S B M L e price Q H J) :
    H = 2 ∨ H = 3 := by
  have := h.two
  have := h.notFour
  have := h.notFive
  have := h.five
  omega
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t x y k b l s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u r n H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma appendSteps (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) x)
    (r : Slice w C A t y (e (i+1))) (dep : depth w C y (e (i+1)) = counts w C e j)
    (cp : Restored w c y k) :
    e (j+1)-e j = e (i+1)-e i-(y-c) ∧
    Restored w (e (j+1)) (e (i+1)) (e (i+1)-y+k) := by
  have first := p.out.unique h.best.toBestPair q.out
  have equal := (depth_eq h.best.toBestPair q.back r.piece).mp
    ((tour_tally q).symm.trans dep.symm)
  have old := h.changeEntry p.out q.out r cp
  have tail := h.best.toBestPair.flip.chain q.back r.piece equal.le
  have := q.back.1.later
  have := h.best.right.pos
  refine ⟨by omega,?_⟩
  rw [← equal]
  exact old.extendRight (tail.sub (by omega)) equal (by omega)
lemma uniformFork (f : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (lo : 0 < n) (hi : counts w C e u = n) (win : spanLabel e i = Q H)
    (a : counts w C e r = n) (b : counts w C e j = H) :
    ForkAt w A (e r) (e (r+1)) (e j) (e (j+1)) s :=
  h.relocate f ((h.atCount hi lo).trans (h.atCount a lo).symm)
    (win.trans (h.atCount b h.pos).symm)
lemma uniformRest (cp : Restored w (e (u+1)) (e (i+1)) k)
    (lo : 0 < n) (lt : n < H) (hi : counts w C e u = n) (win : spanLabel e i = Q H)
    (a : counts w C e r = n) (b : counts w C e j = H) :
    Restored w (e (r+1)) (e (j+1)) k := by
  have := h.winner win
  exact h.switchK (i := u) (j := i) cp (by omega)
    ((h.atCount hi lo).trans (h.atCount a lo).symm) (by omega)
lemma startHigh (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) x)
    (v : LiveSpan w C A t (e (i+1))) (dep : depth w C t (e (i+1)) = counts w C e j)
    (low : w c = 2) (high : w t = 3) :
    ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) (c-e i) := by
  have equal := (depth_eq h.best.toBestPair q.back v).mp
    ((tour_tally q).symm.trans dep.symm)
  have first := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have := p.back.1.later
  have := q.back.1.later
  have := h.best.right.pos
  have tail := h.best.toBestPair.flip.chain q.back v equal.le
  have cp := tail (x-e (j+1)) (by omega) (by omega)
  rw [show e (j+1)+(x-e (j+1)) = x by omega,
    show e (i+1)+(x-e (j+1)) = t by omega,high] at cp
  refine ⟨h.step j,h.step i,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [first]
    exact direct_copy h.best.toBestPair q.out p.out
  · rw [show e j+(c-e i) = x by omega,cp]
  rw [show e i+(c-e i) = c by omega,low]
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {a i j u H J b : ℕ}
namespace UpperCase
variable (h : UpperCase w A C R S B M L e price Q H J)
include h
lemma noCold (two : H = 2) (v : Payment w A C e 1 H b s) : False := by
  obtain ⟨N,go⟩ := h.opening
  obtain ⟨r,le,eq⟩ := h.head N
  have hi := h.winner eq
  obtain ⟨c,q⟩ := h.positive (i := r) (by omega)
  have dep : depth w C c (e (r+1)) = H := (tour_tally q).symm.trans hi
  obtain ⟨d,sl⟩ := split_depth h.best.toLivePair q.back (by omega)
  have := depth_step sl
  obtain ⟨pos,cp,t,_,fo⟩ := h.charge v q.out hi sl.piece (by omega) (by omega)
  have live := h.settledTop.positiveChoice (i := t) (j := r) (by omega) pos fo
  have := h.afterEntry live q fo
  obtain ⟨z,p⟩ := go r le eq c d _ q sl cp (by omega)
  have := depth_step p.second
  have := depth_pos p.second.piece
  omega
lemma noDW (two : H = 2) (v : Pair (spanLabel e) (Q 1) (Q H)) : False := by
  have short := h.order (show 0 < 1 by omega) (show 1 < H by omega) h.valid
  obtain ⟨_,_,path⟩ := h.after_short short v
  obtain ⟨a,l,_,u⟩ := path 0
  exact h.noCold two (b := counts w C e (a+3)) (s := l)
    ⟨a,a+2,a+3,h.identifies (by omega) (by have := h.valid; omega) u.begin_,
      h.winner u.two,rfl,u.fork,u.restore⟩
lemma noDN (two : H = 2) (v : Pair (spanLabel e) (Q 1) (Q (cap w C S))) :
    False := by
  have hi := h.high
  have short := h.order (show 0 < 1 by omega) (show 1 < H by omega) h.valid
  have long := h.order h.pos hi le_rfl
  have self : J < Q 1 := by
    obtain ⟨a,_,x⟩ := h.peak.live 0
    obtain ⟨j,_,y⟩ := h.realize (n := 1) (by omega) (by omega) 0
    rw [← x,← h.atCount y (by omega)]
    exact h.self_short (h.isSelf h.peak x) (by omega)
  have pat : Pattern (Q 1) (Q H) J (Q (cap w C S)) :=
    ⟨short.ne,self.ne',(short.trans long).ne,h.short_self,long⟩
  have start : Often (spanLabel e) (six (Q 1) (Q H) J (Q (cap w C S)) 5) 2 := by
    apply (often_pair v).change
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> rfl
  obtain ⟨z,a,l,p,pre⟩ := h.sixBreak pat (Or.inr rfl) start
  have x : spanLabel e a = Q 1 := (p.copy 0 (by omega)).trans (pre 0 (by omega))
  have y : spanLabel e (a+12) = Q H := (p.copy 12 (by omega)).trans (pre 12 (by omega))
  exact h.noCold two (b := counts w C e (a+18)) (s := l)
    ⟨a,a+12,a+18,h.identifies (by omega) (by omega) x,h.winner y,rfl,p.fork,p.rest⟩
end UpperCase
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i t k H J : ℕ}
lemma Book.lastFresh (h : Book w A C R S B M L e price Q H)
    (live : Often (spanLabel e) y (t+2)) (cheap : Cheapest (spanLabel e) price y (t+1))
    (now : y t = Q k) (pos : 0 < k) (le : k ≤ cap w C S)
    (absent : ∀ j, j < t → y j ≠ y t) (ne : y (t+1) ≠ Q H) :
    ∃ n, k < n ∧ n ≤ cap w C S ∧ y (t+1) = Q n := by
  obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.width
  have := v.positive
  have := v.tag
  have tag : q = 1 ∧ r = 1 := by
    by_contra! bad
    have eq := v.copies h.literal (k := t-q) (by omega) (by omega)
    rw [show t-q+q = t by omega] at eq
    exact absent _ (by omega) eq
  obtain ⟨rfl,rfl⟩ := tag
  have start := h.identifies pos le ((v.agree t (by omega)).trans now)
  have back : a+(t+1)-1 = a+t := by omega
  have rise := h.partial_target v.win (by rw [back,start]; exact pos)
  rw [back,start] at rise
  exact ⟨_,rise,h.count_bound _,(v.agree _ le_rfl).symm.trans (h.names _ (pos.trans rise))⟩
lemma UpperCase.fromD (h : UpperCase w A C R S B M L e price Q H J) (two : H = 2)
    (live : Often (spanLabel e) y (t+2)) (cheap : Cheapest (spanLabel e) price y (t+1))
    (now : y t = Q 1) (absent : ∀ j, j < t → y j ≠ y t) :
    ∃ k, H < k ∧ k < cap w C S ∧ y (t+1) = Q k := by
  have pair := live.pair (i := t) (by omega)
  rw [now] at pair
  have ne : y (t+1) ≠ Q H := by
    intro eq
    rw [eq] at pair
    exact h.noDW two pair
  obtain ⟨k,gt,le,hit⟩ := h.lastFresh live cheap now (by omega)
    (by have := h.valid; omega) absent ne
  have mid : k ≠ H := by
    intro eq
    rw [eq] at hit
    exact ne hit
  have lt : k ≠ cap w C S := by
    intro eq
    rw [hit,eq] at pair
    exact h.noDN two pair
  exact ⟨k,by omega,by omega,hit⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a b i k n H J : ℕ}
def Below (Q : Seq) (H J X : ℕ) : Prop :=
  X = J ∨ ∃ r, 0 < r ∧ r ≤ H ∧ X = Q r
lemma Interior.wordValley (h : Interior w A C R S B M L e price Q H J)
    (live : Often (spanLabel e) y n) (gap : a+2 ≤ b) (fit : b < n)
    (top : y a = Q (cap w C S)) (next : y (a+1) = Q H)
    (small : ∀ i, a < i → i < b → Below Q H J (y i))
    (high : H < k) (le : k ≤ cap w C S) (last : y b = Q k) :
    k = cap w C S := by
  apply h.valley_end high (d := b-a) (by omega)
  intro N
  obtain ⟨u,late,eq⟩ := live N
  refine ⟨u+a,by omega,h.top_count ((eq a (by omega)).trans top),?_,?_,?_⟩
  · rw [Nat.add_assoc,h.winner ((eq (a+1) (by omega)).trans next)]
    exact h.pos
  · rw [Nat.add_assoc,Nat.add_sub_of_le (by omega : a ≤ b)]
    exact h.identifies (h.pos.trans high) le ((eq b fit).trans last)
  intro j pos lim
  rw [Nat.add_assoc]
  have hit := eq (a+j) (by omega)
  rcases small (a+j) (by omega) (by omega) with self|⟨r,p,l,hl⟩
  · rw [h.isSelf h.peak (hit.trans self)]
    exact Nat.zero_le _
  rw [h.identifies p (l.trans h.valid) (hit.trans hl)]
  exact l
lemma Interior.shorterJ (h : Interior w A C R S B M L e price Q H J)
    (pos : 0 < i) (le : i ≤ cap w C S) : J < Q i := by
  obtain ⟨a,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,u⟩ := h.realize pos le 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by omega)
  rwa [x,h.atCount u pos] at lt
theorem UpperCase.notTwo (h : UpperCase w A C R S B M L e price Q H J) : H ≠ 2 := by
  intro two
  have hi := h.high
  obtain ⟨y,v,start,cheap⟩ := (singleton (h.counted (n := 1) (by omega) (by omega))).extend
    h.finite price
  have head : y 0 = Q 1 := start 0 (by omega)
  obtain ⟨u,gt,lt,_⟩ := h.fromD (t := 0) two v cheap head (by intros; omega)
  obtain ⟨b,s,z,pos,sm,_,live,last,pre⟩ := h.egressWord gt lt
  rw [show b = 1 by omega] at last
  obtain ⟨x,f,old,best⟩ := live.extend h.finite price
  have d := (old 18 (by omega)).trans last
  have path (i : ℕ) (bound : i < 18) :
      x i = six (Q u) (Q H) J (Q (cap w C S)) 0 i :=
    (old i (by omega)).trans (pre i bound)
  have unique : ∀ i, i < 18 → x i ≠ x 18 := by
    intro i bound
    have := h.shorterJ (i := 1) (by omega) (by omega)
    have := h.order (i := 1) (by omega) (by omega : 1 < H) h.valid
    have := h.order h.pos gt lt.le
    have := h.order (h.pos.trans gt) lt le_rfl
    rw [path i bound,d]
    unfold six
    split_ifs <;> omega
  obtain ⟨k,big,limit,hit⟩ := h.fromD (t := 18) two f best d unique
  apply limit.ne
  refine h.wordValley f (a := 12) (b := 19) (by omega) (by omega)
    (path 12 (by omega)) (path 13 (by omega)) ?_ big limit.le hit
  intro i lo ub
  rcases (show i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨H,h.pos,le_rfl,path 13 (by omega)⟩
  · exact Or.inr ⟨H,h.pos,le_rfl,path 14 (by omega)⟩
  · exact Or.inl (path 15 (by omega))
  · exact Or.inr ⟨H,h.pos,le_rfl,path 16 (by omega)⟩
  · exact Or.inr ⟨H,h.pos,le_rfl,path 17 (by omega)⟩
  exact Or.inr ⟨1,by omega,by omega,d⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Triad (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β γ : ℤ) : Prop
    extends UpperCase w A C R S B M L e price Q 3 J where
  start : 0 < α
  ab : α < β
  bc : β < γ
  width : α ≤ (Q 2 : ℤ)-Q 1
  firstFork : ∀ u i, counts w C e u = 1 → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) α
  secondFork : ∀ u i, counts w C e u = 2 → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) β
  lastFork : ∀ u i, counts w C e u = cap w C S → counts w C e i = 3 →
    ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) γ
  firstRest : ∀ u i, counts w C e u = 1 → counts w C e i = 3 →
    Restored w (e (u+1)) (e (i+1)) ((Q 3 : ℤ)-β)
  secondRest : ∀ u i, counts w C e u = 2 → counts w C e i = 3 →
    Restored w (e (u+1)) (e (i+1)) ((Q 3 : ℤ)-α)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t l : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J : ℕ}
lemma Roof.triad (h : Roof w A C R S B M L e price Q 3 J i j c l)
    (o : Opening w A C c d t (e (i+1))) :
    Triad w A C R S B M L e price Q J (c-e i) (d-e i) l := by
  have := h.level
  have := depth_step o.first
  have := depth_step o.second
  have := h.high
  obtain ⟨a,_,one⟩ := h.realize (n := 1) (by omega) (by omega) 0
  obtain ⟨b,_,two⟩ := h.realize (n := 2) (by omega) (by omega) 0
  obtain ⟨x,p⟩ := h.positive (i := a) (by omega)
  obtain ⟨y,q⟩ := h.positive (i := b) (by omega)
  have first := h.startHigh h.tourW p o.second.piece (by omega) o.low o.high
  obtain ⟨z,next⟩ := h.best.oftenC.next t
  have left := o.first.next.later
  have second : ForkAt w C t z c d 0 :=
    ⟨⟨next,o.second.next.hit⟩,⟨o.first.next,h.tourW.out.hit⟩,le_rfl,
     by have := next.later; omega,by omega,by intro i lo hi; omega,
     by rw [add_zero,o.high],by rw [add_zero,o.low]⟩
  have dep : depth w C y (e (b+1)) = 2 := (tour_tally q).symm.trans two
  have mid := fifthFork h.best.toBestPair h.tourW q o o.first.piece (by omega)
    o.same second (by have := o.second.internal; omega)
  rw [add_zero] at mid
  have old := h.sameRest h.tourW.out o o.second o.same
  obtain ⟨len1,cp1⟩ := h.appendSteps h.tourW p o.second (by omega) old
  obtain ⟨len2,cp2⟩ := h.appendSteps h.tourW q o.first (by omega) o.exactK
  have prior := h.tourW.out.later
  have := h.fullEntry h.tourW o.first o.exactK
  have := h.early d left.le o.first.piece (by omega)
  have := h.labelSize (h.atCount one (by omega))
  have := h.labelSize (h.atCount two (by omega))
  have := h.labelSize h.chosen
  have := o.same.1
  rw [show e (i+1)-t+(d-c) = (Q 3 : ℤ)-(d-e i) by omega] at cp1
  rw [show e (i+1)-d+(d-c) = (Q 3 : ℤ)-(c-e i) by omega] at cp2
  exact ⟨h.toUpperCase,by omega,by omega,by omega,by omega,
    fun _ _ => h.uniformFork first (by omega) one h.chosen,
    fun _ _ => h.uniformFork mid (by omega) two h.chosen,
    fun _ _ => h.uniformFork h.split (by omega) h.maximal h.chosen,
    fun _ _ => h.uniformRest cp1 (by omega) (by omega) one h.chosen,
    fun _ _ => h.uniformRest cp2 (by omega) (by omega) two h.chosen⟩
theorem UpperCase.triad (h : UpperCase w A C R S B M L e price Q 3 J) :
    ∃ α β γ, Triad w A C R S B M L e price Q J α β γ := by
  obtain ⟨_,_,_,_,_,_,_,v,o⟩ := h.hasOpening le_rfl 0
  exact ⟨_,_,_,v.triad o⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def RangeAt (w : Line) (C : Marker) (S : Row) (e : ℕ → ℤ) (H Y : ℕ) : Prop :=
  ∀ i, spanLabel e i = Y → counts w C e i ≤ H ∨ counts w C e i = cap w C S
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a u t H J : ℕ}
lemma Interior.rangeAt (h : Interior w A C R S B M L e price Q H J)
    (live : Often (spanLabel e) y (t+1)) (gap : 2 ≤ t)
    (top : y 0 = Q (cap w C S)) (next : y 1 = Q H)
    (small : ∀ i, 0 < i → i < t → Below Q H J (y i)) :
    RangeAt w C S e H (y t) := by
  intro i eq
  rcases le_or_gt (counts w C e i) H with le|gt
  · exact Or.inl le
  exact Or.inr (h.wordValley live (a := 0) (b := t) gap (by omega)
    top next small gt (h.count_bound _) (eq.symm.trans (h.names _ (h.pos.trans gt))))
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma classify (scope : RangeAt w C S e 3 (spanLabel e u)) (pos : 0 < counts w C e u)
    (win : counts w C e i = 3)
    (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s) :
    (counts w C e u = 1 ∧ s = α) ∨ (counts w C e u = 2 ∧ s = β) ∨
      (counts w C e u = cap w C S ∧ s = γ) := by
  have range := scope u rfl
  have ne := h.count_diff pos (i := u) (j := i) (by omega) (h.literal.different fo)
  rcases (show counts w C e u = 1 ∨ counts w C e u = 2 ∨
      counts w C e u = cap w C S by omega) with one|two|top
  · exact Or.inl ⟨one,forkUnique fo (h.firstFork _ _ one win)⟩
  · exact Or.inr (Or.inl ⟨two,forkUnique fo (h.secondFork _ _ two win)⟩)
  exact Or.inr (Or.inr ⟨top,forkUnique fo (h.lastFork _ _ top win)⟩)
lemma aboveLow (scope : RangeAt w C S e 3 (spanLabel e u)) (pos : 0 < counts w C e u)
    (small : counts w C e j = 1 ∨ counts w C e j = 2)
    (fo : ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s) :
    counts w C e u = 1 ∧ counts w C e j = 2 ∧ s = α := by
  obtain ⟨a,_,win⟩ := h.head 0
  have ne := h.count_diff pos (i := u) (j := j) (by omega) (h.literal.different fo)
  have ok := h.winner win
  have := h.high
  have := h.ab
  have := h.bc
  rcases small with one|two
  · have := h.classify scope pos ok (forkChain fo (h.firstFork _ _ one ok))
    omega
  have := h.classify scope pos ok (forkChain fo (h.secondFork _ _ two ok))
  omega
lemma noJSource (scope : RangeAt w C S e 3 (spanLabel e u))
    (self : spanLabel e a = J) (small : counts w C e j = 1 ∨ counts w C e j = 2)
    (fo : ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have zero := h.isSelf h.peak self
  have lt : counts w C e a < counts w C e j := by omega
  have := h.restShort lt cp.copy
  have pos := h.settledTop.positiveChoice (i := u) (j := j) (by omega) (by omega) fo
  obtain ⟨_,two,lag⟩ := h.aboveLow scope pos small fo
  obtain ⟨r,_,one⟩ := h.realize (n := 1) (by omega) (by have := h.high; omega) 0
  have mid : counts w C e a < counts w C e r := by omega
  have := h.restShort mid (h.replaceLater cp lt mid).copy
  have := h.labelSize (h.atCount one (by omega))
  have := h.labelSize (h.atCount two (by omega))
  have := h.width
  omega
end Triad
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def HigherAt (w : Line) (A : Marker) (e : ℕ → ℤ) (X Y : ℕ) (δ : ℤ) : Prop :=
  ∃ i j, spanLabel e i = Y ∧ spanLabel e j = X ∧
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ
structure FirstAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq)
    (X Y : ℕ) (δ : ℤ) : Prop where
  rises : HigherAt w A e X Y δ
  least : ∀ Z, HigherAt w A e X Z δ → price Y ≤ price Z
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sameChoice (m : FirstAt w A e price X Y δ) (n : FirstAt w A e price X Z δ) :
    Y = Z := by
  have eq := le_antisymm (m.least _ n.rises) (n.least _ m.rises)
  obtain ⟨i,_,u,_⟩ := m.rises
  obtain ⟨j,_,v,_⟩ := n.rises
  exact u.symm.trans ((h.rank.separates i j (by rw [u,v,eq])).trans v)
lemma firstAt (live : Often (spanLabel e) y (t+1)) (cheap : Cheapest (spanLabel e) price y t)
    (ne : y t ≠ Q H)
    (fixed : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r →
      spanLabel e (a+t-q) = X ∧ s = δ) :
    FirstAt w A e price X (y t) δ := by
  constructor
  · obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid live cheap ne 0
    obtain ⟨eq,rfl⟩ := fixed d
    exact ⟨_,_,d.agree _ le_rfl,eq,d.win.fork⟩
  rintro Z ⟨i,j,top,low,fo⟩
  by_contra! bad
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ :=
    h.rank.bid h.finite off live cheap (i := i) (by rwa [top]) 0
  obtain ⟨eq,lag⟩ := fixed d
  have other := h.relocate fo (r := i) rfl (low.trans eq.symm)
  rw [← lag] at other
  have := forkUnique d.win.fork (forkChain d.initial other)
  have := d.win.pay.shift
  have hi := other.high
  rw [show s = l by omega,d.initial.low] at hi
  omega
lemma singleTag (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B 1 r)
    (diff : y t ≠ y (t+1)) : r = 1 := by
  by_contra ne
  have := d.tag
  exact diff (d.copies h.literal (k := t) (by omega) (by omega))
lemma singleLag (v : Routine w A e price y B (t+2))
    (cmp : y (t+1) = X) (diff : y t ≠ X)
    (rest : ∀ a, spanLabel e a = y t → spanLabel e (a+1) = X →
      Restored w (e (a+1)) (e (a+2)) (2*(X : ℤ)-δ))
    (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B q r) :
    spanLabel e (a+(t+2)-q) = X ∧ s = δ := by
  have := v.localize d
  subst q
  have := h.singleTag d (by rwa [cmp])
  subst r
  have eq := (d.agree (t+1) (by omega)).trans cmp
  have u := rest (a+t) (d.agree _ (by omega)) (by rwa [Nat.add_assoc])
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+(t+2)-1 = a+(t+1) by omega] at cp back ⊢
  rw [← Nat.add_assoc,← Nat.add_assoc] at cp
  have := u.unique cp
  have := h.labelSize eq
  have : e (a+(t+1)+1) = e (a+(t+2)) := by rw [Nat.add_assoc]
  exact ⟨eq,by omega⟩
end Book
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Plain (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Crown w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β
structure ExtendedLow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β δ : ℤ) : Prop
    extends Interior w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β
  lateSplit : (Q 2 : ℤ) < δ+A.len
  inside : δ < (Q 2 : ℤ)
  extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-δ)
  choice : FirstAt w A e price (Q 2) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
theorem Interior.divide (h : Interior w A C R S B M L e price Q 2 J)
    (u : LowCase w A C R S B M L e price Q J α β) :
    Plain w A C R S B M L e price Q J α β ∨
      ∃ d, ExtendedLow w A C R S B M L e price Q J α β d := by
  obtain ⟨x,v,eq,least⟩ := (often_pair h.follows_top).extend h.finite price
  have start : x 0 = Q (cap w C S) := eq 0 (by omega)
  have mid : x 1 = Q 2 := eq 1 (by omega)
  by_cases rep : x 2 = Q 2
  · left
    obtain ⟨i,_,g⟩ := v 0
    have hot := h.top_count (i := i) ((g 0 (by omega)).trans start)
    exact ⟨h.crown_of_double (a := i) (by rw [hot]; exact h.high)
      ((g 1 (by omega)).trans mid) ((g 2 (by omega)).trans rep),u⟩
  obtain ⟨last,a,l,p,d,f,top,win,_,z⟩ := h.top_choice v least start mid rep
  have cp := z.restoreOne h.actual h.basic rfl rfl
  have back := z.back
  have end_ := z.next
  rw [show a+2-1 = a+1 by omega] at cp back end_
  have len := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  have same : p = (Q 2 : ℤ) := by omega
  rw [same] at cp
  have extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
      Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-d) := by
    intro i j hit gt
    have := h.winner win
    have := h.top_count top
    have := h.high
    exact h.switchK (i := a+1) (j := a) cp.swapEnds (by omega)
      (win.trans hit.symm) (by omega)
  have cut := (z.clip.resolve_left (by omega)).2
  refine Or.inr ⟨d,h,u,by omega,by have := z.pay.inside; omega,extra,?_⟩
  rw [← last]
  have routine : Routine w A e price x B 2 := by
    refine ⟨v,least,?_⟩
    intro _ _ _ _ _ _ _ _ b
    have := b.width
    have := b.tag
    have := b.positive
    omega
  have diff : x 0 ≠ Q 2 := by rw [start]; exact (h.order h.pos h.high le_rfl).ne'
  refine h.firstAt v least rep (fun {_ _ _ _ _ _ _ _} b =>
    h.singleLag (t := 0) routine mid diff ?_ b)
  intro i hit small
  exact (extra (i+1) i small (by rw [h.top_count (hit.trans start)]; exact h.high)).swapEnds
lemma Plain.noDW (h : Plain w A C R S B M L e price Q J α β) :
    ¬ Pair (spanLabel e) (Q 1) (Q 2) := by
  intro pair
  obtain ⟨_,_,more⟩ := h.low.viaD pair
  obtain ⟨i,_,d,zero⟩ := more 0
  have := h.winner d.two
  have := h.positiveChoice (i := i+3) (j := i+2) (by omega) h.low.alpha d.fork
  omega
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
structure Duet (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) (δ : ℤ) : Prop
    extends Book w A C R S B M L e price Q H where
  high : H < cap w C S
  inside : δ < (Q H : ℤ)
  extra : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q H : ℤ)-δ)
  choice : FirstAt w A e price (Q H) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
lemma ExtendedLow.duet (h : ExtendedLow w A C R S B M L e price Q J α β δ) :
    Duet w A C R S B M L e price Q 2 δ :=
  ⟨h.toBook,h.high,h.inside,h.extra,h.choice⟩
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma rise (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Often (spanLabel e) y (t+3)) : y (t+2) ≠ Q H := by
  intro eq
  obtain ⟨a,_,g⟩ := v 0
  have src := h.identifies (h.pos.trans high) le ((g t (by omega)).trans hot)
  have win := (g (t+1) (by omega)).trans mid
  have last := (g (t+2) (by omega)).trans eq
  rw [← Nat.add_assoc] at win last
  have := h.winner win
  have cp := h.plateau (i := a+t) (by omega) (win.trans last.symm) (by have := h.pos; omega)
  have := cp.unique (h.extra _ (a+t) win (by omega)).swapEnds
  have := h.labelSize win
  have : e (a+t+1+1) = e (a+t+2) := rfl
  have := h.inside
  omega
lemma takeN (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Routine w A e price y B (t+2)) : y (t+2) = Q (cap w C S) := by
  refine h.sameChoice ?_ h.choice
  have ne := h.rise hot mid high le v.live
  have diff : y t ≠ Q H := by rw [hot]; exact (h.order h.pos high le).ne'
  refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} d =>
    h.singleLag v mid diff ?_ d)
  intro a one two
  have src := h.identifies (h.pos.trans high) le (one.trans hot)
  exact (h.extra _ a two (by omega)).swapEnds
lemma full (d : F3Trace.Window w A e t l p s f B q 1)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  have eq := h.identifies (h.pos.trans h.high) le_rfl cmp
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound t
  omega
lemma takeW (u : Routine w A e price y B (t+2)) (one : y t = Q H)
    (two : y (t+1) = Q (cap w C S)) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner u ne
  have diff : y t ≠ y (t+1) := by rw [one,two]; exact (h.order h.pos h.high le_rfl).ne
  have := h.singleTag b diff
  subst r
  apply h.full b.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,b.agree _ (by omega),two]
end Duet
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
theorem duet : ∃ δ, Duet w A C R S B M L e price Q 1 δ := by
  have hi : 1 < cap w C S := h.cap_two
  have ne : y 2 ≠ Q 1 := by rw [h.again]; exact (h.order h.pos hi le_rfl).ne'
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid h.text3 h.cheap ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once d
  have cmp := d.win.fork
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+2-1 = a+1 by omega] at cmp cp back
  have win := (d.agree 1 (by omega)).trans h.once
  have before := h.peak_count (i := a) ((d.agree 0 (by omega)).trans h.top)
  have size := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  refine ⟨s,h.toBook,hi,by have := d.win.pay.inside; omega,?_,?_⟩
  · intro j k eq gt
    rw [show 2*p-s = 2*(Q 1 : ℤ)-s by omega] at cp
    exact h.switchK (i := a+1) (j := a) cp.swapEnds
      (by rw [h.winner win,before]; exact hi) (win.trans eq.symm)
      (by rw [h.winner win]; exact gt)
  rw [← h.again]
  refine h.firstAt h.text3 h.cheap ne ?_
  intro b j l' p' s' f' q' r' v
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have second := v.win.fork
  rw [show b+2-1 = b+1 by omega] at second ⊢
  exact ⟨(v.agree 1 (by omega)).trans h.once,
    forkUnique second (h.relocate cmp
      ((d.agree 2 le_rfl).trans (v.agree 2 le_rfl).symm)
      ((d.agree 1 (by omega)).trans (v.agree 1 (by omega)).symm))⟩
end Bank
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {i j k m t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma self_clip (p : Payment w A C e k m 0 s) (lt : k < m) : m = k+1 := by
  obtain ⟨i,j,u,left,right,zero,fo,cp⟩ := p
  obtain ⟨x,visit⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,r⟩ := h.zero zero
  have edge := step_of_slice r
  have cross := Edge.of_change visit.out.toChange
  have short := (edge.split_self h.best.toEndPair cross fo).before
  obtain ⟨t,v,dep,limit⟩ := h.exactBoundary (i := i) (j := j) (by omega)
  have cut := (limit _ cp.copy).2
  have start : e j < t := by
    have := h.best.apart _ _ (h.step j).start v.1.fromA
    have := h.best.left.pos
    have := h.best.right.pos
    have := (h.step j).later
    by_contra! bad
    have := v.1.first _ (by omega : t < e j) (h.step j).start
    omega
  have early := visit.out.first _ start v.1.fromA
  have eq : t = x := by
    by_contra! ne
    have := h.best.right.distance visit.out.hit v.1.fromA (by omega)
    omega
  subst t
  have same := (tour_tally visit).trans dep
  exact right.symm.trans (same.trans (by rw [left]))
end Stream
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma escape (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z (t+3))
    (top : z t = Q (cap w C S)) (win : z (t+1) = Q 1)
    (end_ : spanLabel e i = z (t+2))
    (up : price (Q (cap w C S)) < price (z (t+2))) :
    counts w C e i = 0 := by
  obtain ⟨j,_,eq⟩ := h.counted (n := cap w C S) (by have := h.cap_two; omega) le_rfl 0
  rcases h.above_top (i := i) eq (by rwa [eq,end_]) with done|⟨gt,small⟩
  · exact done
  apply False.elim
  apply small.ne
  apply h.basin p mid gt
  intro N
  obtain ⟨a,late,g⟩ := live N
  refine ⟨a+t,by omega,h.peak_count ((g t (by omega)).trans top),?_,?_⟩
  · rw [Nat.add_assoc]
    exact h.winner ((g (t+1) (by omega)).trans win)
  rw [Nat.add_assoc]
  exact h.count_unique ((g (t+2) (by omega)).trans end_.symm)
end Bank
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma test (gt : H < k) (lt : k < cap w C S) (hi : t ≤ 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j%2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,start,pre _ (by omega) (by omega)] at eq
    split at eq
    · exact (h.order (h.pos.trans gt) lt le_rfl).ne eq
    exact (h.order h.pos gt lt.le).ne' eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have top : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.identifies (h.pos.trans h.high) le_rfl cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])
lemma early (gt : H < k) (lt : k < cap w C S) (hi : t < 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j%2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := b.positive
  have := (h.test gt lt hi.le start pre b (by omega)).1
  omega
lemma noEnd (live : Often (spanLabel e) y 7)
    (one : y 1 = Q H) (two : y 2 = Q (cap w C S)) (three : y 3 = Q H)
    (four : y 4 = Q (cap w C S)) (five : y 5 = Q H)
    (six : y 6 = Q (cap w C S)) : False := by
  obtain ⟨a,_,copy⟩ := live 0
  apply h.literal.noCube h.actual h.basic (a+1) 2 (by omega)
  intro i hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact one.trans three.symm
  · exact two.trans four.symm
  · exact three.trans five.symm
  exact four.trans six.symm
end Duet
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
theorem payTwo (gt : H < k) (lt : k < cap w C S) :
    ∃ z a i l p s f, Often (spanLabel e) z 7 ∧ Cheapest (spanLabel e) price z 6 ∧
      z 0 = Q k ∧ z 1 = Q H ∧ z 2 = Q (cap w C S) ∧ z 3 = Q H ∧
      z 4 = Q (cap w C S) ∧ z 5 = Q H ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  obtain ⟨z,live,eq,cheap⟩ := (often_pair (h.follows_high gt lt.le)).walk h.finite price
    (k := 7) (by omega)
  have start : z 0 = Q k := eq 0 (by omega)
  have step (t : ℕ) (lo : 2 ≤ t) (hi : t < 6)
      (pre : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q H) :
      Routine w A e price z B t :=
    ⟨live.shortenWord (by omega),cheap _ lo (by omega),
      fun {_ _ _ _ _ _ _ _} b => h.early gt lt hi start pre b⟩
  have pre : ∀ t, 0 < t → t < 6 → z t = if t%2 = 0 then Q (cap w C S) else Q H := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro lo hi
      by_cases small : t = 1
      · subst t
        exact eq 1 (by omega)
      have old : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q H :=
        fun j pos le => ih j le pos (by omega)
      have v := step t (by omega) hi old
      rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl|rfl|rfl|rfl
      · exact h.takeN (t := 0) start (old 1 (by omega) (by omega)) gt lt.le v
      · exact h.takeW (t := 1) v (old 1 (by omega) (by omega)) (old 2 (by omega) (by omega))
      · exact h.takeN (t := 2) (old 2 (by omega) (by omega)) (old 3 (by omega) (by omega))
          h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have one : z 1 = Q H := pre 1 (by omega) (by omega)
  have two : z 2 = Q (cap w C S) := pre 2 (by omega) (by omega)
  have three : z 3 = Q H := pre 3 (by omega) (by omega)
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q H := pre 5 (by omega) (by omega)
  have least := cheap 6 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live one two three four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,least,?_⟩
  intro a i l p s f q r b
  by_contra! ne
  have := b.positive
  obtain ⟨_,rfl,rfl⟩ := h.test gt lt le_rfl start pre b (by omega)
  exact bad ⟨z,a,i,l,p,s,f,live,least,start,one,two,three,four,five,b⟩
end Duet
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open F1Rows.Projection
structure Gleam (w : Line) (A C : Marker) (L B a d u : ℤ) : Prop where
  hit : C.ends w u
  before : u < a
  prior : ∀ {t b}, L ≤ t → Edge w A C b true t u → b = true ∧ t-C.len < u-d
  exit : ∃ p, ExitAt w a p ∧ 2*B ≤ a-3*p ∧ a-3*p = u-d
def Leg (w : Line) (A C : Marker) (d : ℤ) : Prop :=
  ∀ ⦃a b⦄, Direct w A C a b → b-a = d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b d y f p s : ℤ}
lemma Both.leg (h : Both w A C R S B M L) : ∃ d, Leg w A C d := by
  obtain ⟨a,b,_,u⟩ := direct_exists h.best.toLivePair h.ready
  exact ⟨b-a,fun _ _ r => r.unique h.best.toBestPair u⟩
lemma Both.gleam (h : Both w A C R S B M L) (dur : Leg w A C d)
    (q : ReturnPayment w A a b 0 p 0 f B) (late : L < a-3*p)
    (r : Tour w A C (a-p) f y) : Gleam w A C L B a d (y-2*p) := by
  have size := dur r.out
  have := q.before
  have := q.inside
  have := r.out.later
  have := r.back.1.later
  have := h.base
  have := h.actual.bp
  have restore : Restored w (y-2*p) y d := by
    have cu := q.endpoint.least.1
    have low := q.fork.low
    rw [add_zero] at cu low
    rw [show d = y-2*p-(a-3*p) by omega]
    exact restoreBefore (t := a-3*p) h.actual (by omega) (p := p)
      (by rwa [sub_add_cancel]) (by rwa [show a-3*p+2*p = a-p by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  refine ⟨r.out.hit.transfer restore.copy.flip (by omega),by omega,?_,p,
    by simpa only [add_zero] using q.endpoint,by omega,by omega⟩
  intro t v lt edge
  cases v
  · have z := edge.direct h.ready (lt.trans edge.lt.le)
    have eq := dur z
    have tail := h.best.toBestPair.chain z.span r.out.span (by omega)
    have := h.best.left.pos
    have := restore.le (tail.sub (show d+1 ≤ y-2*p-t+A.len by omega))
      (by rw [show y-(d+1) = a-p-1 by omega]; exact r.out.fromA.low h.best.left)
    omega
  have z : Edge w C A false false t (y-2*p) := edge.flip
  have := (z.suffix h.flip.best h.actual h.ac h.left h.ready.flip lt r.out).2.1
  exact ⟨rfl,by omega⟩
lemma Bright.no_slide (v : Bright w A C L) (h : Both w A C R S B M L)
    (now : Edge w A C false false a b) (q : ReturnPayment w A a b 0 p s f B)
    (late : L < a+s-3*p) : s = 0 ∧ ∃ y, Tour w A C (a-p) f y := by
  have := q.inside
  have := q.fork.nn
  rcases h.casesOf q.copied (by omega) with ⟨_,z⟩|⟨y,r⟩
  · have eq := v.same (by omega) (by omega) now (step_of_slice z)
    have := eq.2 s q.fork.nn (by have := q.fork.bound; omega)
    have := q.fork.high
    have := q.fork.low
    omega
  refine ⟨?_,y,r⟩
  by_contra! bad
  have cp := q.fork.common 0 le_rfl (by omega)
  rw [add_zero,add_zero] at cp
  have := v.high (by omega) now
  have := v.low r.out
  omega
theorem Bright.supply (v : Bright w A C L) (h : Both w A C R S B M L)
    (dur : Leg w A C d) {N : ℤ} (start : L ≤ N) :
    ∃ T, ∀ {a b}, T ≤ a → Edge w A C false false a b →
      ∃ u, N < u ∧ N < u-d ∧ Gleam w A C L B a d u := by
  obtain ⟨T,_,give⟩ := h.actual.late_payments N
  obtain ⟨t,u,lt,m⟩ := direct_exists h.best.toLivePair h.ready
  obtain ⟨c,r⟩ := h.best.oftenA.next t
  refine ⟨max T N,?_⟩
  intro a b la now
  have fork : ForkAt w A a b t c 0 := by
    have := now.lt
    have := r.later
    exact ⟨now.self,⟨r,m.fromA⟩,le_rfl,by omega,by omega,by intro _ l k; omega,
      by rw [add_zero]; exact v.high (by omega) now,by rw [add_zero]; exact v.low m⟩
  obtain ⟨p,s,f,q,late⟩ := give A a b t c 0 (by omega) (h.base.trans lt)
    h.best.left h.best.oftenA fork
  obtain ⟨rfl,y,z⟩ := v.no_slide h now q (by omega)
  have := dur z.out
  have := z.out.later
  exact ⟨_,by omega,by omega,h.gleam dur q (by omega) z⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
def couple (x : ℕ → Bool) (i : ℕ) := (x i,x (i+1))
abbrev glint (x : ℕ → Bool) (i : ℕ) := x i = x (i+1)
def sourceCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)
structure Glow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, Tape w A C e x where
  initial : L ≤ e 0
  signs : ∀ b, Bright w (tag A C b) (tag C A b) L
  lengths : ∀ b, Leg w (tag A C b) (tag C A b) (d (!b))
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v : Bool}
lemma Edge.on_self (h : Edge w A C v v t u) :
    Edge w (tag A C v) (tag C A v) false false t u := by
  cases v
  · exact h
  exact h.flip
lemma Edge.on_turn (h : Edge w A C v (!v) t u) :
    Edge w (tag A C v) (tag C A v) false true t u := by
  cases v
  · exact h
  exact h.flip
lemma bool_other {b c : Bool} (ne : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma late (i : ℕ) : L ≤ e i := h.initial.trans (h.toTape.strict.monotone (Nat.zero_le i))
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.toTape.hit i).low (hard h.best.toEndPair _)
lemma paid_edge (p : glint x i) :
    Edge w (tag A C (x i)) (tag C A (x i)) false false (e i) (e (i+1)) := by
  have u := h.edge i
  unfold glint at p
  rw [← p] at u
  exact u.on_self
lemma free_edge (p : ¬ glint x i) :
    Direct w (tag A C (x i)) (tag C A (x i)) (e i) (e (i+1)) := by
  have u := h.edge i
  rw [bool_other p] at u
  exact u.on_turn.direct (on_side h.toBoth _).ready (h.late _)
lemma spells : Spells w e (couple x) := by
  intro i j eq
  have start : x i = x j := congrArg Prod.fst eq
  have stop : x (i+1) = x (j+1) := congrArg Prod.snd eq
  have mode : glint x i ↔ glint x j := by unfold glint; rw [start,stop]
  by_cases z : glint x i
  · have left := h.paid_edge z
    rw [start] at left
    exact (h.signs _).same (h.late _) (h.late _) left (h.paid_edge (mode.mp z))
  have left := h.free_edge z
  rw [start] at left
  exact direct_same (on_side h.toBoth _).best.toBestPair left
    (h.free_edge (mt mode.mpr z))
lemma free_low (i : ℕ) (p : ¬ glint x j) : Lower w e e i j := by
  exact ⟨le_rfl,by intro _ l r; omega,
    by rw [sub_self,add_zero]; exact (h.signs _).low (h.free_edge p)⟩
lemma differs (ip : 0 < i) (jp : 0 < j)
    (prev : couple x (i-1) = couple x (j-1)) (ne : couple x i ≠ couple x j) :
    (glint x i ∧ Lower w e e i j) ∨ (glint x j ∧ Lower w e e j i) := by
  have start : x (i-1+1) = x (j-1+1) := congrArg Prod.snd prev
  rw [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp] at start
  have bad : x (i+1) ≠ x (j+1) := fun eq => ne (Prod.ext start eq)
  by_cases s : glint x i
  · exact Or.inl ⟨s,h.free_low i (fun z => bad (s.symm.trans (start.trans z)))⟩
  right
  refine ⟨?_,h.free_low j s⟩
  by_contra f
  exact bad ((bool_other s).trans (by rw [start,← bool_other f]))
end Glow
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u a k : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v b : Bool}
lemma prior_side (g : Gleam w (tag A C v) (tag C A v) L B a k u)
    (late : L ≤ t) (q : Edge w A C b (!v) t u) :
    b = !v ∧ t-(tag A C b).len < u-k := by
  cases v
  · obtain ⟨eq,z⟩ := g.prior late q
    rw [eq]
    exact ⟨rfl,z⟩
  obtain ⟨eq,z⟩ := g.prior late q.flip
  have zero : b = false := by cases b <;> simp_all
  rw [zero]
  exact ⟨rfl,z⟩
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma record (lo : e 0 < u) (start : e 0 < u-d (!x i))
    (g : Gleam w (tag A C (x i)) (tag C A (x i)) L B (e i) (d (!x i)) u) :
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have hit : (tag A C (!x i)).ends w u := by rw [neg_tag]; exact g.hit
  obtain ⟨m,eq,label⟩ := h.toTape.cover h.best.toEndPair hit lo.le
  cases m with
  | zero => exact (lo.ne eq).elim
  | succ j =>
    have q := h.edge j
    rw [eq,label] at q
    obtain ⟨side_,bound⟩ := prior_side g (h.late j) q
    have earlier := h.toTape.strict.lt_iff_lt.mp (eq.trans_lt g.before)
    have cut : sourceCut e x d j = u-d (!x i) := by unfold sourceCut; rw [eq,side_]
    refine ⟨j,by omega,side_.trans label.symm,?_,?_⟩
    · rw [cut]
      rcases Nat.eq_zero_or_pos j with z|p
      · rw [z, Nat.zero_sub]
        exact start.le
      have room := space h.best.toEndPair (h.toTape.hit (j-1)) (h.toTape.hit j)
        (h.toTape.strict (by omega))
      exact (room.trans bound.le)
    rw [cut]
    exact g.exit
lemma supply : ∃ n, ∀ i ≥ n, glint x i →
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have give (v : Bool) := (h.signs v).supply (on_side h.toBoth v) (h.lengths v) h.initial
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi p
  have := h.toTape.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  obtain ⟨_,lo,start,g⟩ := ready _ late (h.paid_edge p)
  exact h.record lo start g
theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.supply
  have := h.base
  have := h.initial
  have := h.actual.bp
  have ledger : Ledger w e e (sourceCut e x d) (couple x) (fun _ => ()) (glint x) B n := by
    refine ⟨h.toTape.strict,by omega,h.spells,h.start_low,?_,
      fun _ _ a b => h.differs (by omega) (by omega),?_⟩
    · intro i hi p
      obtain ⟨j,r⟩ := pay i hi p
      exact ⟨j,rfl,r⟩
    intro i j _ _ _ _ _
    refine ⟨by omega,1,by omega,h.start_low i,?_⟩
    intro k lk hk
    rw [show k = -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,h.start_low,h.start_low]
  exact ledger.impossible h.actual
end Glow
theorem no_bright (h : Both w A C R S B M L)
    (p : Bright w A C L) (q : Bright w C A L) : False := by
  obtain ⟨t,r⟩ := h.best.oftenA.next L
  obtain ⟨e,x,eq,_,v⟩ := build (b := false) h.best.toLivePair r.hit
  obtain ⟨a,g⟩ := h.leg
  obtain ⟨c,f⟩ := h.flip.leg
  have z : Glow w A C R S B M L e x (side c a) := by
    refine ⟨h,v,by rw [eq]; exact r.later.le,?_,?_⟩
    · intro b
      cases b
      · exact p
      exact q
    intro b
    cases b
    · exact g
    exact f
  exact z.impossible
theorem both_low (h : Both w A C R S B M L)
    (p : Switches w A C) (q : Switches w C A) : Shadow w A L ∧ Shadow w C L := by
  rcases h.dusk p q with x|x
  · exact ⟨x,h.flip.coupled q p x⟩
  rcases h.flip.dusk q p with y|y
  · exact ⟨h.coupled p q y,y⟩
  exact (no_bright h x y).elim
end Projection
end F1Rows
end OMA.CurlingProof

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace
open OMA.CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {m j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
theorem paid (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (more : 2 < cap w C S) :
    ∃ s, Payment w A C e 2 (cap w C S) 0 s := by
  obtain ⟨δ,d⟩ := h.duet
  obtain ⟨z,a,i,l,P,s,f,v,_,head,_,_,_,top,win,u⟩ :=
    d.payTwo (k := 2) (by omega) more
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have last := h.escape (t := 4) p mid v top win (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  exact ⟨s,a,a+4,a+6,h.identifies (by omega) more.le ((u.agree 0 (by omega)).trans head),
    h.peak_count ((u.agree 4 (by omega)).trans top),last,split,cp⟩
theorem three (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m) :
    cap w C S ≤ 3 := by
  rcases le_or_gt (cap w C S) 2 with le|more
  · omega
  obtain ⟨s,paid⟩ := h.paid p mid more
  exact (h.self_clip paid more).le
end Bank
theorem Both.at_high (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A j m) (one : 2 ≤ j) (mid : 2 ≤ m) :
    ∃ e price Q y, Bank w A C R S B M L e price Q y ∧
      Three w C A (cap w C S) m 1 ∧ cap w C S ≤ 3 := by
  obtain ⟨_,low⟩ := both_low h.flip other sw
  obtain ⟨H,p⟩ := preferred_exists h.flip
  have eq := (p.one_iff h.flip).mpr other
  subst H
  have ref := (v.extend h.flip p mid).promote h.flip (by omega) mid
  obtain ⟨e,r,Q,b⟩ := h.both_sides sw other
  obtain ⟨y,g⟩ := b.bank low ref mid
  exact ⟨e,r,Q,y,g,ref,g.three ref mid⟩
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x y' z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma nw (top : spanLabel e i = Q (cap w C S)) (win : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ := by
  obtain ⟨_,_,a,b,f⟩ := h.choice.rises
  exact h.relocate f (a.trans top.symm) (b.trans win.symm)
lemma afterSecond (win : spanLabel e i = Q 2)
    (p : Slice w C A c d (e (i+1))) : d < e i+δ := by
  have := h.lateSplit
  have := h.labelSize win
  have := p.piece.1.room h.best.toEndPair.flip
  omega
lemma room : 4 ≤ cap w C S := by
  obtain ⟨a,v,_⟩ := h.low.sample
  obtain ⟨b,t,y,u⟩ := h.twin h.peak v
  obtain ⟨r,_,n⟩ := h.counted (h.pos.trans h.high) le_rfl 0
  have nx := h.top_count n
  have win := h.winner v.two
  have fo := h.nw n v.two
  have far := h.afterSecond v.two u.self
  have low := h.lowFirst v.two u.long
  have := h.high
  by_contra! bad
  refine h.skipOne (u := r) (v := a+2) u.long low u.self (beyondFork fo far) ?_
    (by omega) (by omega)
  have := fo.before
  exact ⟨fun _ _ _ => rfl,by omega⟩
lemma second (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ t-e j = d-e i ∧ Tail w w d t (d-e i) := by
  have f := h.nw top win
  have far := h.afterSecond win r
  have := p.out.later
  have := r.next.later
  have := (p.len h.best.toEndPair).1
  have := u.out.unique h.best.toBestPair p.out
  have pick := moveEnd f.common.flip r.next.hit (by omega) far.le
  have nx := (tour_tally u).symm.trans (h.top_count top)
  have := h.high
  obtain ⟨t,s⟩ := split_depth h.best.toLivePair u.back (by omega)
  have short := s.next.first _ (by omega) pick
  have := s.next.later
  have := (u.len h.best.toEndPair).1
  have second := moveEnd f.common s.next.hit (by omega) (by omega)
  have := r.next.first _ (by omega) second
  have eq : t-e j = d-e i := by omega
  have cp := (f.common.flip.sub (show d-e i ≤ δ by omega)).tail
  rw [show e i+(d-e i) = d by omega,show e j+(d-e i) = t by omega] at cp
  exact ⟨t,s,eq,cp⟩
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma entryK (win : spanLabel e i = Q 2)
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1))) :
    Restored w c d (d-e i-α) := by
  obtain ⟨a,_,one⟩ := h.realize (n := 1) (by omega) (by have := h.high; omega) 0
  obtain ⟨y,q⟩ := h.positive (i := a) (by omega)
  have dep := (tour_tally p).symm.trans (h.winner win)
  have := depth_step r
  have eq : counts w C e a = depth w C d (e (i+1)) := by omega
  have := h.winner win
  have cp := h.low.kD (h.atCount one (by omega)) (j := i) (by omega)
  rw [← h.labelSize win] at cp
  exact h.changeEntry q.out p.out r (h.cancelTour q r.piece eq (by omega) cp)
lemma secondK (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ Restored w x t (t-e j-α) := by
  obtain ⟨t,g,len,cp⟩ := h.second win top p r u
  have old := h.entryK win p r
  have bound := (sharpSelf r p.out (flipStrong h.best) h.actual h.ac h.left old.copy.flip).1
  have := (p.len h.best.toEndPair).1
  have := p.out.unique h.best.toBestPair u.out
  have next := old.swapEnds.replaceLeft cp (by omega) (by
    intro k _ eq _
    have := (sharpSelf g p.out (flipStrong h.best) h.actual h.ac h.left eq).1
    omega)
  refine ⟨t,g,?_⟩
  rw [len]
  exact h.changeEntry p.out u.out g next.swapEnds
lemma penultimateK (src : spanLabel e i = Q (cap w C S - 1))
    (top : spanLabel e j = Q (cap w C S)) :
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-α) := by
  have := h.room
  have size := h.identifies (n := cap w C S - 1) (by omega) (by omega) src
  have high := h.top_count top
  obtain ⟨a,_,win⟩ := h.head 0
  have count := h.winner win
  obtain ⟨c,p⟩ := h.positive (i := a) (by omega)
  obtain ⟨x,u⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,q⟩ := h.positive (i := i) (by omega)
  have := (tour_tally p).symm.trans count
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair p.back (by omega)
  obtain ⟨t,g,cp⟩ := h.secondK win top p r u
  have := (tour_tally u).symm.trans high
  have := depth_step g
  have dep : depth w C t (e (j+1)) = counts w C e i := by omega
  have paid := (h.appendSteps u q g dep cp).2
  rwa [show e (j+1)-t+(t-e j-α) = e (j+1)-e j-α by omega] at paid
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma early : β < δ := by
  have := h.lateSplit
  have := h.low.early
  omega
lemma atFirst (top : spanLabel e j = Q (cap w C S))
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  obtain ⟨a,_,win⟩ := h.head 0
  have pair := forkChain fo (h.nw top win)
  rw [min_eq_left (h.low.beta.trans h.early).le] at pair
  exact h.low.selfAt win pair
lemma changeKey (k : FirstAt w A e price (Q (cap w C S)) X α) :
    FirstAt w A e price (Q 2) X α := by
  obtain ⟨i,j,hi,nx,fo⟩ := k.rises
  obtain ⟨a,_,win⟩ := h.head 0
  have early := h.low.beta.trans h.early
  constructor
  · have pay := forkChain fo (h.nw nx win)
    rw [min_eq_left early.le] at pay
    exact ⟨i,a,hi,win,pay⟩
  rintro Z ⟨u,v,x,y,f⟩
  have trail := h.nw nx y
  have := trail.bound
  have := f.before
  refine k.least Z ⟨u,j,x,nx,f.left,trail.left,f.nn,f.bound,by omega,?_,f.high,?_⟩
  · exact f.common.trans (trail.common.flip.sub early.le)
  exact (trail.common _ f.nn early).trans f.low
lemma twoLag (start : y 0 = Q (cap w C S-1)) (four : y 4 = Q (cap w C S))
    (b : Bid w A e (spanLabel e) y a 6 i l p s f B 2 0) :
    s = α ∧ counts w C e (a+6) = 0 := by
  have src : spanLabel e a = Q (cap w C S-1) := (b.agree 0 (by omega)).trans start
  have top := (b.agree 4 (by omega)).trans four
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+6-2 = a+4 by omega] at cp fo
  have := (h.penultimateK src top).unique cp
  have : s = α := by omega
  subst s
  exact ⟨rfl,h.atFirst top fo⟩
lemma firstR :
    ∃ X, OMA.CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q 2) X ∧
      FirstAt w A e price (Q 2) X α ∧ ∀ j, spanLabel e j = X → counts w C e j = 0 := by
  have := h.room
  obtain ⟨z,a,i,l,p,s,f,live,cheap,start,one,two,three,four,five,b⟩ :=
    h.duet.payTwo (k := cap w C S-1) (by omega) (by omega)
  have zero := (h.twoLag start four b).2
  have self (j : ℕ) (x : spanLabel e j = z 6) : counts w C e j = 0 :=
    (h.count_unique (x.trans (b.agree _ le_rfl).symm)).trans zero
  refine ⟨z 6,?_,h.changeKey ?_,self⟩
  · intro N
    obtain ⟨u,le,g⟩ := live N
    exact ⟨u+4,by omega,(g 4 (by omega)).trans four,(g 5 (by omega)).trans five,g 6 (by omega)⟩
  have ne : z 6 ≠ Q 2 := by
    intro eq
    have := h.winner ((b.agree 6 le_rfl).trans eq)
    omega
  refine h.firstAt live cheap ne ?_
  intro u j m p' v g q r d
  have := d.positive
  by_cases small : q = 1
  · subst q
    have tag := h.singleTag (t := 4) d (by rw [four,five]; exact (h.order h.pos h.high le_rfl).ne')
    subst r
    have win : counts w C e (u+6-1) = 2 := by
      rw [show u+6-1 = u+5 by omega]
      exact h.winner ((d.agree 5 (by omega)).trans five)
    have := h.partial_target d.win (by omega)
    have := self _ (d.agree 6 le_rfl)
    omega
  have pre : ∀ k, 0 < k → k < 6 → z k = if k%2 = 0 then Q (cap w C S) else Q 2 := by
    intro k lo hi
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact one
    · exact two
    · exact three
    · exact four
    exact five
  obtain ⟨_,rfl,rfl⟩ := h.duet.test (by omega) (by omega) le_rfl start pre d (by omega)
  exact ⟨by rw [show u+6-2 = u+4 by omega,d.agree _ (by omega),four],(h.twoLag start four d).1⟩
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma takeR (v : Routine w A e price y B (t+3)) (key : FirstAt w A e price (Q 2) X α)
    (low : y t = Q 1) (one : y (t+1) = Q 2) (two : y (t+2) = Q 2) :
    y (t+3) = X := by
  have ne : y (t+3) ≠ Q 2 := by
    intro eq
    obtain ⟨a,_,g⟩ := v.live 0
    apply h.literal.noCube h.actual h.basic (a+(t+1)) 1 (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ((g (t+1) (by omega)).trans one).trans ((g (t+2) (by omega)).trans two).symm
    exact ((g (t+2) (by omega)).trans two).trans ((g (t+3) (by omega)).trans eq).symm
  refine h.sameChoice (h.firstAt v.live v.least ne ?_) key
  intro a i l p s f q r d
  have := v.localize d
  subst q
  have ex := h.localExit d low one two
  exact ⟨by rw [show a+(t+3)-1 = a+(t+2) by omega,d.agree _ (by omega),two],
    (h.low.exitD ex).1⟩
lemma noPartialD (v : F3Trace.Window w A e t l p s f B q 1)
    (d : spanLabel e (t-q) = Q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S) : False := by
  have := h.low.smallCount d
  have rise := h.partial_target v (by omega)
  have hit := (h.rank.lower _ _).mpr ⟨s,v.fork⟩
  rcases scope with small|top
  · rw [h.atCount (i := t) (n := 2) (by omega) (by omega)] at hit
    exact hit.not_ge (h.minimum _)
  obtain ⟨j,_,win⟩ := h.head 0
  have max_ := h.atCount top (h.pos.trans h.high)
  have := forkUnique (h.nw max_ win) (forkChain v.fork (h.low.dw d win))
  have := h.early
  omega
lemma afterWD (v : Routine w A e price y B (t+2)) (scope : RangeAt w C S e 2 (y (t+2)))
    (win : y t = Q 2) (d : y (t+1) = Q 1) : y (t+2) = Q 2 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,u⟩ := h.endWinner v ne
  have := h.singleTag u (by rw [d,win]; exact h.low.shortGap.ne')
  subst r
  exact h.noPartialD u.win (by rw [show a+(t+2)-1 = a+(t+1) by omega,u.agree _ (by omega),d])
    (scope _ (u.agree _ le_rfl))
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingWheel
open CurlingWords CurlingCycle
def track (b : Seq) (n N W D : ℕ) : Seq := fun i =>
  if i = 0 then N else if i = 1 then W else face b n W D (phase n 2 i)
structure Track (b : Seq) (n N W D : ℕ) : Prop where
  plan : Plan b n (if n = 0 then 1 else 0) D W D
  high : W < N
  first : D < N
  away : ∀ i, i ≤ n → b i ≠ N
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma unique (pos : 0 < i) : track b n N W D i ≠ N := by
  rw [track,ite_eq_right pos.ne']
  split
  · exact h.high.ne
  unfold face
  split_ifs with lo
  · exact h.away _ lo
  · exact h.first.ne
  exact h.high.ne
lemma notRun (pos : 0 < i) (hi : i+2 < 3*(n+6)) (x : track b n N W D i = W)
    (u : track b n N W D (i+1) = W) (z : track b n N W D (i+2) = W) : False := by
  by_cases one : i = 1
  · subst i
    have start : track b n N W D 2 = b 0 := by
      rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
        show phase n 2 2 = 0 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
    exact (h.plan.away 0 (by omega)).1 (start.symm.trans u)
  have f (k : ℕ) (lo : i ≤ k) (le : k ≤ i+2) (eq : track b n N W D k = W) :
      phase n 2 k = n+1 ∨ phase n 2 k = n+2 ∨
      phase n 2 k = n+4 ∨ phase n 2 k = n+5 := by
    rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at eq
    have lim : phase n 2 k < n+6 := phase_size (by omega)
    exact h.plan.atW (by omega) eq
  have := f i le_rfl (by omega) x
  have := f (i+1) (by omega) (by omega) u
  have := f (i+2) (by omega) le_rfl z
  have := phase_next (n := n) (show 2 ≤ i by omega) (by omega)
  have := phase_next (n := n) (show 2 ≤ i+1 by omega) (by omega)
  have : phase n 2 (i+1+1) = phase n 2 (i+2) := rfl
  omega
lemma same (pos : 0 < i) (hi : i+q < 3*(n+6)) (ne : track b n N W D i ≠ W)
    (eq : track b n N W D i = track b n N W D (i+q)) (big : 2 ≤ q)
    (fit : 3*q ≤ 3*(n+6)) : q = n+6 := by
  have : i ≠ 1 := by intro hit; subst i; exact ne rfl
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at ne eq
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at eq
  have f : phase n 2 i < n+6 := phase_size (by omega)
  have g : phase n 2 (i+q) < n+6 := phase_size (by omega)
  have := h.plan.same_face (by omega) (by omega) ne eq
  have := phase_at (n := n) (show 2 ≤ i by omega)
  have := phase_at (n := n) (show 2 ≤ i+q by omega)
  omega
end Track
end OMA.CurlingWheel

namespace OMA.CurlingWheel
open CurlingWords CurlingCycle
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma window (stop : t < 3*(n+6)) (test : Test (track b n N W D) t q r) :
    q = n+6 ∧ t+1 = 3*(n+6) ∧ r = 1 ∧ track b n N W D (t-q) = D := by
  have := test.long
  have := test.tag
  have := test.fits
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq : N = track b n N W D (0+q) := test.copies 0 (by omega) (by omega)
    exact h.unique (by omega : 0 < 0+q) eq.symm
  let a := t+1+r-3*q
  have sa : 0 < a := by omega
  have first := test.copies a (by omega) (by omega)
  have second := test.copies (a+1) (by omega) (by omega)
  have step : q = n+6 := by
    by_cases one : track b n N W D a = W
    · by_cases two : track b n N W D (a+1) = W
      · have third := h.notRun sa (by omega) one two
        by_cases eq : q = 2
        · subst q
          exact (third (first.symm.trans one)).elim
        exact h.same (i := a+2) (by omega) (by omega) third
          (test.copies _ (by omega) (by omega)) test.long (by omega)
      exact h.same (by omega) (by omega) two second test.long (by omega)
    exact h.same sa (by omega) one first test.long (by omega)
  refine ⟨step,by omega,by omega,?_⟩
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 (t-q) = n+3 by unfold phase; split_ifs <;> omega,
    ite_eq_right (by omega),ite_eq_left rfl]
omit h in
lemma repeats (pos : 0 < i) (hi : i < 2*(n+6)) :
    track b n N W D i = track b n N W D (i+(n+6)) := by
  by_cases one : i = 1
  · subst i
    change W = track b n N W D (1+(n+6))
    rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
      show phase n 2 (1+(n+6)) = n+5 by unfold phase; split_ifs <;> omega,
      ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold track
  rw [ite_eq_right pos.ne',ite_eq_right one,ite_eq_right (by omega),ite_eq_right (by omega),
    phase_step (by omega) (by omega)]
omit h in
lemma middle : track b n N W D (n+6) = W := by
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 (n+6) = n+4 by unfold phase; split_ifs <;> omega,
    ite_eq_right (by omega),ite_eq_right (by omega)]
end Track
end OMA.CurlingWheel

namespace OMA.CurlingWheel.Track
open CurlingWords
variable {b y : Seq} {n N W D t : ℕ}
lemma look (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (k j : ℕ) (pos : 0 < k) (past : k < t) (fit : j < n+6)
    (step : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
    y (t-k) = face b n W D j := by
  have u := phase_at (n := n) (show 2 ≤ t by omega)
  by_cases one : t-k = 1
  · have jlast : j = n+5 := by omega
    rw [one,prefix_ _ (by omega)]
    change W = face b n W D j
    rw [jlast,face,ite_eq_right (by omega),ite_eq_right (by omega)]
  have early : 2 ≤ t-k := by omega
  have a := phase_at (n := n) early
  have s : phase n 2 (t-k) < n+6 := phase_size (by omega)
  rw [prefix_ _ (by omega),track,ite_eq_right (by omega),ite_eq_right (by omega),
    show phase n 2 (t-k) = j by omega]
lemma read (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (rule : Moves b y n W D t) : y t = track b n N W D t := by
  have large := phase_at (n := n) (show 2 ≤ t by omega)
  have size := phase_size (n := n) (δ := 2) (i := t) (by omega)
  have seen := look lo stop prefix_
  have letter (k j : ℕ) (pos : 0 < k) (past : k < t) (small : j ≤ n)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = b j := by rw [seen k j pos past (by omega) hit,face,ite_eq_left small]
  have low (k j : ℕ) (pos : 0 < k) (past : k < t)
      (fit : n < j ∧ j < n+6 ∧ j ≠ n+3)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = W := by
    rw [seen k j pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_right fit.2.2]
  have middle (k : ℕ) (pos : 0 < k) (past : k < t)
      (hit : n+3+k = phase n 2 t ∨ n+3+k = n+6+phase n 2 t) :
      y (t-k) = D := by
    rw [seen k (n+3) pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_left rfl]
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face]
  rcases Nat.eq_zero_or_pos (phase n 2 t) with z|p
  · rw [ite_eq_left (by omega),z]
    exact rule.dww (by omega) (middle 3 (by omega) (by omega) (by omega))
      (low 2 (n+4) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+5) (by omega) (by omega) (by omega) (by omega))
  by_cases le : phase n 2 t ≤ n
  · rw [ite_eq_left le]
    have step := rule.self (phase n 2 t-1) (by omega) (by omega)
      (letter 1 _ (by omega) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel p] at step
  rw [ite_eq_right le]
  by_cases hit : phase n 2 t = n+3
  · rw [ite_eq_left hit]
    exact rule.jww (by omega) (letter 3 n (by omega) (by omega) le_rfl (by omega))
      (low 2 (n+1) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+2) (by omega) (by omega) (by omega) (by omega))
  rw [ite_eq_right hit]
  rcases (show phase n 2 t = n+1 ∨ phase n 2 t = n+2 ∨
      phase n 2 t = n+4 ∨ phase n 2 t = n+5 by omega) with a|a|a|a
  · exact rule.last (by omega) (letter 1 n (by omega) (by omega) le_rfl (by omega))
  · exact rule.jw (by omega) (letter 2 n (by omega) (by omega) le_rfl (by omega))
      (low 1 (n+1) (by omega) (by omega) (by omega) (by omega))
  · exact rule.wd (by omega) (low 2 (n+2) (by omega) (by omega) (by omega) (by omega))
      (middle 1 (by omega) (by omega) (by omega))
  exact rule.dw (by omega) (middle 2 (by omega) (by omega) (by omega))
    (low 1 (n+4) (by omega) (by omega) (by omega) (by omega))
end OMA.CurlingWheel.Track

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
structure Passage (w : Line) (A C : Marker) (e : ℕ → ℤ) (price Q b : Seq)
    (J n N : ℕ) (α : ℤ) : Prop extends Track b n N (Q 2) (Q 1) where
  finish : b n = J
  key : FirstAt w A e price (Q 2) (b 0) α
  path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1)
  self : ∀ k, k ≤ n → ∀ i, spanLabel e i = b k → counts w C e i = 0
  start : OMA.CurlingWords.Triple (spanLabel e) N (Q 2) (b 0)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
lemma Passage.seed {N : ℕ} (c : Passage w A C e price Q b J n N α) :
    Often (spanLabel e) (track b n N (Q 2) (Q 1)) (2+n+1) := by
  intro m
  obtain ⟨i,le,top,win,start⟩ := c.start m
  have walk (k : ℕ) (hi : k ≤ n) : spanLabel e (i+2+k) = b k := by
    induction k with
    | zero => exact start
    | succ k ih => exact c.path k (by omega) _ (ih (by omega))
  refine ⟨i,le,?_⟩
  intro k hi
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl|rfl|lo
  · exact top
  · exact win
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 k = k-2 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
  have cp := walk (k-2) (by omega)
  rwa [show i+2+(k-2) = i+k by omega] at cp
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma passage : ∃ b n, Passage w A C e price Q b J n (Q (cap w C S)) α := by
  obtain ⟨X,start,key,self⟩ := h.firstR
  obtain ⟨i,_,_,_,hit⟩ := start 0
  obtain ⟨n,x⟩ := h.block h.peak (self _ hit)
  have diff := h.low.shortGap
  have high := h.order h.pos h.high le_rfl
  have plan : Plan (blockWord e (i+2)) n (if n = 0 then 1 else 0) (Q 1) (Q 2) (Q 1) := by
    refine ⟨?_,diff.ne,?_,?_⟩
    · split_ifs
      · exact Or.inl ⟨by omega,rfl,diff.ne⟩
      exact Or.inr ⟨by omega,rfl,rfl⟩
    · intro k le
      have := x.self k le
      change spanLabel e (i+2+k) ≠ Q 2 ∧ spanLabel e (i+2+k) ≠ Q 1
      exact ⟨fun eq => by have := h.winner eq; omega,
        fun eq => by have := h.low.smallCount eq; omega⟩
    intro a b l r same
    change spanLabel e (i+2+a) = spanLabel e (i+2+b) at same
    rcases lt_trichotomy a b with lt|eq|gt
    · exact ((x.before lt r).ne (congrArg price same)).elim
    · exact eq
    exact ((x.before gt l).ne (congrArg price same.symm)).elim
  rw [← hit] at key start
  refine ⟨blockWord e (i+2),n,⟨plan,high,diff.trans high,?_⟩,x.last,key,?_,?_,start⟩
  · intro k le eq
    have := x.self k le
    have := h.top_count (i := i+2+k) eq
    have := h.high
    omega
  · intro k lt j eq
    have ne : spanLabel e (i+2+k) ≠ J :=
      fun bad => (x.before lt le_rfl).ne (congrArg price (bad.trans x.last.symm))
    exact (h.unique_next h.peak (x.self k lt.le) ne eq.symm).symm
  intro k le j eq
  exact (h.count_unique (j := i+2+k) eq).trans (x.self k le)
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma trackSmall (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pos : 0 < k)
    (eq : spanLabel e i = track b n (Q (cap w C S)) (Q 2) (Q 1) k) :
    counts w C e i ≤ 2 := by
  rw [track,ite_eq_right pos.ne'] at eq
  split at eq
  · exact (h.winner eq).le
  unfold face at eq
  split_ifs at eq with lo
  · rw [c.self _ lo i eq]
    omega
  · rw [h.low.smallCount eq]
    omega
  exact (h.winner eq).le
lemma trackScope (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (lo : 2 ≤ t) (live : Often (spanLabel e) y (t+1)) :
    RangeAt w C S e 2 (y t) := by
  intro i eq
  rcases le_or_gt (counts w C e i) 2 with le|gt
  · exact Or.inl le
  right
  apply h.valley_end gt lo
  intro m
  obtain ⟨a,late,g⟩ := live m
  have top : spanLabel e a = Q (cap w C S) := (g 0 (by omega)).trans (pre 0 (by omega))
  have win : spanLabel e (a+1) = Q 2 := (g 1 (by omega)).trans (pre 1 (by omega))
  refine ⟨a,late,h.top_count top,by rw [h.winner win]; omega,
    h.count_unique ((g t (by omega)).trans eq.symm),?_⟩
  intro j pos hi
  exact h.trackSmall c pos ((g j (by omega)).trans (pre j hi))
lemma trackLocal (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (stop : t < 3*(n+6)) (scope : RangeAt w C S e 2 (y t))
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := v.positive
  have test := v.test h.literal (by omega)
  have obs : OMA.CurlingCycle.Test (track b n (Q (cap w C S)) (Q 2) (Q 1)) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← pre k (by omega),← pre (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨size,last,rfl,d⟩ := c.toTrack.window stop obs
  refine h.noPartialD v.win ?_ (scope _ (v.agree _ le_rfl))
  rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega),pre _ (by omega),d]
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma moves (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (v : Routine w A e price y B t) (scope : RangeAt w C S e 2 (y t)) :
    Moves b y n (Q 2) (Q 1) t := by
  have short : b n < Q 2 := by rw [c.finish]; exact h.short_self
  constructor
  · intro k lt le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel]
    intro eq
    obtain ⟨a,_,copy⟩ := v.live 0
    have atK := c.path k lt (a+j) ((copy j (by omega)).trans eq)
    rw [← copy (j+1) (by omega),← Nat.add_assoc]
    exact atK
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel,c.finish]
    exact h.nextGreatest h.peak v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact short)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact h.low.shortGap)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact h.afterWD v scope
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
    rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega,c.finish]
    exact h.low.nextD v
  intro le
  obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
  rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega]
  exact h.takeR v c.key
lemma trackLive (c : Passage w A C e price Q b J n (Q (cap w C S)) α) :
    Often (spanLabel e) (track b n (Q (cap w C S)) (Q 2) (Q 1)) (3*(n+6)) := by
  obtain ⟨z,live,start,cheap⟩ := c.seed.walk h.finite price (k := 3*(n+6)) (by omega)
  apply live.change
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro stop
    by_cases small : t < 2+n+1
    · exact start _ small
    have pre : ∀ k, k < t → z k = track b n (Q (cap w C S)) (Q 2) (Q 1) k :=
      fun k lt => ih _ lt (by omega)
    have seen := live.shortenWord (show t+1 ≤ 3*(n+6) by omega)
    have scope := h.trackScope c pre (by omega) seen
    have v : Routine w A e price z B t :=
      ⟨seen,cheap t (by omega) stop,
        fun {_ _ _ _ _ _ _ _} d => h.trackLocal c pre stop scope d⟩
    exact Track.read (by omega) stop pre (h.moves c v scope)
end ExtendedLow
end OMA.CurlingProof.Alternating

namespace OMA.CurlingSeven
open CurlingWords CurlingCycle
def seven (X W J D N d : ℕ) : Seq := fun i =>
  if i = 0 then X else if (i+d)%7 = 0 then N else if (i+d)%7 = 3 then J
  else if (i+d)%7 = 6 then D else W
structure Rhythm (W J D N : ℕ) : Prop where
  small : J < D
  mid : D < W
  big : W < N
variable {X W J D N d i t q r : ℕ}
lemma repeats (pos : 0 < i) :
    seven X W J D N d i = seven X W J D N d (i+7) := by
  unfold seven
  rw [ite_eq_right pos.ne',ite_eq_right (show i+7 ≠ 0 by omega),show (i+7+d)%7 = (i+d)%7 by omega]
namespace Rhythm
variable (h : Rhythm W J D N)
include h
lemma aligned (pos : 0 < i)
    (eq : seven X W J D N d i = seven X W J D N d (i+q)) :
    q%7 = 0 ∨ ((i+d)%7 ≠ 0 ∧ (i+d)%7 ≠ 3 ∧ (i+d)%7 ≠ 6 ∧
      (i+q+d)%7 ≠ 0 ∧ (i+q+d)%7 ≠ 3 ∧ (i+q+d)%7 ≠ 6) := by
  obtain ⟨_,_,_⟩ := h
  unfold seven at eq
  rw [ite_eq_right pos.ne',ite_eq_right (show i+q ≠ 0 by omega)] at eq
  split_ifs at eq <;> omega
lemma positive (stop : t ≤ 21) (lb : 3*q ≤ t+r)
    (test : Test (seven X W J D N d) t q r) :
    q = 7 ∧ 21 ≤ t+r := by
  have := test.tag
  have := test.long
  let a := t+1+r-3*q
  have one := h.aligned (by omega : 0 < a) (test.copies a (by omega) (by omega))
  have two := h.aligned (by omega : 0 < a+1) (test.copies (a+1) (by omega) (by omega))
  by_cases small : q = 2
  · omega
  have three := h.aligned (by omega : 0 < a+2) (test.copies (a+2) (by omega) (by omega))
  omega
lemma window (stop : t ≤ 21)
    (phase : (d = 0 ∧ W < X ∧ (X ≠ N ∨ t ≤ 7)) ∨ (d = 2 ∧ X = D) ∨ (d = 6 ∧ X ≠ D))
    (test : Test (seven X W J D N d) t q r) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  by_cases lb : 3*q ≤ t+r
  · exact Or.inl (h.positive stop lb test)
  have := test.fits
  have := test.tag
  have := test.long
  have eq := test.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,seven,ite_eq_left rfl,seven,ite_eq_right (show q ≠ 0 by omega)] at eq
  have := h.small
  have := h.mid
  have := h.big
  right
  by_cases fit : 1+q < t
  · have one := h.aligned (by omega : 0 < 1) (test.copies 1 (by omega) fit)
    rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
  rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
end Rhythm
end OMA.CurlingSeven

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
structure Linked (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Plain w A C R S B M L e price Q J α β where
  route : FirstAt w A e price (Q 1) (Q (cap w C S)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α))
  longD : (Q 1 : ℤ) < (Q 2 : ℤ)-α
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma rhythm : Rhythm (Q 2) J (Q 1) (Q (cap w C S)) :=
  ⟨h.shorterJ (by omega) (by have := h.high; omega),h.low.shortGap,h.order h.pos h.high le_rfl⟩
lemma afterWD (v : Routine w A e price y B (t+2))
    (win : y t = Q 2) (d : y (t+1) = Q 1) :
    FirstAt w A e price (Q 1) (y (t+2)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) ∧
    ∃ k, 2 < k ∧ k ≤ cap w C S ∧ y (t+2) = Q k := by
  have ne : y (t+2) ≠ Q 2 := by
    intro hit
    have pair := v.live.pair (i := t+1) (by omega)
    change Pair (spanLabel e) (y (t+1)) (y (t+2)) at pair
    rw [d,hit] at pair
    exact h.noDW pair
  have diff : y t ≠ Q 1 := by rw [win]; exact h.low.shortGap.ne'
  constructor
  · refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} b =>
      h.singleLag v d diff ?_ b)
    intro a one two
    have cp := h.low.kD two (j := a) (by rw [h.winner (one.trans win)]; omega)
    rw [show 2*(Q 1 : ℤ)-(2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) = (Q 2 : ℤ)-α by omega]
    exact cp.swapEnds
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
  have := h.singleTag b (by rwa [d])
  subst r
  have low := h.low.smallCount ((b.agree (t+1) (by omega)).trans d)
  have rise := h.partial_target b.win (by
    rw [show a+(t+2)-1 = a+(t+1) by omega,low]
    omega)
  rw [show a+(t+2)-1 = a+(t+1) by omega,low] at rise
  have eq := (b.agree _ le_rfl).symm.trans (h.names _ (by omega : 0 < counts w C e (a+(t+2))))
  have : counts w C e (a+(t+2)) ≠ 2 := by intro same; rw [same] at eq; exact ne eq
  exact ⟨_,by omega,h.count_bound _,eq⟩
lemma testSeven {d : ℕ} (stop : t ≤ 21)
    (phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1))
    (pre : ∀ k, k < t → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  have test := v.test h.literal big
  apply h.rhythm.window stop phase
  refine ⟨test.tag,test.long,test.fits,?_⟩
  intro k lo hi
  rw [← pre k (by omega),← pre (k+q) hi]
  exact test.copies k lo hi
end Plain
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma openSeven (v : Routine w A e price y B t) (lo : 2 ≤ t) (hi : t ≤ 6)
    (gt : 2 < k) (le : k ≤ cap w C S)
    (pre : ∀ i, i < t → y i = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 i) :
    y t = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 t := by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · refine h.nextW (t := 0) v ?_ (pre 1 (by omega))
    rw [pre 0 (by omega)]
    exact (h.order h.pos gt le).ne'
  · exact h.nextJ (t := 0) v.live gt le (pre 0 (by omega)) (pre 1 (by omega))
      (pre 2 (by omega))
  · exact h.nextGreatest (t := 3) h.peak v (pre 3 (by omega))
  · refine h.nextW (t := 3) v ?_ (pre 4 (by omega))
    rw [pre 3 (by omega)]
    exact h.short_self.ne
  exact h.low.nextD (t := 3) v (pre 3 (by omega)) (pre 4 (by omega)) (pre 5 (by omega))
lemma link : Linked w A C R S B M L e price Q J α β := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair h.follows_top).walk h.finite price (k := 8)
    (by omega)
  let u := seven (Q (cap w C S)) (Q 2) J (Q 1) (Q (cap w C S)) 0
  have easy (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 7) (pre : ∀ i, i < n → z i = u i) :
      Routine w A e price z B n := by
    refine ⟨live.shortenWord (by omega),cheap n lo (by omega),?_⟩
    intro a i l p s f q r b
    by_contra! bad
    have := b.tag
    have := b.positive
    have test := h.testSeven (d := 0) (X := Q (cap w C S)) (by omega)
      (Or.inl ⟨rfl,h.rhythm.big,Or.inr hi⟩) pre b (by omega)
    omega
  have pre : ∀ t, t < 7 → z t = u t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have eq : ∀ k, k < t → z k = u k := fun k lt => ih _ lt (by omega)
      exact h.openSeven (easy t lo hi.le eq) lo (by omega) h.high le_rfl eq
  obtain ⟨route,k,gt,le,last⟩ := h.afterWD (t := 5) (easy 7 (by omega) le_rfl pre)
    (pre 5 (by omega)) (pre 6 (by omega))
  have eq := h.wordValley live (a := 0) (b := 7) (by omega) (by omega)
    (pre 0 (by omega)) (pre 1 (by omega)) (by
      intro i pos hi
      have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
      rw [pre _ hi]
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl
      · exact win
      · exact win
      · exact Or.inl rfl
      · exact win
      · exact win
      exact Or.inr ⟨1,by omega,by omega,rfl⟩) gt le last
  change FirstAt w A e price (Q 1) (z 7) _ at route
  change z 7 = Q k at last
  rw [last,eq] at route
  refine ⟨h,route,?_⟩
  obtain ⟨_,_,_,small,fo⟩ := route.rises
  have := h.labelSize small
  have := fo.before
  omega
end Plain
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nd (n : spanLabel e i = Q (cap w C S)) (d : spanLabel e j = Q 1) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) := by
  obtain ⟨_,_,x,y,v⟩ := h.route.rises
  exact h.relocate v (x.trans n.symm) (y.trans d.symm)
lemma atMax (cmp : spanLabel e j = Q (cap w C S)) (pos : 0 < counts w C e i)
    (scope : counts w C e i ≤ 2 ∨ counts w C e i = cap w C S)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) : False := by
  rcases (show counts w C e i = 1 ∨ counts w C e i = 2 ∨
      counts w C e i = cap w C S by omega) with one|two|top
  · exact forkOpposite fo (h.nd cmp (h.atCount one (by omega)))
  · have := (h.rank.lower j i).mpr ⟨s,fo⟩
    rw [h.atCount two h.pos] at this
    exact this.not_ge (h.minimum j)
  exact h.literal.different fo ((h.atCount top (by omega)).trans cmp.symm)
lemma noN (v : F3Trace.Window w A e t l p s f B q r)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  rcases v.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.fits
    have cp := v.completeFrom h.actual h.basic rfl (u := t-3*q) (by omega)
    have top := h.top_count cmp
    have lt : counts w C e (t-3*q) < counts w C e (t-q) := by
      have := h.count_bound (t-3*q)
      by_contra! ge
      have eq := h.atCount (show counts w C e (t-3*q) = cap w C S by omega)
        (h.pos.trans h.high)
      exact h.literal.extended cp (by have := v.fork.nn; omega) (eq.trans cmp.symm)
    have := h.restShort lt cp.copy
    have := h.high
    exact h.atMax cmp (h.positiveChoice (by omega) (by omega) v.fork) scope v.fork
  exact h.noMax v cmp
lemma noW (v : F3Trace.Window w A e t l p s f B q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q 2) : False := by
  have mid := h.winner cmp
  have := h.partial_target v (by omega)
  have top := h.atCount (show counts w C e t = cap w C S by omega)
    (h.pos.trans h.high)
  obtain ⟨i,_,d⟩ := h.counted (n := 1) (by omega) (by have := h.high; omega) 0
  have := forkUnique v.fork (forkChain (h.nd top d) (h.low.dw d cmp))
  have := h.labelSize cmp
  have := h.low.early
  have := (v.clip.resolve_left (by omega)).2
  have := v.back
  have := v.next
  omega
lemma noAlpha (z : 0 < counts w C e j)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) : False := by
  have pos := h.positiveChoice z h.low.alpha fo
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.positive z
  have := (h.low.location u).2
  have cp := direct_copy h.best.toBestPair u.out v.out α h.low.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
def SevenMode (Q : Seq) (m d X : ℕ) : Prop :=
  (d = 0 ∧ ∃ k, 2 < k ∧ k < m ∧ X = Q k) ∨
  (m = 3 ∧ ((d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1)))
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nextN (v : Routine w A e price y B (t+2)) (u : y t = Q 2) (z : y (t+1) = Q 1) :
    y (t+2) = Q (cap w C S) := h.sameChoice (h.afterWD v u z).1 h.route
lemma laterSeven (v : Routine w A e price y B (t+4))
    (pre : ∀ k, k < t+4 → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k) :
    y (t+4) = seven X (Q 2) J (Q 1) (Q (cap w C S)) d (t+4) := by
  have wn (i : ℕ) (pos : 0 < i) (hi : i < t+4)
      (x : (i+d)%7 ≠ 0) (z : (i+d)%7 ≠ 3) (u : (i+d)%7 ≠ 6) : y i = Q 2 := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right x,ite_eq_right z,ite_eq_right u]
  have max_ (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 0) :
      y i = Q (cap w C S) := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_left x]
  have j (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 3) : y i = J := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right (show (i+d)%7 ≠ 0 by omega),ite_eq_left x]
  have low (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 6) : y i = Q 1 := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right (show (i+d)%7 ≠ 0 by omega),
      ite_eq_right (show (i+d)%7 ≠ 3 by omega),ite_eq_left x]
  rw [seven,ite_eq_right (show t+4 ≠ 0 by omega)]
  split_ifs with x z u
  · exact h.nextN (t := t+2) v (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (low _ (by omega) (by omega) (by omega))
  · exact h.nextJ (t := t+1) v.live h.high le_rfl (max_ _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h.low.nextD (t := t+1) v (j _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rcases (show (t+4+d)%7 = 1 ∨ (t+4+d)%7 = 2 ∨ (t+4+d)%7 = 4 ∨ (t+4+d)%7 = 5
    by omega) with r|r|r|r
  · refine h.nextMax (t := t+2) v ?_ (max_ _ (by omega) (by omega) (by omega))
    rw [low (t+2) (by omega) (by omega) (by omega)]
    exact (h.rhythm.mid.trans h.rhythm.big).ne
  · refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [max_ (t+2) (by omega) (by omega) (by omega)]
    exact h.rhythm.big.ne'
  · exact h.nextGreatest (t := t+3) h.peak v (j _ (by omega) (by omega) (by omega))
  refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [j (t+2) (by omega) (by omega) (by omega)]
  exact h.short_self.ne
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma closedW (src : spanLabel e a = Q 1) (win : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.winner win
  have := cp.unique (h.low.kD src (j := j) (by omega))
  have := h.labelSize win
  have : s = α := by omega
  subst s
  exact h.noAlpha (by omega) fo
lemma closedD (src : spanLabel e a ≠ Q 1) (mid : spanLabel e j = Q 1)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.low.smallCount mid
  have := h.labelSize mid
  rcases lt_trichotomy (counts w C e a) 1 with low|eq|gt
  · have := cp.unique (h.low.kJ (h.sole a (by omega)) (j := j) (by omega))
    have := h.low.span
    have : s = α := by omega
    subst s
    exact h.noAlpha (by omega) fo
  · exact src (h.atCount eq (by omega))
  have := cp.unique (h.low.kD mid gt).swapEnds
  have := fo.nn
  have := h.longD
  omega
lemma smallScope (sm : cap w C S = 3) (n : ℕ) :
    counts w C e n ≤ 2 ∨ counts w C e n = cap w C S := by
  have := h.count_bound n
  omega
lemma lastSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < 21 → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (live : Often (spanLabel e) y 22)
    (b : Bid w A e (spanLabel e) y a 21 i l p s f B 7 0) : False := by
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+21-7 = a+14 by omega] at fo cp
  change Restored w (e (a+1)) (e (a+14+1)) (e (a+14+1)-e (a+14)-s) at cp
  have src : spanLabel e a = X := (b.agree 0 (by omega)).trans (pre 0 (by omega))
  have mid := (b.agree 14 (by omega)).trans (pre 14 (by omega))
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,diff⟩⟩
  · refine h.noN b.win ?_ (by rw [show a+21-7 = a+14 by omega]; exact mid)
    by_cases low : counts w C e (a+21) ≤ 2
    · exact Or.inl low
    right
    refine h.wordValley live (a := 14) (b := 21) (by omega) (by omega)
      (pre 14 (by omega)) (pre 15 (by omega)) ?_ (by omega) (h.count_bound _)
      ((b.agree 21 le_rfl).symm.trans (h.names _ (by omega)))
    intro k pos hi
    have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
    rw [pre _ hi]
    rcases (show k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact win
    · exact win
    · exact Or.inl rfl
    · exact win
    · exact win
    exact Or.inr ⟨1,by omega,by omega,rfl⟩
  · exact h.closedW src mid fo cp
  exact h.closedD (by rwa [src]) mid fo cp
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma partialSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 20 ≤ t) (hi : t ≤ 21)
    (b : Bid w A e (spanLabel e) y a t i l p s f B 7 1) : False := by
  rcases mode with ⟨rfl,_⟩|⟨sm,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · apply h.noHigh b.win (by omega)
    rw [show a+t-7+1 = a+(t-7+1) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+t-7 = a+(t-7) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl <;> rfl
  rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+20-7 = a+13 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  apply h.noHigh b.win (by omega)
  right
  rw [show a+21-7+1 = a+15 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
lemma sevenLocal (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (hi : t ≤ 21) (live : Often (spanLabel e) y (t+1))
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  have phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1) := by
    rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,cases_⟩
    · exact Or.inl ⟨rfl,h.order h.pos gt lt.le,Or.inl ((h.order (h.pos.trans gt) lt le_rfl).ne)⟩
    exact Or.inr cases_
  by_contra! bad
  have := b.positive
  have := b.tag
  rcases h.testSeven hi phase pre b (by omega) with ⟨rfl,lim⟩|⟨rfl,rfl,rfl,rfl⟩
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · have : t = 21 := by omega
      subst t
      exact h.lastSeven mode pre live b
    exact h.partialSeven mode pre (by omega) hi b
  apply h.noMax b.win
  rw [show a+3-2 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma sevenStep (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 2 ≤ t) (v : Routine w A e price y B t) :
    y t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
  by_cases hi : 4 ≤ t
  · obtain ⟨a,rfl⟩ : ∃ a, t = a+4 := ⟨t-4,by omega⟩
    exact h.laterSeven v pre
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨sm,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
  · exact h.openSeven v lo (by omega) gt lt.le pre
  · rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
    · exact h.nextGreatest (t := 1) h.peak v (pre 1 (by omega))
    refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
    rw [pre 1 (by omega)]
    exact h.short_self.ne
  rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
  · change y 2 = Q 2
    by_contra ne
    obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
    apply h.noN b.win (h.smallScope sm _)
    rw [show a+2-1 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
  rw [pre 1 (by omega)]
  exact h.rhythm.big.ne'
lemma sevenBan (mode : SevenMode Q (cap w C S) d X)
    (start : Pair (spanLabel e) X (seven X (Q 2) J (Q 1) (Q (cap w C S)) d 1)) :
    False := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair start).walk h.finite price (k := 22) (by omega)
  have path : ∀ t, t < 22 → z t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have pre : ∀ i, i < t → z i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i :=
        fun i lt => ih _ lt (by omega)
      have seen := live.shortenWord (show t+1 ≤ 22 by omega)
      exact h.sevenStep mode pre lo ⟨seen,cheap t lo hi,
        fun {_ _ _ _ _ _ _ _} b => h.sevenLocal mode pre (by omega) seen b⟩
  obtain ⟨a,_,copy⟩ := live.change path 0
  apply h.literal.noCube h.actual h.basic (a+1) 7 (by omega)
  intro k hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  exact OMA.CurlingSeven.repeats (by omega)
lemma three : cap w C S = 3 := by
  have := h.high
  by_contra! bad
  exact h.sevenBan (d := 0) (X := Q 3) (Or.inl ⟨rfl,3,by omega,by omega,rfl⟩)
    (h.follows_high (n := 3) (by omega) (by omega))
lemma noDJ : ¬ Pair (spanLabel e) (Q 1) J :=
  fun v => h.sevenBan (d := 2) (X := Q 1) (Or.inr ⟨h.three,Or.inl ⟨rfl,rfl⟩⟩) v
lemma beforeN (pair : Pair (spanLabel e) X (Q (cap w C S))) : X = Q 1 := by
  by_contra bad
  exact h.sevenBan (d := 6) (X := X) (Or.inr ⟨h.three,Or.inr ⟨rfl,bad⟩⟩) pair
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma afterJDD (zero : counts w C e i = 0) (x : spanLabel e (i+1) = Q 1)
    (y : spanLabel e (i+2) = Q 1) (pos : 0 < counts w C e (i+3)) : False := by
  have := h.low.smallCount x
  have := h.low.smallCount y
  have span := h.low.span
  have len := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have cp := h.low.kJ (h.sole _ zero) (j := i+1) (by omega)
  rw [show (Q 2 : ℤ)-β = e (i+2)-e (i+1)-α by omega,
    show i+1+1 = i+2 by omega] at cp
  have low := cp.low
  rw [show e (i+2)-(e (i+2)-e (i+1)-α) = e (i+1)+α by omega] at low
  have fit := fitsOfLow h.actual cp.copy cp.pos cp.low
  obtain ⟨b,u⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨d,z⟩ := h.positive pos
  have lt := (h.low.location u).2
  have lim := (h.low.location v).2
  have ap := h.low.alpha
  have next := (direct_copy h.best.toBestPair u.out z.out α ap.le (by omega)).symm.trans low
  have high := h.literal.force h.actual h.basic (s := α) (by omega)
    (by omega : 0 < (1 : ℕ)) (Book.nearTrail (x.trans y.symm)) cp.copy
    (fun k kl kr => direct_copy h.best.toBestPair v.out z.out k kl (by omega)) fit
  rw [show i+3*1 = i+3 by omega,next] at high
  omega
lemma noDD : ¬ Pair (spanLabel e) (Q 1) (Q 1) := by
  intro both
  obtain ⟨n,ok⟩ := h.finite.settled 2
  obtain ⟨a,late,x,y⟩ := both (n+1)
  obtain ⟨i,rfl⟩ : ∃ i, a = i+1 := ⟨a-1,by omega⟩
  change spanLabel e (i+2) = Q 1 at y
  have one := h.low.smallCount x
  rcases lt_trichotomy (counts w C e i) 1 with low|eq|gt
  · have pos : 0 < counts w C e (i+3) := by
      by_contra! bad
      have pair : Pair (spanLabel e) (spanLabel e (i+2)) (spanLabel e (i+3)) :=
        (ok (i+2) (by omega)).pair (i := 0) (by omega)
      rw [y,h.sole (i+3) (by omega)] at pair
      exact h.noDJ pair
    exact h.afterJDD (by omega) x y pos
  · apply h.literal.noCube h.actual h.basic i 1 (by omega)
    intro k hi
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact (h.atCount eq (by omega)).trans x.symm
    exact x.trans y.symm
  have cp := h.plateau (i := i) (by omega) (x.trans y.symm) (by omega)
  have := cp.unique (h.low.kD x gt).swapEnds
  have := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have := h.longD
  omega
lemma afterD (pair : Pair (spanLabel e) (Q 1) X) : X = Q (cap w C S) := by
  obtain ⟨i,_,_,same⟩ := pair 0
  have := h.count_bound (i+1)
  have := h.three
  rcases (show counts w C e (i+1) = 0 ∨ counts w C e (i+1) = 1 ∨
      counts w C e (i+1) = 2 ∨ counts w C e (i+1) = cap w C S by omega) with
    z|d|u|n
  · rw [← same,h.sole _ z] at pair
    exact (h.noDJ pair).elim
  · rw [← same,h.atCount d (by omega)] at pair
    exact (h.noDD pair).elim
  · rw [← same,h.atCount u (by omega)] at pair
    exact (h.noDW pair).elim
  exact same.symm.trans (h.atCount n (by omega))
end Linked
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma threeBound (i : ℕ) : counts w C e i ≤ 3 := (h.count_bound i).trans h.three.le
lemma atN (hit : shade (counts w C e i) = .N) :
    spanLabel e i = Q (cap w C S) := by
  have := shade_many.mp hit
  have := h.three
  have := h.count_bound i
  exact h.atCount (by omega) (by omega)
lemma paired : ∃ n, ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D := by
  obtain ⟨m,ok⟩ := h.finite.settled 2
  obtain ⟨n,late,start⟩ := h.head m
  refine ⟨n,?_⟩
  intro t
  cases t with
  | zero =>
    constructor
    · intro bad
      exact (h.rhythm.big.ne (start.symm.trans (h.atN (i := n) bad))).elim
    rintro ⟨bad,_⟩
    omega
  | succ t =>
    have pair : Pair (spanLabel e) (spanLabel e (n+t)) (spanLabel e (n+t+1)) :=
      (ok (n+t) (by omega)).pair (i := 0) (by omega)
    constructor
    · intro hit
      rw [h.atN (i := n+t+1) hit] at pair
      exact ⟨Nat.succ_pos _,shade_one.mpr (h.low.smallCount (h.beforeN pair))⟩
    rintro ⟨_,hit⟩
    rw [h.low.atD (i := n+t) hit] at pair
    exact shade_many.mpr ((h.top_count (h.afterD pair)).symm ▸ h.high)
lemma four (n : ℕ) (pairs : ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D) :
    F3Trace.Four.Shape w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) β := by
  have old := h.low.codeSmall h.sole h.three.le
  have code : Coding w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) :=
    ⟨⟨fun i => h.step (n+i)⟩,h.best.left,fun i j => old.code (n+i) (n+j)⟩
  have seen (k : ℕ) (pos : 0 < k) (le : k ≤ cap w C S) :
      ∃ t, counts w C e (n+t) = k := by
    obtain ⟨i,hi,x⟩ := h.realize pos le n
    exact ⟨i-n,by rwa [Nat.add_sub_of_le hi]⟩
  refine ⟨code,?_,?_,pairs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨t,hit⟩ := seen 2 h.pos h.valid
    exact ⟨t,shade_two.mpr hit⟩
  · obtain ⟨t,hit⟩ := seen 1 (by omega) (by have := h.high; omega)
    exact ⟨t,shade_one.mpr hit⟩
  · intro i ne
    exact h.lowTour (i := n+i) (Nat.pos_of_ne_zero (fun z => ne (shade_zero.mpr z)))
  · intro i self
    exact h.highJ _ (h.sole _ (shade_zero.mp self))
  · intro i win
    exact h.low.earlyAt win
  · intro i j d u
    exact h.low.forkAtDW d u
  · intro i j top d
    exact ⟨_,h.nd (h.atN top) (h.low.atD d)⟩
  · intro i j cp
    rw [shade_count (h.threeBound _),shade_count (h.threeBound _)]
    by_contra! lt
    exact (lt_irrefl _ (h.restShort lt cp))
  · intro i j top win
    exact (h.higherTail (i := n+j) (j := n+i) (by
      have := shade_many.mp top
      have := shade_two.mp win
      omega)).flip
  · intro i j self win
    have eq := h.low.atW win
    have cp := h.low.kJ (h.sole _ (shade_zero.mp self)) (j := n+j)
      (by rw [h.winner eq]; omega)
    rw [← h.labelSize eq] at cp
    exact cp.copy
  · intro i j big d
    rw [shade_count (h.threeBound _)] at big
    have eq := h.low.atD d
    have cp := h.low.kD eq big
    exact ⟨_,(h.labelSize eq).trans_lt h.longD,cp.copy.flip,cp.left⟩
  intro i j d win
  have eq := h.low.atW win
  have cp := h.low.kD (h.low.atD d) (j := n+j) (by rw [h.winner eq]; omega)
  have lt : e (n+j+1)-e (n+j)-β < (Q 2 : ℤ)-α := by
    rw [h.labelSize eq]
    have := h.low.beta
    omega
  exact ⟨_,lt,cp.copy,cp.low⟩
theorem impossible : False := by
  obtain ⟨n,pair⟩ := h.paired
  exact (h.four n pair).impossible h.actual (h.base.trans (h.late n))
end Linked
theorem Plain.impossible (h : Plain w A C R S B M L e price Q J α β) : False :=
  h.link.impossible
end OMA.CurlingProof.Alternating

namespace OMA.CurlingSix
open CurlingWords CurlingCycle
def mirror (N W J X Z : ℕ) : Seq := fun i =>
  if i = 0 then N else if i < 3 then W else six J W X Z 0 (i-3)
structure Mirror (N W J X Z : ℕ) : Prop where
  small : J < X
  low : J < Z
  first : X < W
  other : Z < W
  diff : X ≠ Z
  high : W < N
variable {N W J X Z i t q r : ℕ}
lemma shift : mirror N W J X Z (i+3) = six J W X Z 0 i := by
  rw [mirror,ite_eq_right (show i+3 ≠ 0 by omega),ite_eq_right (show ¬ i+3 < 3 by omega),
    Nat.add_sub_cancel]
lemma move (lo : 4 ≤ i) : mirror N W J X Z i = mirror N W J X Z (i+6) := by
  obtain ⟨a,rfl⟩ : ∃ a, i = a+3 := ⟨i-3,by omega⟩
  rw [show a+3+6 = a+6+3 by omega,shift,shift]
  exact repeats (by omega)
namespace Mirror
variable (h : Mirror N W J X Z)
include h
lemma below (pos : 0 < i) : mirror N W J X Z i < N := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  unfold mirror six
  split_ifs <;> omega
lemma encode (k : ℕ) :
    (fun u => if u = J then 4 else if u = W then 2 else if u = X then 1 else 3)
      (mirror N W J X Z (k+3)) = six 4 2 1 3 0 k := by
  obtain ⟨a,b,c,d,f,_⟩ := h
  rw [shift]
  have jw := a.trans c
  unfold six
  simp only
  split_ifs <;> omega
lemma window (lo : 7 ≤ t) (hi : t ≤ 21) (u : Test (mirror N W J X Z) t q r) :
    q = 6 ∧ 21 ≤ t+r := by
  have := u.fits
  have := u.long
  have := u.tag
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq : N = mirror N W J X Z (0+q) := u.copies 0 (by omega) (by omega)
    exact (h.below (by omega : 0 < 0+q)).ne' eq
  have v : Test (six 4 2 1 3 0) (t-3) q r := by
    refine ⟨u.tag,u.long,by omega,?_⟩
    intro k left right
    rw [← h.encode k,← h.encode (k+q),show k+q+3 = k+3+q by omega,
      u.copies (k+3) (by omega) (by omega)]
  have pat : Pattern 4 2 1 3 := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have := pat.window (by omega) v
  omega
end Mirror
end OMA.CurlingSix

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords
def Minor (Q : Seq) (X : ℕ) : Prop := X = Q 1 ∨ X = Q 2
def Opposite (Q : Seq) (X Z : ℕ) : Prop :=
  (X = Q 1 ∧ Z = Q 2) ∨ (X = Q 2 ∧ Z = Q 1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ s : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J : ℕ}
lemma Opposite.swap (v : Opposite Q X Z) : Opposite Q Z X :=
  v.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
lemma Opposite.minor (v : Opposite Q X Z) : Minor Q X :=
  v.imp And.left And.left
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma minorCount (v : Minor Q (spanLabel e i)) : counts w C e i = 1 ∨ counts w C e i = 2 := by
  have := h.high
  rcases v with one|two
  · exact Or.inl (h.identifies (by omega) (by omega) one)
  exact Or.inr (h.identifies (by omega) (by omega) two)
lemma minorShort (v : Minor Q X) : X < Q 3 := by
  rcases v with rfl|rfl <;> exact h.order (by omega) (by omega) h.valid
lemma repeatAfter (v : Routine w A e price y B (t+2))
    (scope : RangeAt w C S e 3 (y (t+2)))
    (win : y t = Q 3) (low : Minor Q (y (t+1))) : y (t+2) = Q 3 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := d.copies h.literal (k := t) (by omega) (by omega)
    exact (h.minorShort low).ne (eq.symm.trans win)
  have back : a+(t+2)-1 = a+(t+1) := by omega
  have small := h.minorCount (i := a+(t+2)-1) (by rwa [back,d.agree _ (by omega)])
  have rise := h.partial_target d.win (by omega)
  have gate : RangeAt w C S e 3 (spanLabel e (a+(t+2))) := by rwa [d.agree _ le_rfl]
  have := h.aboveLow gate (by omega) small d.win.fork
  omega
lemma lowTurn (v : Routine w A e price y B (t+3))
    (scope : RangeAt w C S e 3 (y (t+3)))
    (swap : Opposite Q (y t) Z) (one : y (t+1) = Q 3)
    (two : y (t+2) = Q 3) : y (t+3) = Z := by
  have nw : y (t+3) ≠ Q 3 := by
    intro eq
    obtain ⟨a,_,g⟩ := v.live 0
    apply h.literal.noCube h.actual h.basic (a+(t+1)) 1 (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ((g (t+1) (by omega)).trans one).trans ((g (t+2) (by omega)).trans two).symm
    exact ((g (t+2) (by omega)).trans two).trans ((g (t+3) (by omega)).trans eq).symm
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v nw
  have u := h.localExit d rfl one two
  have win := h.winner u.two
  have cp := u.restore
  rw [h.labelSize u.two] at cp
  have lag : (Z = Q 2 ∧ s = β) ∨ (Z = Q 1 ∧ s = α) := by
    have := h.high
    rcases swap with ⟨x,z⟩|⟨x,z⟩
    · have old := h.identifies (n := 1) (by omega) (by omega) (u.begin_.trans x)
      have := cp.unique (h.firstRest _ _ old win)
      exact Or.inl ⟨z,by omega⟩
    have old := h.identifies (n := 2) (by omega) (by omega) (u.begin_.trans x)
    have := cp.unique (h.secondRest _ _ old win)
    exact Or.inr ⟨z,by omega⟩
  have := h.start
  have := h.ab
  have := h.bc
  have pos := h.settledTop.positiveChoice (i := a+t+3) (j := a+t+2)
    (by omega) (by omega) u.fork
  have gate : RangeAt w C S e 3 (spanLabel e (a+t+3)) := by rwa [u.next]
  have data := h.classify gate pos win u.fork
  rw [← u.next]
  rcases lag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact h.atCount (by omega) (by omega)
end Triad
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J q r : ℕ}
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma pattern (v : Opposite Q X Z) : Mirror (Q (cap w C S)) (Q 3) J X Z := by
  have one := h.shorterJ (i := 1) (by omega) (by have := h.high; omega)
  have two := h.shorterJ (i := 2) (by omega) (by have := h.high; omega)
  have lt := h.order (i := 1) (j := 2) (by omega) (by omega) (by have := h.high; omega)
  refine ⟨?_,?_,h.minorShort v.minor,h.minorShort v.swap.minor,?_,h.order h.pos h.high le_rfl⟩
  all_goals rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
lemma mirrorScope (v : Opposite Q X Z) (lo : 7 ≤ t)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (live : Often (spanLabel e) y (t+1)) :
    RangeAt w C S e 3 (y t) := by
  refine h.rangeAt live (by omega) (pre 0 (by omega)) (pre 1 (by omega)) ?_
  intro i left right
  rw [pre _ right]
  have win : Below Q 3 J (Q 3) := Or.inr ⟨3,by omega,le_rfl,rfl⟩
  have low (R : ℕ) (z : Minor Q R) : Below Q 3 J R := by
    rcases z with rfl|rfl
    · exact Or.inr ⟨1,by omega,by omega,rfl⟩
    exact Or.inr ⟨2,by omega,by omega,rfl⟩
  rw [mirror,ite_eq_right left.ne']
  split
  · exact win
  unfold six
  split_ifs
  · exact Or.inl rfl
  · exact low Z v.swap.minor
  · exact low X v.minor
  exact win
lemma mirrorLocal (v : Opposite Q X Z) (lo : 7 ≤ t) (hi : t ≤ 21)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (scope : RangeAt w C S e 3 (y t))
    (d : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := d.positive
  have test := d.test h.literal (by omega)
  have obs : OMA.CurlingCycle.Test (mirror (Q (cap w C S)) (Q 3) J X Z) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k left right
    rw [← pre k (by omega),← pre (k+q) right]
    exact test.copies k left right
  obtain ⟨rfl,bound⟩ := (h.pattern v).window lo hi obs
  have := d.tag
  by_cases part : r = 1
  · subst r
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
    · have self : spanLabel e (a+3) = J := (d.agree 3 (by omega)).trans (pre 3 (by omega))
      have cmp : spanLabel e (a+15) = Z := (d.agree 15 (by omega)).trans (pre 15 (by omega))
      have sm := h.minorCount (i := a+15) (by rw [cmp]; exact v.swap.minor)
      have zero := h.isSelf h.peak self
      have gt := h.partial_many d.win (by omega) (by
        rw [show a+20-6+1 = a+15 by omega]
        omega)
      rw [show a+20+1-3*6 = a+3 by omega] at gt
      omega
    apply h.settledTop.noLater d.win (by omega)
    rw [show a+21-6+1 = a+16 by omega,d.agree _ (by omega),pre _ (by omega)]
    rfl
  have zero : r = 0 := by omega
  subst r
  have : t = 21 := by omega
  subst t
  have cmp : spanLabel e (a+15) = Z := (d.agree 15 (by omega)).trans (pre 15 (by omega))
  have self : spanLabel e (a+3) = J := (d.agree 3 (by omega)).trans (pre 3 (by omega))
  have sm := h.minorCount (i := a+15) (by rw [cmp]; exact v.swap.minor)
  have fo := d.win.fork
  have cp := d.sourceC h.actual h.basic rfl (by omega)
  rw [show a+21-6 = a+15 by omega] at fo cp
  exact h.noJSource (u := a+21) (by rwa [d.agree _ le_rfl]) self sm fo cp
end Triad
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords OMA.CurlingSix
lemma mirrorLate {N W J X Z i : ℕ} (four : 4 ≤ i) :
    mirror N W J X Z i = if i%6 = 0 then X else if i%6 = 3 then Z else W := by
  unfold mirror six
  split_ifs <;> omega
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {i j a t X Z J q r : ℕ}
namespace Triad
variable (h : Triad w A C R S B M L e price Q J α β γ)
include h
lemma mirrorStep (v : Opposite Q X Z) (lo : 7 ≤ t)
    (pre : ∀ k, k < t → y k = mirror (Q (cap w C S)) (Q 3) J X Z k)
    (scope : RangeAt w C S e 3 (y t)) (u : Routine w A e price y B t) :
    y t = mirror (Q (cap w C S)) (Q 3) J X Z t := by
  have one (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i%6 = 0) : y i = X := by
    rw [pre _ hi,mirrorLate le,ite_eq_left r]
  have two (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i%6 = 3) : y i = Z := by
    rw [pre _ hi,mirrorLate le,ite_eq_right (show i%6 ≠ 0 by omega),ite_eq_left r]
  have win (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i%3 ≠ 0) : y i = Q 3 := by
    rw [pre _ hi,mirrorLate le,ite_eq_right (show i%6 ≠ 0 by omega),
      ite_eq_right (show i%6 ≠ 3 by omega)]
  have small (i : ℕ) (le : 4 ≤ i) (hi : i < t) (r : i%3 = 0) : Minor Q (y i) := by
    rcases (show i%6 = 0 ∨ i%6 = 3 by omega) with a|a
    · rw [one i le hi a]
      exact v.minor
    rw [two i le hi a]
    exact v.swap.minor
  rw [mirrorLate (by omega : 4 ≤ t)]
  obtain ⟨k,rfl⟩ : ∃ k, t = k+3 := ⟨t-3,by omega⟩
  split_ifs with x z
  · refine h.lowTurn (t := k) u scope ?_ (win _ (by omega) (by omega) (by omega))
      (win _ (by omega) (by omega) (by omega))
    rw [two k (by omega) (by omega) (by omega)]
    exact v.swap
  · refine h.lowTurn (t := k) u scope ?_ (win _ (by omega) (by omega) (by omega))
      (win _ (by omega) (by omega) (by omega))
    rw [one k (by omega) (by omega) (by omega)]
    exact v
  rcases (show (k+3)%3 = 1 ∨ (k+3)%3 = 2 by omega) with r|r
  · exact h.repeatAfter (t := k+1) u scope (win _ (by omega) (by omega) (by omega))
      (small _ (by omega) (by omega) (by omega))
  exact h.settledTop.nextW (t := k+1) u
    (h.minorShort (small _ (by omega) (by omega) (by omega))).ne
    (win _ (by omega) (by omega) (by omega))
lemma mirrorBan (v : Opposite Q X Z)
    (start : Often (spanLabel e) (mirror (Q (cap w C S)) (Q 3) J X Z) 7) : False := by
  obtain ⟨b,live,agree,cheap⟩ := start.walk h.finite price (k := 22) (by omega)
  have path : ∀ t, t < 22 → b t = mirror (Q (cap w C S)) (Q 3) J X Z t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro hi
      by_cases small : t < 7
      · exact agree _ small
      have pre : ∀ k, k < t → b k = mirror (Q (cap w C S)) (Q 3) J X Z k :=
        fun k lt => ih k lt (by omega)
      have scope := h.mirrorScope v (by omega) pre (live.shortenWord (by omega))
      have local_ : Routine w A e price b B t :=
        ⟨live.shortenWord (by omega),cheap _ (by omega) hi,
          fun {_ _ _ _ _ _ _ _} d => h.mirrorLocal v (by omega) (by omega) pre scope d⟩
      exact h.mirrorStep v (by omega) pre scope local_
  obtain ⟨a,_,copy⟩ := live.change path 0
  apply h.literal.noCube h.actual h.basic (a+4) 6 (by omega)
  intro k hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  exact OMA.CurlingSix.move (by omega)
end Triad
end OMA.CurlingProof.Alternating

namespace OMA.CurlingProof.Alternating
open F1Rows F3Trace OMA.CurlingWords F1Rows.Projection OMA.CurlingSix
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β γ : ℤ} {e : ℕ → ℤ} {price Q : Seq} {H J : ℕ}
theorem Triad.impossible (h : Triad w A C R S B M L e price Q J α β γ) : False := by
  have := h.room
  obtain ⟨b,s,z,pos,small,_,live,last,pre⟩ :=
    h.egressWord (k := 4) (by omega) (by omega)
  have ex : ∃ Z, Opposite Q (Q b) Z := by
    rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
    · exact ⟨Q 2,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨Q 1,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨Z,other⟩ := ex
  apply h.mirrorBan other
  apply (live.shift (i := 12) (k := 7) (by omega)).change
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pre 12 (by omega)
  · exact pre 13 (by omega)
  · exact pre 14 (by omega)
  · exact pre 15 (by omega)
  · exact pre 16 (by omega)
  · exact pre 17 (by omega)
  exact last
theorem UpperCase.impossible (h : UpperCase w A C R S B M L e price Q H J) : False := by
  rcases h.small with two|rfl
  · exact h.notTwo two
  obtain ⟨_,_,_,v⟩ := h.triad
  exact v.impossible
theorem Both.onlyLow (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : ¬ Switches w C A) :
    ∃ e price Q J α β, Interior w A C R S B M L e price Q 2 J ∧
      LowCase w A C R S B M L e price Q J α β := by
  obtain ⟨f,p,U,j,alt⟩ := h.interior sw other
  refine ⟨f,p,U,j,?_⟩
  rcases alt with low|⟨_,v⟩
  · exact low
  exact v.impossible.elim
end OMA.CurlingProof.Alternating
