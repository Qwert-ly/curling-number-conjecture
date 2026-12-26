module

public import Curling.FirstRise

@[expose] public section

/-!
# Eliminating the maximal preferred return

The extremal branch requires comparisons with shifted copies. The intermediate price order and numerical order are kept separate.

Proof credit: @Qwert-ly.
-/

/- Excluding a preferred return of maximal length -/

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma joint_dead (row : BaseRow w C e B M z m)
    (cut : (∀ i, z < weight e i → InitialList w A C S z (weight e i)) ∨ CheapEnd w A C S e (weight e n))
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (gate : Gate w C f O) (lt : weight e a < z)
    (od : SuffixAt w f O (incoming w A C S (weight e a)) (S.span+(u-(e n-p+s)))) :
    False := by
  have fork := h.clipped_fork win fo (by rwa [tag])
  rw [tag] at fork
  unfold TripFork at fork
  have two := ForkList.two fork (h.key_step key kb)
  have small := h.higher win
  obtain ⟨d,hi,ak⟩ := h.upper_split gate win
  obtain ⟨k,lo⟩ := h.lower_split gate row.toPreferred (i:=n-q) rfl
    (small.trans lowerY) fork.outer
  have known : Known w f (token w A C S z (countOf w A C S (weight e (n-q))-1)) := by
    have := fork.short
    have := fork.pos
    rw [← tag] at *
    exact h.knownA i _ (by omega)
  have x : binary w A C
      (token w A C S z (countOf w A C S (weight e (n-q))-1))
      (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1))
      (countOf w A C S z) := by
    intro m l
    unfold token
    rw [self_shift fork.bigger.le]
    exact two m l
  refine h.max_case row cut lowerY gate known lo hi x rfl fork.pos fork.middle rfl key kb fork.short ?_
  have lower : countOf w A C S (weight e a) < countOf w A C S z := by
    rw [←tag,h.count_lt,tag]
    exact lt
  have hit := x (countOf w A C S z-countOf w A C S (weight e a)-1)
    (by have := h.count_pos a; omega)
  rw [← incoming_eq lower] at hit
  rw [← h.suffix_unique ak (h.partial_k gate win)] at od
  rcases hit with eq|eq
  · exact Or.inl (by rwa [eq] at od)
  exact Or.inr (by rwa [eq] at od)
end ATape
theorem Stream.noMaximum (h : Stream w A C R S B M L e) (row : BaseRow w C e B M z z) :
    False := by
  obtain ⟨f,a⟩ := h.tape
  obtain ⟨_,_,_,q,clip,key⟩ := h.topJoint row
  have kb := (row.keyLow key).2
  have lower := (row.clipLow clip).2
  obtain ⟨n,_,_,_,_,win,rfl,rfl,i,tag,fo⟩ := clip
  obtain ⟨O,gate⟩ := a.gate_exists
  have lt := h.secondLt win (u:=n+1-3*q) (by have := win.fits; omega)
  exact a.joint_dead row (Or.inl fun i l => (l.not_ge (row.top i)).elim) win tag fo key kb lower
    gate (lt.trans_le (row.top _)) (a.partial_k gate win)
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectedBound (pick : Selection w C e B 1 (weight e i) t (weight e n))
    (main : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) s)
    (act : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j) : j ≤ s := by
  by_contra! bad
  have cmp : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) s := by
    refine ⟨h.step _,h.step _,main.nn,by have := act.before; omega,main.before,?_,
      (act.common _ main.nn bad).symm.trans main.high,main.low⟩
    intro x l r
    exact (act.common _ l (r.trans bad)).symm.trans (main.common _ l r)
  obtain ⟨m,g,eq⟩ := pick
  have f := h.moveFork act (x:=m) (y:=b) eq.symm rfl
  obtain ⟨p,u,r,q,win,tag,_⟩ := g.unique _ _ f (h.forkPrice cmp).le
  have := win.pay.shift
  have := forkUnique (h.moveFork win.fork eq tag) main
  omega
lemma pickedOne (pr : Preferred w C e z) (ne : y ≠ z)
    (u : Follower (weight e) (price w C e B) t y) :
    Selection w C e B 1 t t y := by
  let a (i : ℕ) := if i = 0 then t else y
  have pair : Often (weight e) a 2 := by
    intro k
    obtain ⟨i,l,x,r⟩ := u.seen k
    refine ⟨_,l,?_⟩
    intro j z
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact x
    exact r
  have best : Cheapest (weight e) (price w C e B) a 1 := by
    intro c seen
    apply u.least c
    intro k
    obtain ⟨i,l,x,r⟩ := seen k
    exact ⟨i,l,x 0 (by decide),r⟩
  obtain ⟨_,_,g⟩ := h.chooseWord pair best 0
  apply h.bySlot pr g (show a 1 ≠ z from ne)
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have sq : q = 1 := by omega
  have sr : r = 1 := by omega
  subst q r
  exact g.oneSlot (by decide) rfl
lemma clipEnd (d : F3Trace.Window w C e n j p s u B q 1)
    (bound : ∀ b k, ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) k → k ≤ s) :
    CheapEnd w A C S e (weight e n) := by
  intro i b k x eq f last
  have le := bound b k (h.moveFork f eq rfl)
  have l := h.moveFork d.fork (x:=i) (y:=n-q) eq.symm rfl
  have sm := h.higher d
  rw [←eq] at sm
  obtain ⟨y,t,c,a⟩ := h.layout.split (h.step (n-q)) (h.step i)
    (h.late _) (h.late _) (h.less sm) l.common.flip
  have last' : y ≤ x := by
    by_contra! bad
    have := last.last _ bad a
    have := h.layout.best.right.pos
    omega
  omega
theorem clipFloor (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (best : (∃ a, Key w C e B z a (weight e n)) ∨
      Follower (weight e) (price w C e B) (weight e (n-q)) (weight e n)) :
    z ≤ weight e (second n q) := by
  have proper : CheapEnd w A C S e (weight e n) := by
    apply h.clipEnd win
    intro c k act
    rcases best with ⟨a,d⟩|follow
    · obtain ⟨i',tag',p'⟩ := h.keyedSplit d row.toPreferred act
      have := forkUnique (h.moveFork p' (x:=n) (y:=i) rfl (tag'.trans tag.symm)) fo
      have := win.pay.shift
      omega
    exact h.selectedBound (h.pickedOne row.toPreferred lowerY.ne follow) win.fork act
  obtain ⟨f,tape⟩ := h.tape
  obtain ⟨O,gate⟩ := tape.gate_exists
  exact le_of_not_gt fun bad => tape.joint_dead row (Or.inr proper) win tag fo key kb lowerY gate
    bad (tape.partial_k gate win)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}
def WithSecond (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z n i : ℕ) :=
  ∃ j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    n + 1 = i + 3 * q ∧ weight e (second n q) = z
def SameSecond (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) :=
  ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 1 →
    weight e n = m → weight e (second n q) = z
lemma FinalPair.tag (d : FinalPair w C e B M z m)
    (win : F3Trace.Window w C e n j p s f B q r) (top : weight e n = m) :
    r = 1 ∧ weight e (n - q) = z := by
  obtain ⟨cmp,late⟩ := d.clip _ _ _ win.fork top
  rw [win.back,← win.next] at late
  rcases win.clip with ⟨_,bad⟩|⟨yes,_⟩
  · omega
  exact ⟨yes,cmp⟩
lemma FinalPair.keyLow (d : FinalPair w C e B M z m) (k : Key w C e B z a b) :
    Low (weight e) z b := by
  obtain ⟨i,g,rfl⟩ := k
  refine ⟨d.toBaseRow.present i,?_⟩
  rcases lt_or_gt_of_ne g.high with lt|gt
  · exact lt
  obtain ⟨l,j,fork⟩ := g.existsFork
  obtain ⟨p,s,f,q,r,win⟩ := g.offer _ _ fork
  have := (d.tag win (d.above _ gt)).1
  have := (g.only _ _ _ _ _ _ win).1
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sourceMax (d : FinalPair w C e B M z m) (g : WithSecond w C e B z n i) :
    i ≤ n ∧ weight e i = m := by
  obtain ⟨_,_,_,_,_,win,rel,eq⟩ := g
  have := win.pos
  exact ⟨by omega,d.above _ (lt_of_eq_of_lt eq.symm (h.secondLt win rel))⟩
theorem exhaustSecond (d : FinalPair w C e B M z m) (lt : z < m)
    (same : SameSecond w C e B z m) :
    ∃ N, ∀ n i, N ≤ n → WithSecond w C e B z n i → weight e n = m := by
  obtain ⟨K,off⟩ := h.offers
  let pay (n : ℕ) := weight e n = m ∨ ∃ i, WithSecond w C e B z n i
  have need (n : ℕ) (late : K ≤ n) (paid : pay n) : ∃ i, WithSecond w C e B z n i := by
    rcases paid with top|edge
    · obtain ⟨i,j,_,fork⟩ := h.againstPreferred d.toBaseRow.toPreferred (n := n) (by omega)
      obtain ⟨p,s,f,q,r,win⟩ := off n late i j fork
      obtain ⟨rfl,_⟩ := d.tag win top
      have := win.fits
      exact ⟨n + 1 - 3 * q,j,p,s,f,q,win,by omega,same _ _ _ _ _ _ win top⟩
    exact edge
  have back (n i : ℕ) (_ : K ≤ n) (_ : pay n) (g : WithSecond w C e B z n i) :
      i ≤ n ∧ pay i :=
    ⟨(h.sourceMax d g).1,Or.inl (h.sourceMax d g).2⟩
  have unique (a b i : ℕ) (_ : K ≤ a) (_ : K ≤ b) (_ : pay a) (_ : pay b)
      (u : WithSecond w C e B z a i) (v : WithSecond w C e B z b i) : a = b := by
    obtain ⟨_,_,_,_,_,x,l,eq⟩ := u
    obtain ⟨_,_,_,_,_,y,r,hit⟩ := v
    exact h.partUnique x y l r (eq.trans hit.symm)
  obtain ⟨N,all⟩ := OMA.CurlingFlow.saturation pay (WithSecond w C e B z) need back unique
  refine ⟨N,?_⟩
  intro n i late edge
  obtain ⟨_,_,_,g⟩ := all n late (Or.inr ⟨i,edge⟩)
  exact (h.sourceMax d g).2
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}
structure LastPair (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FinalPair w C e B M z m where
  lt : z < m
  block : ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 0 →
    weight e (n - q) = m → False
  coupled : ∀ n j p s f q i b, F3Trace.Window w C e n j p s f B q 1 →
    weight e i = z → ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    Key w C e B z (weight e (n - q)) b → b < z → weight e n < z →
    weight e (second n q) = z ∧ SameSecond w C e B z m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lastReg (d : FinalPair w C e B M z m) (r : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ OMA.CurlingWords.Pair (weight e) z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular d.toBaseRow.toPreferred r.1.2 r.2
  refine ⟨b,d.keyLow key,?_,key⟩
  intro T
  obtain ⟨i,l,_,_,first,last⟩ := word T
  exact ⟨i + 2,by omega,first,last⟩
lemma lastKeys (d : FinalPair w C e B M z m)
    (all : ∀ a, Low (weight e) z a → Reg (weight e) z a) (l : Low (weight e) z b) :
    ∃ a, Key w C e B z a b := by
  classical
  have next (i : ℕ) (ok : Low (weight e) z i) :
      ∃ j, Low (weight e) z j ∧ Key w C e B z i j := by
    obtain ⟨j,lo,_,key⟩ := h.lastReg d (all i ok)
    exact ⟨j,⟨lo,key⟩⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u v eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j v).2
  obtain ⟨k,o,gap⟩ := perm.lap l
  have key := (hg _ (gap.stays (k - 1))).2
  rw [gap.prev] at key
  exact ⟨_,key⟩
theorem lastIrr (d : LastPair w C e B M z m) : ∃ t, Irr (weight e) z t := by
  by_contra bad
  have all (a : ℕ) (l : Low (weight e) z a) : Reg (weight e) z a :=
    ⟨l,Classical.byContradiction fun no => bad ⟨a,l,no⟩⟩
  have extra (N : ℕ) : SameSecond w C e B z m ∧
      ∃ n i, N ≤ n ∧ weight e n < z ∧ WithSecond w C e B z n i := by
    obtain ⟨n,j,p,s,f,q,r,late,lt,win,test⟩ := h.need d.toFinalPair N
    have one : r = 1 := by
      by_contra no
      have := win.small
      have top := d.above _ (test.resolve_left no)
      obtain rfl : r = 0 := by omega
      exact d.block _ _ _ _ _ _ win top
    subst r
    obtain ⟨_,key⟩ := h.lastKeys d.toFinalPair all ⟨d.toBaseRow.present n,lt⟩
    obtain ⟨i,tag,fo⟩ := h.keyedSplit key d.toBaseRow.toPreferred win.fork
    obtain ⟨b,lo,_,k⟩ := h.lastReg d.toFinalPair
      (all _ ⟨d.toBaseRow.present _,(h.higher win).trans lt⟩)
    obtain ⟨sec,same⟩ := d.coupled _ _ _ _ _ _ _ _ (actualSplit win) tag fo k lo.2 lt
    have := win.fits
    exact ⟨same,n,n + 1 - 3 * q,late,lt,j,p,s,f,q,win,by omega,sec⟩
  obtain ⟨N,covers⟩ := h.exhaustSecond d.toFinalPair d.lt (extra 0).1
  obtain ⟨n,i,late,lt,edge⟩ := (extra N).2
  exact (lt.trans d.lt).ne (covers n i late edge)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n q t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wheelKey (d : LowWheel w C e B M z m t y k g s) :
    ∃ b, Key w C e B z t b ∧ b < z := by
  obtain ⟨last,full⟩ := h.wheelEntry d
  obtain ⟨x,o,agree,least⟩ := full.extend h.finite (price w C e B)
  obtain ⟨a,_,c⟩ := h.chooseWord o least 0
  have sz := d.route.size
  have low := d.jump.irr.1.2
  have change : t ≠ roll z s t k := by omega
  have mid : x (2 * k) = z := by
    rw [agree _ (by omega),show 2 * k = k + k by omega,d.route.repeats _ _ (by omega),last]
  have prev : x (2 * k - 1) = z := by
    rw [agree _ (by omega),show 2 * k - 1 = k - 1 + k by omega,d.route.repeats _ _ (by omega)]
    exact (d.route.lastPair _).1
  have less := h.wordOrder o (2 * k - 2) 1 (by decide) (by omega) (by
    intro i l u
    rw [show i = 1 by omega,show 2 * k - 2 + 1 = 2 * k - 1 by omega,
      show 2 * k - 1 + 1 = 2 * k by omega,prev,mid])
  rw [show 2 * k - 2 + 1 = 2 * k - 1 by omega,prev,
    show 2 * k - 2 = 3 * k - 2 - k by omega,d.earlier agree (i := 3 * k - 2) (by omega) (by omega)] at less
  rw [show 2 * k - 1 = 3 * k - 1 - k by omega,d.earlier agree (i := 3 * k - 1) (by omega) (by omega)] at prev
  have ne : x (3 * k) ≠ z := by
    intro eq
    have cp (i : ℕ) (le : i ≤ 3 * k) : x i = roll z s t i := by
      rcases le.eq_or_lt with rfl|lt
      · rw [eq,show 3 * k = 2 * k + k by omega,d.route.repeats _ _ (by omega)]
        exact mid.symm.trans (agree _ (by omega))
      exact agree _ lt
    have bad := h.wordOrder o 1 k (by omega) (by omega) (by
      intro i l r
      rw [cp _ (by omega),cp _ (by omega),show 1 + k + i = 1 + i + k by omega,
        d.route.repeats _ _ (by omega)])
    rw [cp 1 (by omega),cp (1 + k) (by omega),d.route.repeats _ _ (by omega)] at bad
    exact lt_irrefl _ bad
  have target : x (3 * k) < z := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact lt
    have top := h.wheelTop d o low.le agree (by omega) gt
    have tr := o.triple (i := 3 * k - 2) (by omega)
    rw [show 3 * k - 2 + 1 = 3 * k - 1 by omega,show 3 * k - 2 + 2 = 3 * k by omega,
      prev,top] at tr
    exact False.elim (h.beforeLast d.rise tr less)
  have high : weight e (a + 3 * k) ≠ z := by rwa [c.text _ le_rfl]
  refine ⟨x (3 * k),⟨a + 3 * k,⟨high,d.rise.row.sample,c.offers,?_,
    h.preferredFork d.rise.row.toPreferred high⟩,c.text _ le_rfl⟩,target⟩
  intro j p u f q r win
  have long : 2 ≤ q := by
    have := win.pos
    by_contra no
    obtain rfl : q = 1 := by omega
    rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have := (h.localFull c win).2.1
      omega
    have := (h.localPart c win).2.1
    omega
  obtain ⟨_,eq,zero⟩ := h.wheelLong d c o low.le change agree le_rfl (fun _ => last) win long
  subst q
  rw [show a + 3 * k - k = a + 2 * k by omega,show a + 3 * k - 3 * k = a + 0 by omega,
    c.text (2 * k) (by omega),c.text 0 (by omega)]
  exact ⟨zero,mid,agree 0 (by omega)⟩
theorem noLowJump (d : FirstRise w C e B M z m m) (p : JumpTo w C e B z t y) : False := by
  obtain ⟨_,_,_,wheel⟩ := h.lowWheel d p
  obtain ⟨_,key,kb⟩ := h.wheelKey wheel
  obtain ⟨n,_,_,_,_,win,rfl,rfl,_,tag,fo⟩ := p.pay.pay
  have le := h.clipFloor d.row win tag fo key kb p.target.1.2 (Or.inr p.choice)
  exact p.irr.1.2.not_ge (by simpa [second] using le)
theorem noLastPair (d : FirstRise w C e B M z m m) (row : LastPair w C e B M z m) : False := by
  obtain ⟨t,irr⟩ := h.lastIrr row
  obtain ⟨y,f,rfl|pay⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact irr.2 f.seen
  rcases lt_or_gt_of_ne (h.first_le pay).2.2 with lt|gt
  · exact h.noLowJump d (h.jumpLow d irr f pay lt)
  obtain ⟨i,_,_,hit⟩ := f.seen 0
  have eq := hit.symm.trans (row.above _ (lt_of_lt_of_eq gt hit.symm))
  exact h.noEarlyPay pay irr.1.2 (by rw [eq]; exact d.pick.late)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}
structure EndRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FirstRise w C e B M z m m where
  block : ¬ Triple (weight e) z z m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma entryLow (d : EndRise w C e B M z m) (e' : DoubleExit (weight e) z m i n) :
    ∃ k, Reg (weight e) z k ∧ OMA.CurlingWords.Pair (weight e) k m := by
  have := e'.len
  have tr := d.row.triple (i + (n - 2))
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,
    show i + (n - 2) + 2 = i + n by omega,e'.top] at tr
  have hi := e'.small (n - 2) (by omega)
  have lo : weight e (i + (n - 1)) < z := by
    refine lt_of_le_of_ne (e'.small _ (by omega)) ?_
    intro hit
    rw [hit] at tr
    rcases hi.eq_or_lt with eq|lt
    · rw [eq] at tr
      exact d.block tr
    exact h.beforeLast d.toFirstRise tr lt
  have pair : OMA.CurlingWords.Pair (weight e) (weight e (i + (n - 1))) m :=
    (threeOften tr).pair (i := 1) (by decide)
  have seen := d.row.present (i + (n - 1))
  refine ⟨_,⟨⟨seen,lo⟩,?_⟩,pair⟩
  obtain ⟨b,f,rfl|p⟩ := h.firstFollower d.row.toPreferred seen
  · exact f.seen
  exact False.elim ((h.dearJump d.toFirstRise p lo).not_ge (f.least _ pair))
lemma alternateKey (d : FirstRise w C e B M z m m)
    (g : Chosen w C e B x a 6) (o : Often (weight e) x 7)
    (one : x 1 = m) (two : x 2 = z) (three : x 3 = m) (four : x 4 = z) (five : x 5 = m) :
    Key w C e B z (x 0) (x 6) := by
  have := d.lt
  have high : weight e (a + 6) ≠ z := by
    rw [g.text _ le_rfl]
    intro eq
    exact h.stopSix o (by omega) (by omega) (by omega) (by omega)
  refine ⟨a + 6,⟨high,d.row.sample,g.offers,?_,h.preferredFork d.row.toPreferred high⟩,
    g.text _ le_rfl⟩
  intro j p s f q r win
  have := win.pos
  have := win.small
  have := g.fit _ _ _ _ _ _ win
  rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl|rfl|rfl
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 4 = x 5 := (h.localFull g win).2.1
      omega
    have bad : x 5 < x 4 := (h.localPart g win).2.2 (by decide)
    omega
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [show a + 6 - 2 = a + 4 by omega,show a + 6 - 3 * 2 = a + 0 by omega]
      exact ⟨rfl,(g.text 4 (by decide)).trans four,g.text 0 (by decide)⟩
    have bad : x 5 < x 1 := (h.chosenPaid g win (by decide)).partialSource rfl (by decide)
    omega
  have bad : x 1 = x 4 := (h.chosenTest g win (by decide)).copies 1 (by omega) (by decide)
  omega
theorem keyAfterMax (d : FirstRise w C e B M z m m)
    (p : OMA.CurlingWords.Pair (weight e) k m) (lo : k < z) :
    ∃ b, OMA.CurlingWords.Pair (weight e) m b ∧ Key w C e B z k b := by
  obtain ⟨x,o,c,least⟩ := (twoOften p).walk h.finite (price w C e B) (k := 7) (by decide)
  have h0 : x 0 = k := c 0 (by decide)
  have h1 : x 1 = m := c 1 (by decide)
  have := d.lt
  obtain ⟨_,_,g2⟩ := h.chooseWord (o.shortenWord (k := 3) (by decide)) (least 2 le_rfl (by decide)) 0
  have h2 := h.localBase d.row.toPreferred g2 g2.twoLocal
    (show x 0 ≠ x 1 by omega) (show z < x 1 by omega)
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 (by decide) (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide) (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨u,_,g5⟩ := h.chooseWord (o.shortenWord (k := 6) (by decide)) (least 5 (by decide) (by decide)) 0
  have loc : LocalOnly w C e B (u + 5) := by
    intro _ _ _ _ q r win
    have := win.pos
    by_contra ne
    obtain ⟨rfl,rfl⟩ := h.fiveLong g5 (by omega) (by omega) win (by omega)
    have bad : x 4 < x 0 := (h.chosenPaid g5 win (by decide)).partialSource rfl (by decide)
    omega
  have h5 := h.nextUp d g5 loc (by decide) (show z < x 3 by omega) h4
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 6 (by decide) (by decide)) 0
  have key := h.alternateKey d g o h1 h2 h3 h4 h5
  rw [h0] at key
  refine ⟨x 6,?_,key⟩
  rw [← h5]
  exact o.pair (i := 5) (by decide)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n t u v y z : ℕ}
structure HighJump (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  high : z < y
  low : y < m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstMiddle (d : FirstRise w C e B M z m m) (low : t < z)
    (p : FirstPay w C e B z t y) : y < m := by
  obtain ⟨i,_,_,_,_,_,_,hit,_⟩ := p.pay
  refine lt_of_le_of_ne (hit.ge.trans (d.row.top _)) ?_
  intro eq
  exact h.noEarlyPay p low (by rw [eq]; exact d.pick.late)
lemma highJump (d : FirstRise w C e B M z m m) (irr : Irr (weight e) z t) :
    ∃ y, HighJump w C e B z m t y := by
  obtain ⟨y,f,rfl|p⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact False.elim (irr.2 f.seen)
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with lt|gt
  · exact False.elim (h.noLowJump d (h.jumpLow d irr f p lt))
  exact ⟨y,irr,f,p,gt,h.firstMiddle d irr.1.2 p⟩
lemma riseAfterMax (d : FirstRise w C e B M z m m)
    (p : OMA.CurlingWords.Pair (weight e) m b) (lt : b < z) :
    ∃ c, StartRise (weight e) m b c ∧ b < c ∧ c < m := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have := d.lt
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have test : b < x 2 ∧ x 2 < m := by
    by_cases eq : x 2 = z
    · omega
    have pay := (h.afterPair d.row.toPreferred g (by omega) eq).1
    rw [r] at pay
    exact ⟨(h.first_le pay).2.1,h.firstMiddle d lt pay⟩
  exact ⟨x 2,startPair d.row tr test.1 test.2,test⟩
lemma maxExit (d : FirstRise w C e B M z m m) (p : Triple (weight e) m z b)
    (pay : Selection w C e B 0 m t b) : b ≠ z ∧ b < m := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  refine ⟨?_,lt_of_le_of_ne (i2.ge.trans (d.row.top _)) ?_⟩
  · intro eq
    have bad := h.ordered i 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact i1.trans (i2.trans eq).symm)
    have := d.lt
    omega
  intro eq
  have := h.selectPrice pay
  rw [eq] at this
  exact lt_irrefl _ this
lemma jumpHead (d : FirstRise w C e B M z m m) (jump : HighJump w C e B z m t y)
    (tr : Triple (weight e) m z t) : StartRise (weight e) m z t := by
  obtain ⟨x,i,o,h0,h1,h2,c⟩ := h.pickTriple tr
  have small := jump.irr.1.2
  have := d.lt
  have loc := h.threeLocal c (by omega)
  have h3 := h.repeatFollower jump.choice jump.pay c o (by decide) h2
    (fun _ _ _ _ _ _ win => h.onlyClip c loc (show x 1 ≠ x 2 by omega) win)
  have word : Four (weight e) m z t y := by
    intro N
    obtain ⟨j,l,g⟩ := o N
    exact ⟨j,l,(g 0 (by decide)).trans h0,(g 1 (by decide)).trans h1,
      (g 2 (by decide)).trans h2,(g 3 (by decide)).trans h3⟩
  exact startThree d.row word d.lt jump.high.ne (small.trans jump.high) jump.low
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma high_cost {n' j' p' s' u' q'} (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) (a : weight e n = m)
    (y : F3Trace.Window w C e n' j' p' s' u' B q' 1) (b : weight e n' = m) :
    u-(e n-p+s) = u'-(e n'-p'+s') := by
  have l := (row.clip _ _ _ x.fork a).1
  have r := (row.clip _ _ _ y.fork b).1
  have f := forkUnique (h.moveFork x.fork (a.trans b.symm) (l.trans r.symm)) y.fork
  have len := ((h.literal _ _).mpr (l.trans r.symm)).1
  rw [x.back,←x.next,y.back,←y.next] at len
  omega
lemma second_bound (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) : weight e (second n q) ≤ z := by
  by_contra! bad
  have := row.above _ bad
  have := h.secondLt x (u:=n+1-3*q) (by have := x.fits; omega)
  have := row.top (n+1-3*q)
  omega
theorem clipSecond (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z) :
    weight e (second n q) = z ∧
    ∀ n' j' p' s' u' q', F3Trace.Window w C e n' j' p' s' u' B q' 1 →
      weight e n' = m → weight e (second n' q') = z := by
  obtain ⟨f,hf⟩ := h.tape
  obtain ⟨O,gate⟩ := hf.gate_exists
  have cut (r : ℕ) (big : z < weight e r) : InitialList w A C S z (weight e r) := by
    rw [row.above _ big]
    exact (h.rise_pay up).per
  have ban {a : ℕ} := hf.joint_dead (a:=a) row.toBaseRow (Or.inl cut) win tag fo key kb lowerY gate
  have eq := le_antisymm (h.second_bound row win)
    (le_of_not_gt fun bad => ban bad (hf.partial_k gate win))
  refine ⟨eq,?_⟩
  intro n' j' p' s' u' q' y b'
  obtain ⟨a,i₀,p₀,s₀,u₀,x,l,r,_⟩ := up.pay
  have cost := h.high_cost row x r y b'
  have sx := hf.partial_k gate x
  have sw := hf.partial_k gate win
  rw [eq] at sw
  rw [show second a 1 = a-1 by rfl,l] at sx
  have gap := hf.suffix_unique sw sx
  refine le_antisymm (h.second_bound row y) (le_of_not_gt ?_)
  intro low
  apply ban low
  rw [gap,cost]
  exact hf.partial_k gate y
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma Stream.repoint (h : Stream w A C R S B M L e) (lt : weight e i < weight e n)
    (eq : weight e i = weight e a) (v : Restored w (e (i+1)) (e (n+1)) k) :
    Restored w (e (a+1)) (e (n+1)) k := by
  have other := lt_of_eq_of_lt eq.symm lt
  obtain ⟨cp,low⟩ := h.transport lt other eq v
  refine ⟨v.pos,cp,low,?_⟩
  intro d high tail
  have short : d < e (a+1)-e a+C.len := by
    by_contra! bad
    have := (h.step a).span h.layout.best.right
    have := h.layout.best.right.pos
    have := h.less other
    have g := (h.step a).start.copy tail (by omega) (by omega)
    have := (h.step n).first _ (by omega) g
    omega
  have changeA := h.layout.transferShort (h.step a) (h.step i) (h.late _) (h.late _)
    ((h.literal _ _).mpr eq.symm).1 short.le
  exact v.maximal d high (changeA.flip.trans tail)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fullK (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : OMA.CurlingWords.Present (weight e) z) :
    SuffixAt w f O (incoming w A C S z) (S.span+((m:ℤ)-j-(z:ℤ))) := by
  obtain ⟨c,lo,tag⟩ := seen 1
  have lt : weight e c < weight e b := lt_of_eq_of_lt (tag.trans d.source.symm) d.lt
  have rest := h.repoint d.lt (d.source.trans tag.symm) d.offset
  have top := h.above lt rest
  have := h.layout.best.left.pos
  obtain ⟨a,u⟩ := h.enter (show 0 < c from lo)
  obtain ⟨v,y,gap,lab⟩ := h.prior lt
  have size := (h.visit c).1.later
  have cross := h.cross_pos u
  have base := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have src := (h.val c).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) tag)
  have p := cut_suffix rest (d:=e (c+1)-(e c+S.span)) (by omega) (by omega)
  rw [show e (c+1)-(e (c+1)-(e c+S.span)) = f (a+1) by omega,
    show e (b+1)-(e (c+1)-(e c+S.span)) = f (v+1) by omega,
    show e (b+1)-e b-j-(e (c+1)-(e c+S.span)) = S.span+((m:ℤ)-j-(z:ℤ)) by omega] at p
  rw [tag] at lab
  have ne := h.no_self_gate gate y
  exact ⟨fun eq => ne (lab.trans eq.symm),a,v,h.gate_label gate u,lab,p⟩
lemma next_len (d : SplitAt w C e m z n i b j)
    (eq : countOf w A C S m = countOf w A C S z+1) :
    (incoming w A C S z).1 = (m:ℤ)-z := by
  obtain ⟨a,y,gap,lab⟩ := h.prior d.lt
  rw [d.source] at lab
  have start : f a = e b+S.span := by
    have := h.count_val b
    have r := depth_step y
    have dep := (depth_eq h.layout.best.toBestPair.flip y.piece (h.visit i)).mpr gap
    rw [← h.count_val i,d.source] at dep
    rw [d.base] at this
    have diff := (depth_eq h.layout.best.toBestPair.flip y.span (h.visit b)).mp
      (by omega)
    omega
  have := litSize lab
  have := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have := (h.val i).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.source)
  unfold incoming
  omega
lemma no_adjacent (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : OMA.CurlingWords.Present (weight e) z)
    (eq : countOf w A C S m = countOf w A C S z+1)
    (p : SuffixAt w f O (incoming w A C S z) k) (large : (incoming w A C S z).1 < k) : False := by
  have := h.suffix_unique p (h.fullK gate d seen)
  have := h.next_len d eq
  have split : S.span ≤ j := by
    by_contra! bad
    have first := h.layout.firstText (h.step n).start (h.step b).start (h.late n) (h.late b)
      j d.fork.nn bad
    rw [d.fork.high,d.fork.low] at first
    omega
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma Stream.no_more (h : Stream w A C R S B M L e) (r : RiseAt w A C S z (weight e b))
    (lt : weight e n < weight e b) (d : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j)
    (wide : countOf w A C S z+2 ≤ countOf w A C S (weight e b))
    (room : countOf w A C S (weight e b)-countOf w A C S z-1 < countOf w A C S (weight e n))
    (ag : ∀ i, i < countOf w A C S (weight e b)-countOf w A C S z-1 →
      token w A C S (weight e b) i = token w A C S (weight e n) i) : False := by
  let top := countOf w A C S (weight e b)
  let step := top-countOf w A C S (weight e n)
  let len := top-countOf w A C S z-1
  have sm := (h.count_lt _ _).mpr lt
  have := r.pos
  have other := h.count_pos n
  have cp : Agree (selfList w A C top) step len :=
    fun i l => (ag i l).trans (self_shift sm.le i)
  refine complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=step) (by unfold step top; omega) (by unfold step top; omega)
    cp (by unfold step len top; omega) (by unfold len top; omega) ?_ ?_
  · intro per
    rw [show top-1-step = countOf w A C S (weight e n)-1 by unfold step top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d per
  intro eq
  unfold len top at eq
  omega
lemma prefix_impossible (x : ReturnTo w A p s) (y : ReturnTo w A u j)
    (hard : HardEnd w A) (ne : literalStep w p s ≠ literalStep w u j)
    (pre : Block w w p u k) : p+k < s := by
  by_contra! bad
  have := x.span hard
  have := x.later
  have cp := x.hit.copy pre.tail (by omega) bad
  have end_ := y.first _ (by omega) cp
  have eq := y.prefix_free x hard (by omega) (fun i l r => pre.flip _ l (by omega))
  exact ne (literal_code.mpr ⟨eq.symm,fun i l r => pre _ l (by omega)⟩)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma first_low (gate : Gate w C f O) (pr : Preferred w C e z)
    (seen : Present (weight e) z) (big : 1 < countOf w A C S z) :
    ∃ k, BreakAt (token w A C S z 0) O k := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  have gl := h.gate_label gate p.start
  obtain ⟨i,t,_,lab⟩ := gate
  have diff : letters w f (a+1) ≠ letters w f i := by
    rw [lab,←gl]
    exact h.middle p (by omega) (by omega)
  have r := h.layout.actual.fork h.layout.best.left (h.trace.step (a+1)) (h.trace.step i)
    (h.layout.start.trans (h.lateA _)) (h.layout.start.trans (h.lateA _))
    (fun eq => diff ((h.codingA.code _ _).mpr eq))
  obtain ⟨k,l|l⟩ := r
  · exact (h.min_first pr tag p offer (by omega) i (less_digits l)).elim
  refine ⟨k,?_⟩
  unfold token
  rw [← p.self 0 (by omega),←lab]
  exact BreakAt.ofFork l
lemma pass_depth (p : Passage w A C e f c a g) (l : a < i) (hi : i ≤ a+g)
    (eq : a+g+1-i = countOf w A C S (weight e b)) :
    e (c+1)-f i = (weight e b:ℤ)-S.span := by
  have u := (h.between p.start p.stop).2 i l hi
  have depth_ := (h.ends_left p.start p.stop l hi).trans (eq.trans (h.count_val b))
  have := (depth_eq h.layout.best.toBestPair.flip u (h.visit b)).mp depth_
  have := h.val b
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma carry_fork (p : Passage w A C e f i a g) (d : Passage w A C e f n b m)
    (small : t < g-1) (le : t < m)
    (cp : ∀ k, k < t → selfList w A C g k = selfList w A C m k)
    (no : letters w f (a+1+t) ≠ letters w f (b+1+t))
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (nn : f (a+1+t) ≤ e i+j) :
    BreakAt (letters w f (a+1+t)) (letters w f (b+1+t)) (e i+j-f (a+1+t)) := by
  have eq := (h.write_same (a:=a+1) (b:=b+1) t (by
    intro k l
    rw [p.self _ (by omega),d.self _ (by omega),cp _ l])).1
  rw [h.cross_pos p.start,h.cross_pos d.start] at eq
  have pre : Block w w (f (a+1+t)) (f (b+1+t)) (e i+j-f (a+1+t)) := by
    intro k l r
    have := (h.within p (i:=a+1+t) (by omega) (by omega)).1
    have u := fo.common.flip (f (a+1+t)-e i+k) (by omega) (by omega)
    rwa [show e i+(f (a+1+t)-e i+k) = f (a+1+t)+k by omega,
      show e n+(f (a+1+t)-e i+k) = f (b+1+t)+k by omega] at u
  refine break_lit (by omega)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left no pre)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left (Ne.symm no) pre.flip)
    ?_ ?_ pre
  · rw [show f (a+1+t)+(e i+j-f (a+1+t)) = e i+j by omega,fo.low]
  rw [show f (b+1+t)+(e i+j-f (a+1+t)) = e n+j by omega,fo.high]
lemma dif_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (d : Passage w A C e f n b (countOf w A C S (weight e n)))
    (r : RiseAt w A C S z (weight e i)) (lt : weight e n < weight e i)
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (le : t < countOf w A C S (weight e n))
    (cp : ∀ k, k < t → token w A C S (weight e i) k = token w A C S (weight e n) k) :
    letters w f (a+1+t) ≠ letters w f (b+1+t) := by
  intro same
  by_cases end_ : t+1 = countOf w A C S (weight e n)
  · have := h.cross_same d.stop p.start
    rw [←end_,show b+(t+1) = b+1+t by omega] at this
    exact h.middle p (by omega) (by omega) (same.trans this)
  apply h.no_more r lt fo (by omega) (by omega)
  intro k l
  rcases show k < t ∨ k = t by omega with small|sameK
  · exact cp _ small
  subst k
  rw [p.self _ (by omega),d.self _ (by omega)] at same
  exact same
lemma boundK (cp : SuffixAt w f O X k) : k < X.1+A.len := by
  obtain ⟨i,n,l,r,d⟩ := cp.proof
  have u := (h.limit_letters (i:=i) (n:=n) (by rw [l,r]; exact cp.ne) d.copy).2
  rwa [litSize r] at u
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma into_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (tag : weight e b = z)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (cost : SuffixAt w f O (incoming w A C S z)
      (S.span+((weight e i:ℤ)-j-(z:ℤ)))) :
    f (a+1+t) < e i+j ∧
    incoming w A C S z = letters w f (a+1+t+1) ∧
    S.span+((weight e i:ℤ)-j-(z:ℤ)) = f (a+1+t+1+1)-(e i+j) := by
  have hp : 0 < countOf w A C S z := by rw [←tag]; exact h.count_pos _
  have diff := h.pass_depth p (i:=a+1+t+1+1) (b:=b) (by omega) (by omega) (by rw [tag]; omega)
  rw [tag] at diff
  have := h.val i
  have inc : incoming w A C S z = letters w f (a+1+t+1) := by
    rw [show a+1+t+1 = a+1+(t+1) by omega,p.self _ (by omega),incoming_eq (z:=weight e i) (by omega),
      show countOf w A C S (weight e i)-countOf w A C S z-1 = t+1 by omega]
  have up := h.boundK cost
  rw [inc] at up
  change S.span+((weight e i:ℤ)-j-(z:ℤ)) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at up
  have v := h.trace.step (a+1+t)
  have := h.layout.best.left.distance v.start v.hit v.later
  exact ⟨by omega,inc,by omega⟩
lemma turn_step (row : BaseRow w C e B M z m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    (two : binary w A C X Y (countOf w A C S m)) :
    ∃ V k, (V = O ∨ V = X ∨ V = Y) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass row.maximum
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
  have le : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←mc,h.count_lt,mc]; exact lt
  obtain ⟨room,same⟩ := h.key_agree d
  rw [show countOf w A C S m-countOf w A C S z-2 = t by omega] at room same
  have pos := r.pos
  have no : letters w f (a+1+t) ≠ letters w f (v+1+t) := by
    have p' := p
    have q' := q
    rw [←mc] at p' r eq same
    rw [←nu] at q' room same
    exact h.dif_step p' q' r (by rw [nu,mc]; exact lt) fo eq room same
  have zt := h.fullK gate d row.minimum
  have p' := p
  rw [←mc] at p' eq zt
  obtain ⟨nn,inc,origin⟩ := h.into_step p' d.source eq zt
  rw [mc] at eq zt origin
  have br := h.carry_fork p q (t:=t) (by omega) room same no fo nn.le
  rw [p.self _ (by omega)] at br
  refine ⟨_,_,?_,br,Or.inr ⟨rfl,?_⟩,?_⟩
  · by_cases ed : t+1 = countOf w A C S (weight e n)
    · left
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    right
    rw [q.self _ (by omega)]
    exact two.take le.le _ (by omega)
  · unfold token
    rw [←p.self _ (by omega)]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t)) < A.len
    have u := h.boundK zt
    rw [inc,origin] at u
    change f (a+1+t+1+1)-(e c+j) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at u
    omega
  have id : Amount (token w A C S m t) (incoming w A C S z) (e c+j-f (a+1+t)) 1 =
      S.span+((m:ℤ)-j-(z:ℤ)) := by
    unfold token
    rw [←p.self _ (by omega),inc,origin]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t))+(f (a+1+t+1+1)-f (a+1+t+1)) = _
    omega
  rwa [id]
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma binary_of_two (all : TwoSelf w A C S m)
    (l : a < countOf w A C S m-1) (r : b < countOf w A C S m-1)
    (x : token w A C S m a = X) (y : token w A C S m b = Y) (ne : X ≠ Y) :
    binary w A C X Y (countOf w A C S m) := by
  obtain ⟨l₁,l₂,t⟩ := all
  have p := t _ l
  have q := t _ r
  unfold token at x y
  rw [x] at p
  rw [y] at q
  intro i h
  have := t _ h
  grind
structure Turn (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z m t : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  pos : 1 < countOf w A C S z
  size : countOf w A C S m = t+countOf w A C S z+2
  small : BreakAt X O k
  big : BreakAt O Y j
  two : binary w A C X Y (countOf w A C S m)
  first : token w A C S z 0 = X
  next : token w A C S m (countOf w A C S z-1) = Y
  lower : token w A C S m t = X
  upper : incoming w A C S z = Y
  co : SuffixAt w f O Y (O.1-j)
  bill : Charge w f A.len X Y O k 1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turn_bill {O' V : ℤ × Line} (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (v : Z = X ∨ Z = Y) (co : SuffixAt w f O O' (O.1-j))
    (br : V = O ∨ V = X ∨ V = Y) (cmp : BreakAt Z V d)
    (bill : Charge w f A.len Z O' O d 1) :
    Z = X ∧ Charge w f A.len X O' O k 1 := by
  have l := lo.chain hi
  rcases v with rfl|rfl
  · refine ⟨rfl,?_⟩
    rcases br with rfl|rfl|rfl
    · rwa [←cmp.unique lo]
    · exact (digit_ne cmp.less rfl).elim
    have same := cmp.unique l.2
    by_cases le : j ≤ k
    · have eq : d = j := by omega
      rw [eq] at bill
      exact (h.no_partial_high hit lo le co bill).elim
    rwa [← show d = k by omega]
  rcases br with rfl|rfl|rfl
  · exact (cmp.anti hi).elim
  · exact (cmp.anti l.2).elim
  exact (digit_ne cmp.less rfl).elim
lemma lower_triple (seen : ∃ i, weight e i = m)
    (pos : 1 < countOf w A C S z) (sz : countOf w A C S m = t+countOf w A C S z+2)
    (start : token w A C S z 0 = X) (low : token w A C S m t = X)
    (two : binary w A C X Y (countOf w A C S m)) :
    incoming w A C S z = Y := by
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega]
  refine (two _ (by omega)).resolve_left ?_
  intro bad
  unfold token at start low
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 0+(countOf w A C S m-countOf w A C S z) = t+2 by omega] at start
  obtain ⟨i,tag⟩ := seen
  have free := h.free i
  rw [tag] at free
  apply free t 1 (by decide) (by omega)
  intro i l r
  rcases show i = t ∨ i = t+1 by omega with rfl|rfl
  · exact low.trans bad.symm
  exact bad.trans start.symm
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pay_in (gate : Gate w C f O) (d : FirstPay w C e B z z m) :
    ∃ j, BreakAt O (token w A C S m (countOf w A C S z-1)) j ∧
      SuffixAt w f O (incoming w A C S z) (O.1-j) := by
  obtain ⟨a,_,_,_,_,p,rfl,rfl,_⟩ := d.pay
  exact h.upper_split gate p
lemma make_turn (row : BaseRow w C e B M z m) (up : FirstPay w C e B z z m)
    (big : 1 < countOf w A C S z) (d : SplitAt w C e m z n i b s) (lt : weight e n < m) :
    ∃ t O X Y j k, Turn w A C S f z m t O X Y j k := by
  have r := h.rise_pay up
  obtain ⟨_,wide,all⟩ := (h.full_rise r d lt).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨k,lo⟩ := h.first_low gate row.toPreferred row.minimum big
  obtain ⟨j,hi,co⟩ := h.pay_in gate up
  have hit : Known w f (token w A C S z 0) := by
    obtain ⟨u,tag⟩ := row.sample
    rw [←tag] at big ⊢
    exact h.knownA u _ (by omega)
  have same : token w A C S m 0 = token w A C S z 0 := by
    unfold token
    rw [self_shift r.lt.le]
    exact r.per _ (by omega)
  have x := binary_of_two all (by omega : 0 < countOf w A C S m-1)
    (by omega : countOf w A C S z-1 < countOf w A C S m-1) same rfl (digit_ne (lo.chain hi).2.less)
  obtain ⟨t,eq⟩ : ∃ t, countOf w A C S m = t+countOf w A C S z+2 :=
    ⟨countOf w A C S m-countOf w A C S z-2,by omega⟩
  obtain ⟨V,l,br,cmp,bill⟩ := h.turn_step row r d lt gate eq x
  obtain ⟨low,bill'⟩ := h.turn_bill hit lo hi (x t (by omega)) co br cmp bill
  have high := h.lower_triple row.maxSeen big eq rfl low x
  rw [high] at co bill'
  exact ⟨t,O,_,_,j,k,gate,big,eq,lo,hi,x,rfl,rfl,low,high,co,bill'⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
def reattach (H : List ℕ) := H.take (H.length-1) ++ [2,0]
lemma endChecks :
    hasCube (reattach longA) = true ∧ hasCube (reattach longB) = true ∧
    canPay smallA [PJO,PJL] = false ∧ canPay smallB [PJO,PJL] = false := by
  decide +kernel
lemma codes_free (x : binary w A C X Y g) (free : NoCube (selfList w A C g) (g-1))
    (pos : 0 < t) (le : t+n ≤ g) :
    NoCube (fun i => digits w A C X g (t+i)) n := by
  intro a p lp f cp
  apply free (t+a-1) p lp (by omega)
  intro i l r
  have eq := cp (i+1-t) (by omega) (by omega)
  dsimp only at eq
  rw [show t+(i+1-t) = i+1 by omega,show t+(i+1-t+p) = i+p+1 by omega] at eq
  have le₁ : 0 < i+1 := by omega
  have le₂ : 0 < i+p+1 := by omega
  rcases digitAt (w:=w) (X:=X) (A:=A) (C:=C) le₁ (by omega : i+1 < g) with z|z
  · exact ((digitLow le₁ (by omega)).mp z).trans
      ((digitLow le₂ (by omega)).mp (eq.symm.trans z)).symm
  exact (digitHigh x le₁ (by omega) z).trans
    (digitHigh x le₂ (by omega) (eq.symm.trans z)).symm
namespace Turn
variable (r₀ : Turn w A C S f z m t O X Y j k)
include r₀
lemma different : X ≠ Y := digit_ne (r₀.small.chain r₀.big).2.less
lemma inc : token w A C S m (t+1) = Y := by
  have s := r₀.size
  have u := r₀.upper
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega] at u
  exact u
lemma attach (l : H.length = countOf w A C S z)
    (p : Occurs (digits w A C X (countOf w A C S z)) H) :
    Occurs (fun i => digits w A C X (countOf w A C S m) (t+1+i)) (reattach H) := by
  have s := r₀.size
  have lo := r₀.pos
  have size : (H.take (H.length-1)).length = H.length-1 := by rw [List.length_take]; omega
  have len : (reattach H).length = H.length+1 := by
    unfold reattach
    rw [List.length_append,size,show [2,0].length = 2 by rfl]
    omega
  constructor
  intro i e
  rw [len] at e ⊢
  by_cases lt : i < H.length-1
  · have eq := p.seek i (by omega)
    rw [l] at eq
    unfold reattach atRev
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
    refine eq.trans ?_
    rw [digitSuffix (n:=countOf w A C S m) (by omega) (by omega)]
    congr 1
    omega
  unfold reattach atRev
  rw [List.getElem?_append_right (by omega),size]
  rcases show i = H.length-1 ∨ i = H.length by omega with eq|eq
  · rw [show i-(H.length-1) = 0 by omega,show t+1+(H.length+1-1-i) = t+1+1 by omega]
    change 2 = _
    symm
    refine (digitAt (by omega) (by omega)).resolve_left ?_
    intro bad
    have tag := (digitLow (by omega) (by omega)).mp bad
    exact r₀.different (tag.symm.trans r₀.inc)
  rw [show i-(H.length-1) = 1 by omega,show t+1+(H.length+1-1-i) = t+1 by omega]
  change 0 = _
  symm
  apply (digitLow (by omega) (by omega)).mpr
  exact r₀.lower
lemma no_attach (free : NoCube (selfList w A C (countOf w A C S m)) (countOf w A C S m-1))
    (l : H.length = countOf w A C S z) (p : Occurs (digits w A C X (countOf w A C S z)) H)
    (yes : hasCube (reattach H) = true) : False := by
  have := r₀.size
  have := r₀.pos
  have bad := (r₀.attach l p).cube
    (codes_free r₀.two free (t:=t+1) (n:=H.length+1) (by omega) (by omega)) (by
      unfold reattach
      rw [List.length_append,List.length_take,show [2,0].length = 2 by rfl]
      omega)
  simp [yes] at bad
end Turn
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma length_ne (s : SuffixAt w f X Y d) (le : X.1 ≤ d) : X.1 ≠ Y.1 := by
  intro eq
  obtain ⟨i,n,l,r,z⟩ := s.proof
  have p := litSize l
  have q := litSize r
  apply s.ne
  refine l.symm.trans (Eq.trans ?_ r)
  apply (h.codingA.code i n).mpr
  refine ⟨by omega,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact z.copy.sub (by omega)
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma late_charge (lt : j < k) (p : Charge w f A.len X X O j 1)
    (b : Charge w f A.len X X Y k 1) : False := by
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.bill.suffix.symm
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-k+X.1; omega) (by omega)
lemma short_cover (lt : j < k) (cl : Classified w A C f X O Y j k g r false) :
    covered w f A.len X O Y k [PJO,PJL] := by
  intro b mem paid
  have got := cl.stop b mem paid
  have short : X.1-k < A.len := by rcases turn.bill.clip with c|c <;> omega
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · change b ∈ [PJO,PJL,CLJ] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl
    · decide
    · decide
    have := (show Charge w f A.len X X Y k 0 from paid).clip
    omega
  change b ∈ [PJO,PJL,PLJ] at got
  simp only [List.mem_cons,List.not_mem_nil,or_false] at got
  rcases got with rfl|rfl|rfl
  · decide
  · decide
  exact (h.late_charge turn lt cl.first paid).elim
lemma short_block (lt : j < k) (cl : Classified w A C f X O Y j k g r false)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g) : False := by
  have bad := cl.read.payment (F:=[PJO,PJL]) (by
    rw [cl.len]
    exact sup.gives le_rfl (h.short_cover turn lt cl) sup.stop)
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Bool.false_ne_true (endChecks.2.2.2.symm.trans bad)
  exact Bool.false_ne_true (endChecks.2.2.1.symm.trans bad)
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnKnown (row : BaseRow w C e B M z m) : Known w f X := by
  obtain ⟨i,tag⟩ := row.sample
  rw [←turn.first,←tag]
  exact h.knownA i 0 (by have p := turn.pos; rw [←tag] at p; omega)
lemma turnLow (row : BaseRow w C e B M z m)
    (sup : Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z)) :
    ∀ i, 0 < i → i < countOf w A C S z → digits w A C X (countOf w A C S z) i = 0 := by
  intro i pos lt
  refine (sup.mid i pos lt).resolve_right ?_
  intro high
  obtain ⟨cmp,_,r,u,cl⟩ := h.classify (h.turnKnown turn row) turn.small turn.big sup
    ⟨i,lt,high⟩ (Or.inr turn.co)
  cases u
  · exact h.short_block turn cmp cl sup
  obtain ⟨i,tag⟩ := row.maxSeen
  have free := h.free i
  rw [tag] at free
  apply turn.no_attach free cl.len cl.read
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact endChecks.2.1
  exact endChecks.1
end ATape
lemma unary_step
    (low : ∀ i, 0 < i → i < g → v i = 0) (pos : 1 < g)
    (sup : Supported w f d X O Y j k v 1 g) (part : X.1-k < d) :
    g = 2 ∧ Charge w f d X X O k 1 := by
  have le : g ≤ 3 := by
    by_contra! bad
    apply sup.free 1 1 (by decide) (by omega)
    intro i l r
    exact (low i (by omega) (by omega)).trans (low (i+1) (by omega) (by omega)).symm
  obtain ⟨q,r,z,p⟩ := sup.stop
  have := z.pos
  have := z.size
  have one : r = 1 := by
    have ck := p.clip
    change (r = 0 ∧ d ≤ X.1-k) ∨ (r = 1 ∧ X.1-k < d) at ck
    omega
  subst r
  have eq : q = 1 := by omega
  subst q
  unfold settle CurlingDecisions.code at p
  dsimp only at p
  rcases show g = 2 ∨ g = 3 by omega with rfl|rfl
  · norm_num [sup.first,low 1 (by decide) (by decide),symbol] at p
    exact ⟨rfl,p⟩
  norm_num [low 1 (by decide) (by decide),low 2 (by decide) (by decide),symbol] at p
  exact (p.suffix.ne rfl).elim
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turnTwo (turn : Turn w A C S f z m t O X Y j k) (row : BaseRow w C e B M z m) :
    countOf w A C S z = 2 ∧ Charge w f A.len X X O k 1 := by
  have sup := h.read_preferred turn.gate (h.turnKnown turn row) turn.small turn.big
    row.toPreferred row.minimum (turn.two.take (by have := turn.size; omega))
  exact unary_step (h.turnLow turn row sup) turn.pos sup (by rcases turn.bill.clip with c|c <;> omega)
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma leastSelected (p : Passage w A C e f c a (countOf w A C S m))
    (tag : weight e c = m) (pick : Selection w C e B 1 (weight e b) z m)
    (main : ForkAt w C (e c) (e (c+1)) (e b) (e (b+1)) s)
    (lo : countOf w A C S (weight e b) < i) (hi : i ≤ countOf w A C S m) :
    Least (letters w f) digitLess (a+i) (a+i-a) := by
  apply h.least_after p (by omega) (by omega)
  intro n j cmp le
  have bound := h.selectedBound (by rwa [tag] : Selection w C e B 1 (weight e b) z (weight e c)) main cmp
  have lower := h.trace.strict.monotone (by omega : a+1 ≤ a+i)
  rw [h.cross_pos p.start] at lower
  have upper := (h.trace.strict.monotone (by omega : a+i ≤ a+countOf w A C S m)).trans_lt p.stop.1
  have bad := (h.read_return main.common main.before lower upper (by omega)
    (h.trace.step _).start).2.1
  rw [tag,h.ends_left p.start p.stop (by omega) (by omega)] at bad
  omega
lemma turnRead (turn : Turn w A C S f z m t O X Y j k)
    (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S m)) 3
      (countOf w A C S m) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass rise.row.maximum
  have := turn.size
  apply h.support (h.makeScript turn.gate turn.two p) p (by decide) (by omega)
    turn.gate (h.turnKnown turn rise.row) turn.small turn.big
  intro i l hi b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  obtain ⟨n,_,_,_,_,win,cmp,targ,_⟩ := rise.pay.pay
  have main := h.moveFork win.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [cmp]; exact rise.pick) main
    (by rw [cmp]; omega : countOf w A C S (weight e (n-1)) < i) hi
  have := h.internal p (by omega : a < a+i) (by omega) least v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma early_charge (lt : j < k) (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 1) : False := by
  have eq := h.triangle p.suffix.symm b.suffix.symm turn.bill.suffix
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-j+X.1; omega) (by omega)
lemma complete_charge (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 0) : False := by
  have := turn.big.nn
  have := turn.small.short
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.co.symm
    (by change X.1-j+0 < X.1-k+X.1; omega)
  change O.1-j = X.1-j+0 at eq
  have lim := h.gate_limit turn.gate p.suffix
  change X.1-k+X.1 < O.1 at lim
  omega
lemma turnRoute (p : Charge w f A.len X X O k 1) (sup : Supported w f A.len X O Y j k v 3 n) :
    Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] := by
  refine ⟨sup.free,?_,sup.gives le_rfl ?_ sup.stop⟩
  · intro i l r
    rcases sup.mid i (by omega) r with z|z
    · exact Or.inl z
    obtain ⟨lt,pay⟩ := sup.high i l r z
    refine Or.inr ⟨z,sup.gives r.le ?_ pay⟩
    intro b mem paid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (h.complete_charge turn p paid).elim
    · decide
    · exact (h.early_charge turn lt p paid).elim
    · decide
    decide
  intro b mem paid
  have eq : b.1 = 1 := by rcases p.clip with g|g <;> rcases paid.clip with t|t <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
end ATape
set_option maxHeartbeats 700000 in
lemma turnCert : cert [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] [smallA] 8 [2,0,1] = true := by
  decide +kernel
lemma turnFour (p : Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ])
    (pos : 3 ≤ n) (a : v 0 = 1) (b : v 1 = 0) (c : v 2 = 2) : n = 4 := by
  have first : Occurs v [1] := by
    constructor
    intro i s
    have : i = 0 := by simp at s; omega
    subst i
    exact a.symm
  obtain ⟨H,mem,len,_⟩ := p.sound ((first.cons b).cons c) le_rfl pos turnCert
  rw [List.mem_singleton] at mem
  subst H
  exact len.symm
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma completeSplit (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) (src : weight e (n-3*q) = z) :
    SplitAt w C e m z n (n-3*q) (n-q) s :=
  ⟨win.fork,src,cmp,h.completeLess win,
    win.completeFrom h.layout.actual h.good rfl (by have := win.fits; omega)⟩
lemma completeDifferent (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : weight e n < m ∧ weight e n ≠ z := by
  refine ⟨(row.top n).lt_of_ne ?_,row.least _ _ _ win.fork⟩
  intro eq
  have g := h.forkPrice win.fork
  rw [cmp,eq] at g
  exact lt_irrefl _ g
end Stream
lemma prefix_token (p : RiseAt w A C S z m) (l : i < countOf w A C S z-1) :
    token w A C S m i = token w A C S z i := by
  have := p.lt
  unfold token
  rw [self_shift (z:=countOf w A C S m) p.lt.le]
  exact p.per i (by omega)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnCount (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2)
    (p : Charge w f A.len X X O k 1) : countOf w A C S m = 4 := by
  have sup := h.turnRead turn rise two
  have := turn.size
  apply turnFour (h.turnRoute turn p sup) (by omega) sup.first
  · apply (digitLow (by decide) (by omega)).mpr
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  refine (sup.mid 2 (by decide) (by omega)).resolve_left ?_
  intro bad
  have eq := (digitLow (by omega) (by omega)).mp bad
  have y := turn.next
  rw [two] at y
  exact turn.different (eq.symm.trans y)
lemma turnBan (seen : OMA.CurlingWords.Present (weight e) a)
    (d : SplitAt w C e y a n i b s) (eq : countOf w A C S y = countOf w A C S a+1)
    (start : token w A C S y 0 = X) (p : Charge w f A.len X X O k 1) : False := by
  have inc : incoming w A C S a = X := by
    rw [incoming_eq (z:=y) (by omega),show countOf w A C S y-countOf w A C S a-1 = 0 by omega]
    exact start
  apply h.no_adjacent turn.gate d seen eq (k:=Amount X X k 1)
  · rw [inc]
    exact p.suffix
  rw [inc]
  have := turn.small.short
  change X.1 < X.1-k+X.1
  omega
lemma turnMiddle (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : z < weight e a) (u : weight e a < m) : False := by
  have mid : countOf w A C S (weight e a) = 3 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    obtain ⟨b,e'⟩ := rise.row.maxSeen
    have lo := h.count_lt i a
    have hi := h.count_lt a b
    rw [eq] at lo
    rw [e'] at hi
    omega
  obtain ⟨n,j',p',s,u',q,win,cmp,src⟩ := h.middlePay rise (rise.row.present a) l u
  exact h.turnBan turn (rise.row.present a) (h.completeSplit win cmp src) (by omega)
    ((prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first) p
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnLowBan (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : weight e a < z) : False := by
  have one : countOf w A C S (weight e a) = 1 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have lo := h.count_lt a i
    rw [eq] at lo
    have := h.count_pos a
    omega
  obtain ⟨y,fol,hit⟩ := h.firstFollower rise.row.toPreferred (rise.row.present a)
  rcases hit with rfl|pay
  · obtain ⟨_,_,n,key,_⟩ := h.regular rise.row.toPreferred l fol.seen
    obtain ⟨i,b,s,d⟩ := h.keyHit key
    exact h.turnBan turn (rise.row.present a) d (by omega) turn.first p
  obtain ⟨n,_,_,_,_,win,tag,rfl,_⟩ := pay.pay
  obtain ⟨d,br,_⟩ := h.upper_split turn.gate win
  rw [tag,one] at br
  have lt := h.count_lt (n-1) n
  have more := h.higher win
  rw [tag] at more lt
  have bound : z ≤ weight e n := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have le := h.count_le i n
    rw [eq] at le
    omega
  have choice : weight e n = z ∨ weight e n = m := by
    rcases bound.eq_or_lt with eq|pos
    · exact Or.inl eq.symm
    rcases (rise.row.top n).eq_or_lt with eq|hi
    · exact Or.inr eq
    exact (h.turnMiddle turn rise two four p pos hi).elim
  have first : token w A C S (weight e n) 0 = X := by
    rcases choice with eq|eq <;> rw [eq]
    · exact turn.first
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  rw [show 1-1 = (0:ℕ) by decide,first] at br
  exact turn.small.anti br
end ATape
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem noSource (rise : FirstRise w C e B M z m m) (big : 1 < countOf w A C S z)
    (win : F3Trace.Window w C e n j p s u B q 0) (cmp : weight e (n-q) = m)
    (src : weight e (n-3*q) = z) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent rise.row win cmp
  obtain ⟨f,g⟩ := h.tape
  obtain ⟨_,_,_,_,_,_,turn⟩ := g.make_turn rise.row rise.pay big (h.completeSplit win cmp src) lt
  obtain ⟨two,pay⟩ := g.turnTwo turn rise.row
  have four := g.turnCount turn rise two pay
  rcases ne.lt_or_gt with l|l
  · exact g.turnLowBan turn rise two four pay l
  exact g.turnMiddle turn rise two four pay l lt
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem noFullHigh (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent row.toBaseRow win cmp
  have low : weight e n < z := ne.lt_or_gt.resolve_right fun hi => lt.ne (row.above n hi)
  have big : 1 < countOf w A C S z := by
    obtain ⟨i,rfl⟩ := row.sample
    exact lt_of_le_of_lt (h.count_pos n) ((h.count_lt n i).mpr low)
  have less := h.completeLess win
  rw [cmp] at less
  have src := (h.payment_rise (h.rise_pay up) row.sample win cmp lt).resolve_left
    (fun l => less.ne (row.above _ l))
  obtain ⟨v,rise⟩ := h.firstRise row.toBaseRow (h.payRise up).1
  obtain ⟨i,_,eq⟩ := rise.pick
  have vm : v = m := eq.symm.trans (row.above i (by rw [eq]; exact rise.lt))
  rw [vm] at rise
  exact h.noSource rise big win cmp src.1.symm
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma twoCount (row : BaseRow w C e B M z m) (lt : weight e i < z) :
    1 < countOf w A C S z := by
  obtain ⟨j,rfl⟩ := row.sample
  exact lt_of_le_of_lt (h.count_pos i) ((h.count_lt _ _).mpr lt)
theorem endRise (d : FirstRise w C e B M z m m) : EndRise w C e B M z m := by
  refine ⟨d,?_⟩
  intro tr
  have pair : OMA.CurlingWords.Pair (weight e) z z := (threeOften tr).pair (i := 0) (by decide)
  obtain ⟨a,lt,word⟩ := h.beforeDouble d.row pair
  obtain ⟨i,_,hit,_⟩ := word 0
  have big := h.twoCount d.row (i := i) (lt_of_eq_of_lt hit lt)
  obtain ⟨_,_,_,_,_,_,_,_,n,g,_⟩ := h.sixRise d tr d.lt
  obtain ⟨_,_,_,_,_,win,cmp,src⟩ := g.hit
  exact h.noSource d big win cmp src
theorem noFinal (d : FirstRise w C e B M z m m)
    (top : ∀ i, z < weight e i → weight e i = m) : False := by
  have row := h.make_final d.row d.pay top
  apply h.noLastPair d
  refine ⟨row,d.lt,?_,?_⟩
  · intro n j p s f q win cmp
    exact h.noFullHigh row d.pay win cmp
  intro n j p s f q a b win tag fo key kb lo
  exact h.clipSecond row d.pay win tag fo key kb lo
theorem hasMiddle (d : FirstRise w C e B M z m m) :
    ∃ a, Present (weight e) a ∧ z < a ∧ a < m := by
  by_contra bad
  apply h.noFinal d
  intro i lt
  exact (d.row.top i).eq_or_lt.resolve_right (fun small => bad ⟨_,d.row.present i,lt,small⟩)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n r t u y z : ℕ}
structure Anchored (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  below : ∃ b c, b < z ∧ StartRise (weight e) m b c
  regular : ∀ t, Low (weight e) z t → Reg (weight e) z t
lemma Anchored.noStart (d : Anchored w C e B M z m)
    (h : Stream w A C R S B M L e) (p : StartRise (weight e) m z t) : False := by
  obtain ⟨_,_,lt,head⟩ := d.below
  exact lt.ne (h.startUnique head p).1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma regularKey (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a)
    (key : Key w C e B z a b) : Reg (weight e) z b := by
  obtain ⟨u,low,word,g⟩ := h.regularLast d reg
  have eq := h.keyRight key g
  subst u
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨_,p⟩ := h.afterKey d reg word ⟨low,bad⟩
  exact h.noLowJump d p
theorem anchored (d : FirstRise w C e B M z m m)
    (reg : Reg (weight e) z a) : Anchored w C e B M z m := by
  obtain ⟨_,_,word,_⟩ := h.regularLast d reg
  have zz : OMA.CurlingWords.Pair (weight e) z z := by
    intro N
    obtain ⟨i,l,_,one,two,_⟩ := word N
    exact ⟨i + 1,by omega,one,two⟩
  obtain ⟨_,_,ex⟩ := h.doubleExit d.row d.lt zz
  obtain ⟨k,r,p⟩ := h.entryLow (h.endRise d) ex
  obtain ⟨b,post,key⟩ := h.keyAfterMax d p r.1.2
  have good := h.regularKey d r key
  obtain ⟨c,head,_⟩ := h.riseAfterMax d post good.1.2
  refine ⟨d,⟨b,c,good.1.2,head⟩,?_⟩
  intro t low
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨y,jump⟩ := h.highJump d (t := t) ⟨low,bad⟩
  have l := low.2.trans jump.high
  have path := h.aboveFour d jump.choice.seen l.ne jump.high low.2.ne
  have raised := h.retainMiddle d.row ex path (l.trans jump.low) jump.high jump.low
  have arc := startPair d.row (fourStart raised) l jump.low
  have eq := (h.startUnique head arc).1
  exact bad (eq ▸ good.2)
lemma lowImages (d : Anchored w C e B M z m) (p : Present (weight e) r)
    (l : z < r) (u : r < m) :
    ∃ b, Low (weight e) z b ∧ Triple (weight e) m z b ∧ Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d.rise p l u
  obtain ⟨ne,hi⟩ := h.maxExit d.rise tr sel
  refine ⟨b,⟨(threeOften tr).present (i := 2) (by decide),?_⟩,tr,sel⟩
  exact ne.lt_or_gt.resolve_right fun gt => d.noStart h (startPair d.rise.row tr gt hi)
theorem anchoredOrbit (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ g o k, Orbit w C e B g o z b k := by
  classical
  have next (a : ℕ) (ok : Low (weight e) z a) :
      ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
    obtain ⟨y,lo,_,key⟩ := h.regularLast d.rise (d.regular a ok)
    exact ⟨y,⟨lo,key⟩⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u v eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j v).2
  obtain ⟨k,o,ring⟩ := perm.lap l
  refine ⟨g,o,k,ring,?_⟩
  intro i
  rw [ring.step]
  exact (hg _ (ring.stays i)).2
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n r t u y z : ℕ}
lemma Orbit.previous (v : Orbit w C e B g o z b k) :
    Key w C e B z (o (k - 1)) b := by
  have hit := v.keys (k - 1)
  rwa [v.step,v.toRing.prev] at hit
lemma Orbit.smallLabel (v : Orbit w C e B g o z b k) (pos : 0 < i) :
    OMA.CurlingLaps.spelling o z m i ≤ z := by
  rw [spelling_pos _ _ _ pos]
  split
  · exact (v.stays _).2.le
  exact le_rfl
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchorOnto (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ a, Low (weight e) z a ∧ Key w C e B z a b := by
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d l
  exact ⟨_,v.stays (k - 1),v.previous⟩
lemma firstAbove (d : Anchored w C e B M z m) (p : FirstPay w C e B z t y)
    (lt : t < z) : z < y ∧ y < m := by
  refine ⟨?_,h.firstMiddle d.rise lt p⟩
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with low|gt
  · obtain ⟨n,_,_,_,_,win,rfl,rfl,_,tag,fo⟩ := p.pay
    obtain ⟨b,kb,_,key⟩ := h.regularLast d.rise
      (d.regular _ ⟨d.rise.row.present _,lt⟩)
    obtain ⟨a,_,toY⟩ := h.anchorOnto d ⟨d.rise.row.present _,low⟩
    have le := h.clipFloor d.rise.row win tag fo key kb.2 low (Or.inl ⟨a,toY⟩)
    exact False.elim (lt.not_ge (by simpa [second] using le))
  exact gt
lemma shiftRead (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (word : Often (weight e) x (n + 1)) (c : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (lo : 3 ≤ n)
    (cp : ∀ i, i < n → x i = OMA.CurlingLaps.spelling o z m i) :
    x n = OMA.CurlingLaps.spelling o z m n := by
  have one : x 1 = z := cp 1 (by omega)
  have small (i : ℕ) (l : 0 < i) (hi : i < n) : x i ≤ z :=
    (cp i hi).le.trans (v.smallLabel l)
  rcases (v.shiftedStep m lo).predict with ⟨diff,eq⟩|⟨_,fst,snd,key⟩
  · rw [eq]
    by_contra ne
    rw [← cp _ (by omega),← cp _ (by omega)] at diff
    have only := fun j p u f q r win => h.onlyClip c loc diff (j := j) (p := p)
      (s := u) (f := f) (q := q) (r := r) win
    obtain ⟨_,_,_,_,_,_,win⟩ := h.windowAt d.rise.row.toPreferred c ne
    obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ win
    have lt := ((h.localPart c win).2.2 (by omega)).trans_le (small _ (by omega) (by omega))
    obtain ⟨gt,hi⟩ := h.firstAbove d (h.fromOne d.rise.row.toPreferred c ne only) lt
    rcases show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl|rfl|len
    · have four : Four (weight e) m z (x 2) (x 3) := by
        intro N
        obtain ⟨j,l,t⟩ := word N
        exact ⟨j,l,(t 0 (by decide)).trans (cp 0 (by decide)),
          (t 1 (by decide)).trans one,t 2 (by decide),t 3 (by decide)⟩
      exact d.noStart h (startThree d.rise.row four d.rise.lt gt.ne (lt.trans gt) hi)
    · exact lt.ne (cp 3 (by decide))
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    exact hi.ne (h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
      (fun i l r => (small _ (by omega) r).trans_lt gt))
  have previous := h.afterDouble d.rise.row.toPreferred c loc lo
    ((cp _ (by omega)).trans fst) ((cp _ (by omega)).trans snd)
  rw [cp _ (by omega)] at previous
  exact h.keyRight previous key
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x u : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstChange (start : Often (weight e) u i) (fit : i ≤ k)
    (ban : ¬ Often (weight e) u k) :
    ∃ n x a, i ≤ n ∧ n < k ∧ Often (weight e) x (n + 1) ∧ Chosen w C e B x a n ∧
      (∀ j, j < n → x j = u j) ∧ x n ≠ u n := by
  obtain ⟨x,word,cp,cheap⟩ := start.walk h.finite (price w C e B) fit
  have ex : ∃ n, n < k ∧ x n ≠ u n := by
    by_contra! agree
    exact ban (word.change agree)
  obtain ⟨n,⟨hi,diff⟩,first⟩ := leastIndex _ ex
  have lo : i ≤ n := le_of_not_gt fun lt => diff (cp _ lt)
  have seen := word.shortenWord (k := n + 1) hi
  obtain ⟨a,_,c⟩ := h.chooseWord seen (cheap n lo hi) 0
  exact ⟨n,x,a,lo,hi,seen,c,fun j l => Classical.byContradiction
    fun bad => first j l ⟨l.trans hi,bad⟩,diff⟩
lemma shiftPosition (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (c : Chosen w C e B x a n) (hi : n < 9 * k)
    (cp : ∀ i, i < n → x i = OMA.CurlingLaps.spelling o z m i)
    (win : F3Trace.Window w C e (a + n) j p s f B q r) (long : 2 ≤ q) :
    q = 3 * k ∧ n + 1 = 9 * k ∧ r = 1 := by
  have paid := h.chosenTest c win long
  have test : Test (OMA.CurlingLaps.spelling o z m) n q r := by
    refine ⟨paid.tag,paid.long,paid.fits,?_⟩
    intro i l u
    rw [← cp i (by omega),← cp (i + q) u]
    exact paid.copies _ l u
  have shape := v.shifted d.rise.lt hi.le
  rcases test.shifted shape with ⟨bad,_⟩|⟨eq,l⟩
  · exact False.elim (d.rise.lt.not_ge (bad.le.trans shape.two.le))
  have := win.small
  omega
lemma shiftExit (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ n x a j p s f, n + 1 = 9 * k ∧ Often (weight e) x (n + 1) ∧
      Chosen w C e B x a n ∧ (∀ i, i < n → x i = OMA.CurlingLaps.spelling o z m i) ∧
      F3Trace.Window w C e (a + n) j p s f B (3 * k) 1 := by
  have start : Often (weight e) (OMA.CurlingLaps.spelling o z m) 3 := by
    intro N
    obtain ⟨i,l,one,two,three⟩ := tr N
    refine ⟨i,l,?_⟩
    intro j hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact one
    · exact two
    exact three.trans v.start.symm
  have := v.pos
  obtain ⟨n,x,a,lo,hi,word,c,cp,diff⟩ := h.firstChange start
    (by omega : 3 ≤ 9 * k) (v.shiftedBan h d.rise.lt)
  have ex : ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r ∧ 2 ≤ q := by
    by_contra bad
    apply diff
    refine h.shiftRead d v word c ?_ lo cp
    intro j p s f q r win
    have := win.pos
    by_contra ne
    exact bad ⟨j,p,s,f,q,r,win,by omega⟩
  obtain ⟨j,p,s,f,q,r,win,long⟩ := ex
  obtain ⟨eq,len,one⟩ := h.shiftPosition d v c hi cp win long
  subst q
  subst r
  exact ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
structure MiddleCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  lower : z < r
  upper : r < m
  present : Present (weight e) r
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  keys : ∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ Key w C e B z u d
  onto : ∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ Key w C e B z u d
  small : Low (weight e) z a
  minimum : ∀ u, Low (weight e) z u → a ≤ u
  target : Low (weight e) z b
  exit : Low (weight e) z y
  select : Selection w C e B 0 m r b
  key : Key w C e B z a b
  clip : ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
def PayAtZ (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :=
  ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = t ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j
lemma PayAtZ.toClip (p : PayAtZ w C e B z t y) : ∃ q, ClipPay w C e B q z t y := by
  obtain ⟨n,j,p,s,f,q,win,l,_,r,fo⟩ := p
  exact ⟨q,n,j,p,s,f,win,l,r,fo⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
omit h in
lemma shiftLabels (v : Orbit w C e B g o z b k) (len : n + 1 = 9 * k)
    (c : Chosen w C e B x a n)
    (cp : ∀ i, i < n → x i = OMA.CurlingLaps.spelling o z m i) :
    weight e (a + n - 3 * k) = o (k - 1) ∧ weight e (second (a + n) (3 * k)) = z := by
  have := v.pos
  constructor
  · rw [show a + n - 3 * k = a + (n - 3 * k) by omega,c.text _ (by omega),cp _ (by omega),
      shiftLow _ _ _ (by omega) (by omega),show (n - 3 * k) / 3 = k - 1 + k by omega,v.turn]
  rw [second,ite_eq_right (by omega : 3 * k ≠ 1),show a + n - 3 * k + 1 = a + 6 * k by omega,
    c.text _ (by omega),cp _ (by omega),shiftBase _ _ _ (by omega) (by omega)]
theorem shiftBill (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ y, Low (weight e) z y ∧ PayAtZ w C e B z (o (k - 1)) y := by
  obtain ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩ := h.shiftExit d v tr
  obtain ⟨cmp,sec⟩ := shiftLabels v len c cp
  have := v.pos
  have cheap := h.cheaper_high d.rise.row.toPreferred d.rise.pay
    (lt_of_eq_of_lt cmp (v.stays _).2)
  have diff : weight e (a + n) ≠ m := by
    intro eq
    have lt := h.forkPrice win.fork
    rw [eq] at lt
    exact cheap.not_ge lt.le
  have low : weight e (a + n) < z := by
    rcases lt_or_gt_of_ne (d.rise.row.least _ _ _ win.fork) with lt|gt
    · exact lt
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    rw [c.text _ le_rfl] at gt diff
    apply False.elim
    apply diff
    apply h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
    intro i l r
    rw [cp _ r]
    exact (v.smallLabel (i := i) (m := m) (by omega)).trans_lt gt
  have small : Low (weight e) z (weight e (a + n)) := ⟨d.rise.row.present _,low⟩
  obtain ⟨_,_,key⟩ := h.anchorOnto d small
  obtain ⟨i,eq,fo⟩ := h.keyedSplit key d.rise.row.toPreferred win.fork
  exact ⟨_,small,a + n,s,p,s,f,3 * k,actualSplit win,cmp,sec,rfl,i,eq,fo⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b m r y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectSource (p : Selection w C e B 0 m a y)
    (p' : Selection w C e B 0 m b y) : a = b := by
  obtain ⟨n,g,eq⟩ := p
  obtain ⟨i,g',eq'⟩ := p'
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  obtain ⟨_,_,_,_,q',win',cmp',src'⟩ := g'.hit
  have u := h.completeSplit win cmp (show weight e (n - 3 * q) = a from src)
  have v := h.completeSplit win' cmp' (show weight e (i - 3 * q') = b from src')
  have base := u.base.trans v.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork u.fork (x := i) (y := i - q') (eq.trans eq'.symm) base
  have same := F3Trace.forkUnique fork v.fork
  rw [← u.source,← v.source]
  rcases lt_trichotomy (weight e (n - 3 * q)) (weight e (i - 3 * q')) with lt|yes|gt
  · have := h.separated u.lt lt v.lt u.offset v.offset
    omega
  · exact yes
  have := h.separated v.lt gt u.lt v.offset u.offset
  omega
lemma anchoredSelection (d : Anchored w C e B M z m)
    (p : Present (weight e) r) (l : z < r) (u : r < m) :
    ∃ a b y, Low (weight e) z a ∧ (∀ t, Low (weight e) z t → a ≤ t) ∧
      Low (weight e) z b ∧ Low (weight e) z y ∧ Selection w C e B 0 m r b ∧
      Key w C e B z a b ∧ PayAtZ w C e B z a y := by
  obtain ⟨b,lb,tr,sel⟩ := h.lowImages d p l u
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d lb
  obtain ⟨y,ly,bill⟩ := h.shiftBill d v tr
  refine ⟨_,b,y,v.stays (k - 1),?_,lb,ly,sel,v.previous,bill⟩
  intro t lt
  obtain ⟨_,clip⟩ := bill.toClip
  obtain ⟨_,la,_,key⟩ := h.regularLast d.rise (d.regular t lt)
  exact h.clip_key clip ly.2 key la.2
theorem toMiddleCase (d : Anchored w C e B M z m) :
    ∃ r a b y, MiddleCase w C e B M z m r a b y := by
  obtain ⟨r,p,l,u⟩ := h.hasMiddle d.rise
  obtain ⟨a,b,y,la,mn,lb,ly,sel,key,bill⟩ := h.anchoredSelection d p l u
  refine ⟨r,a,b,y,d.rise,l,u,p,?_,?_,fun _ => h.anchorOnto d,la,mn,lb,ly,sel,key,bill⟩
  · intro i lo hi
    obtain ⟨a',b',_,la',mn',_,_,sel',key',_⟩ :=
      h.anchoredSelection d (d.rise.row.present i) lo hi
    have aa := le_antisymm (mn _ la') (mn' _ la)
    subst a'
    have bb := h.keyRight key key'
    subst b'
    exact h.selectSource sel' sel
  intro t lt
  obtain ⟨c,lc,_,kc⟩ := h.regularLast d.rise (d.regular t lt)
  exact ⟨c,lc,kc⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m r t y z : ℕ}
structure Steep (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  present : Present (weight e) r
  lower : z < r
  upper : r < m
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  next : ∀ t, Low (weight e) z t → HighJump w C e B z m t r
  head : StartRise (weight e) m z b
  target : b = r ∨ Low (weight e) z b
  select : Selection w C e B 0 m r b
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma steepHead (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t)
    (p : Present (weight e) r) (lo : z < r) (hi : r < m) :
    ∃ b, StartRise (weight e) m z b ∧ Present (weight e) b ∧ b ≠ z ∧ b < m ∧
      Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d p lo hi
  obtain ⟨ne,top⟩ := h.maxExit d tr sel
  have seen : Present (weight e) b := (threeOften tr).present (i := 2) (by decide)
  refine ⟨b,?_,seen,ne,top,sel⟩
  rcases ne.lt_or_gt with lt|gt
  · obtain ⟨_,jump⟩ := h.highJump d (none b ⟨seen,lt⟩)
    exact h.jumpHead d jump tr
  exact startPair d.row tr gt top
theorem steepCase (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t) :
    ∃ r b, Steep w C e B M z m r b := by
  obtain ⟨r,p,lo,hi⟩ := h.hasMiddle d
  obtain ⟨b,head,seen,ne,top,sel⟩ := h.steepHead d none p lo hi
  have unique (i) (l : z < weight e i) (u : weight e i < m) : weight e i = r := by
    obtain ⟨c,head',_,_,_,sel'⟩ := h.steepHead d none (d.row.present i) l u
    have eq := (h.startUnique head head').2
    subst c
    exact h.selectSource sel' sel
  have middle {a} (s : Present (weight e) a) (l : z < a) (u : a < m) : a = r := by
    obtain ⟨i,_,rfl⟩ := s 0
    exact unique i l u
  refine ⟨r,b,d,p,lo,hi,unique,?_,head,?_,sel⟩
  · intro t lt
    obtain ⟨y,jump⟩ := h.highJump d (none t lt)
    have ps : Present (weight e) y := (twoOften jump.choice.seen).present (i := 1) (by decide)
    have eq := middle ps jump.high jump.low
    exact eq ▸ jump
  rcases ne.lt_or_gt with lt|gt
  · exact Or.inr ⟨seen,lt⟩
  exact Or.inl (middle seen gt top)
lemma steepNoLow (d : Steep w C e B M z m r b)
    (p : OMA.CurlingWords.Pair (weight e) m t) (low : t < z) : False := by
  obtain ⟨_,start,_⟩ := h.riseAfterMax d.rise p low
  exact low.ne (h.startUnique start d.head).1
lemma steepPrice (d : Steep w C e B M z m r b) (i : ℕ) :
    price w C e B (weight e i) ≤ price w C e B r := by
  have seen := d.rise.row.present i
  rcases lt_trichotomy (weight e i) z with lt|eq|gt
  · exact (h.payRise (d.next _ ⟨seen,lt⟩).pay).2.le
  · obtain ⟨j,_,hit⟩ := d.present 0
    rw [eq,← hit]
    exact h.priceMin d.rise.row.toPreferred j
  rcases (d.rise.row.top i).eq_or_lt with eq|lt
  · rw [eq]
    have pay := h.selectPrice d.select
    rcases d.target with same|low
    · rw [same] at pay
      exact pay.le
    exact (pay.trans (h.payRise (d.next b low).pay).2).le
  rw [d.unique i gt lt]
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingCycle
variable {z m r b s p i n k q t : ℕ} {x : ℕ → ℕ}
def highWord (z m r b s p i : ℕ) :=
  if i = 0 then s else
  if (i + 5) % p = 0 then r else
  if (i + 5) % p = 6 then b else
  if (i + 5) % p = 2 ∨ (i + 5) % p = 4 then m else z
structure HighTurn (z m r b s p : ℕ) : Prop where
  low : z < r
  high : r < m
  start : z < s
  size : (p = 6 ∧ b = r) ∨ (p = 7 ∧ b < z)
def Root (p k : ℕ) := k + 5 = p ∨ k + 5 = 2 * p ∨ k + 5 = 3 * p
namespace HighTurn
variable (v : HighTurn z m r b s p)
include v
lemma bounds : 6 ≤ p ∧ p ≤ 7 := by
  have := v.size
  omega
lemma first : highWord z m r b s p 1 = b ∧
    highWord z m r b s p p = z ∧ highWord z m r b s p (2 * p - 1) = m := by
  rcases v.size with ⟨rfl,rfl⟩|⟨rfl,_⟩
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩
lemma turnEq (l : 0 < i) :
    highWord z m r b s p i = highWord z m r b s p (p + i) := by
  have := v.bounds
  simp only [highWord,ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : p + i ≠ 0)]
  rw [show p + i + 5 = i + 5 + p by omega,Nat.add_mod_right]
lemma rootBefore (lo : 3 ≤ n) (hi : n < 3 * p) :
    ∃ k, Root p k ∧ k < n ∧ n ≤ k + p := by
  have := v.bounds
  unfold Root
  by_cases l : n + 5 ≤ 2 * p
  · exact ⟨p - 5,by omega⟩
  by_cases u : n + 5 ≤ 3 * p
  · exact ⟨2 * p - 5,by omega⟩
  exact ⟨3 * p - 5,by omega⟩
lemma block (rt : Root p k) :
    highWord z m r b s p k = r ∧ highWord z m r b s p (k + 1) = z ∧
    highWord z m r b s p (k + 2) = m ∧ highWord z m r b s p (k + 3) = z ∧
    highWord z m r b s p (k + 4) = m ∧ highWord z m r b s p (k + 5) = z ∧
    highWord z m r b s p (k + 6) = b ∧ (p = 7 → highWord z m r b s p (k + 7) = r) := by
  unfold Root at rt
  rcases v.size with ⟨rfl,rfl⟩|⟨rfl,_⟩
  · rcases show k = 1 ∨ k = 7 ∨ k = 13 by omega with rfl|rfl|rfl
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by omega⟩
  rcases show k = 2 ∨ k = 9 ∨ k = 16 by omega with rfl|rfl|rfl
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
lemma marked (l : 0 < i) (hit : highWord z m r b s p i = r) : (i + 5) % p = 0 := by
  have := v.low
  have := v.high
  simp only [highWord,ite_eq_right l.ne'] at hit
  split at hit
  · assumption
  split at hit
  · rcases v.size with ⟨rfl,_⟩|⟨_,_⟩
    · omega
    omega
  split at hit
  · omega
  omega
lemma before (rt : Root p k) (lt : 1 < k) : highWord z m r b s p (k - 1) ≠ r := by
  intro eq
  have h := v.marked (by omega) eq
  unfold Root at rt
  rcases v.size with ⟨rfl,_⟩|⟨rfl,_⟩
  · omega
  omega
lemma samePhase (l : 0 < i) (u : 0 < q) (len : 2 * q ≤ 3 * p)
    (a : highWord z m r b s p i = r ∨ highWord z m r b s p i = b)
    (eq : highWord z m r b s p i = highWord z m r b s p (i + q)) : q = p := by
  have := v.low
  have := v.high
  by_cases main : highWord z m r b s p i = r
  · have one := v.marked l main
    have two := v.marked (by omega) (eq.symm.trans main)
    rcases v.size with ⟨rfl,_⟩|⟨rfl,_⟩
    · omega
    omega
  have aux := a.resolve_left main
  have aux' := eq.symm.trans aux
  rcases v.size with ⟨_,rfl⟩|⟨rfl,small⟩
  · exact False.elim (main aux)
  have low (j : ℕ) (pos : 0 < j) (hit : highWord z m r b s 7 j = b) : (j + 5) % 7 = 6 := by
    simp only [highWord,ite_eq_right pos.ne'] at hit
    split at hit
    · omega
    split at hit
    · assumption
    split at hit
    · omega
    omega
  have one := low _ l aux
  have two := low _ (by omega) aux'
  omega
end HighTurn
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m r z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma steepHigh (d : Steep w C e B M z m r b) :
    ∃ s, r ≤ s ∧ Triple (weight e) s r z := by
  obtain ⟨s,le,p⟩ := h.fromAbove d.rise.row d.present d.upper
  obtain ⟨x,i,o,l,u,g⟩ := h.pickPair p
  have last : x 2 = z := by
    by_contra ne
    obtain ⟨_,_,_,_,q,_,win⟩ := h.windowAt d.rise.row.toPreferred g ne
    have eq := g.twoLocal _ _ _ _ _ _ win
    have lt := h.forkPrice win.fork
    rw [show i + 2 - q = i + 1 by omega,g.text _ (by decide),u] at lt
    exact lt.not_ge (h.steepPrice d _)
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,u,last] at tr
  exact ⟨s,le,tr⟩
lemma steepLow (d : Steep w C e B M z m r b) (low : Low (weight e) z b) :
    Triple (weight e) r b r := by
  have pair := (d.next b low).choice.seen
  have lt := low.2.trans d.lower
  obtain ⟨i,le,g⟩ := h.wordAbove d.rise.row (n := 1) (twoOften pair) (by
    intro j hj
    rw [show j = 0 by omega]
    exact lt) d.upper
  change r ≤ weight e i at le
  have one : weight e (i + 1) = b := g 0 (by decide)
  have two : weight e (i + 2) = r := g 1 (by decide)
  have ne : weight e i ≠ m := by
    intro eq
    have post := d.rise.row.pair i
    rw [eq,one] at post
    exact h.steepNoLow d post low.2
  have first := d.unique i (d.lower.trans_le le) (lt_of_le_of_ne (d.rise.row.top i) ne)
  have tr := d.rise.row.triple i
  rwa [first,one,two] at tr
theorem steepStart (d : Steep w C e B M z m r b) :
    ∃ s p, HighTurn z m r b s p ∧ Often (weight e) (highWord z m r b s p) 3 := by
  rcases d.target with eq|low
  · subst b
    obtain ⟨s,le,tr⟩ := h.steepHigh d
    refine ⟨s,6,⟨d.lower,d.upper,d.lower.trans_le le,.inl ⟨rfl,rfl⟩⟩,(threeOften tr).change ?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    all_goals rfl
  refine ⟨r,7,⟨d.lower,d.upper,d.lower,.inr ⟨rfl,low.2⟩⟩,
    (threeOften (h.steepLow d low)).change ?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  all_goals rfl
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingCycle
variable {z m r b s p i n k q t : ℕ} {x : ℕ → ℕ}
namespace HighTurn
variable (v : HighTurn z m r b s p) (u : Test x n q t)
    (hi : n < 3 * p) (cp : ∀ i, i < n → x i = highWord z m r b s p i)
    (clip : t = 1 → x (n - q) ≠ m ∧ x (n - q + 1) ≠ m)
include v u hi cp clip
lemma notWhole : q ≠ p := by
  intro eq
  subst q
  have := u.tag
  have := u.fits
  have := v.bounds
  by_cases l : n + 1 + t ≤ 3 * p
  · have e := u.copies 0 (by omega) (by omega)
    rw [Nat.zero_add,cp 0 (by omega),cp p (by omega),v.first.2.1] at e
    exact v.start.ne' e
  apply (clip (by omega)).1
  rw [cp _ (by omega),show n - p = 2 * p - 1 by omega,v.first.2.2]
lemma missed (pos : 0 < i) (fit : i < n)
    (mark : highWord z m r b s p i = r ∨ highWord z m r b s p i = b)
    (left : 3 * q < n + 1 + t) : i + 3 * q < n + 1 + t := by
  have := u.long
  have := u.tag
  have := u.fits
  by_contra! le
  apply v.notWhole u hi cp clip
  by_cases early : i + q < n
  · have eq := u.copies i le early
    rw [cp _ fit,cp _ early] at eq
    exact v.samePhase pos (by omega) (by omega) mark eq
  have eq := u.copies (i - q) (by omega) (by omega)
  rw [show i - q + q = i by omega,cp _ (by omega),cp _ fit] at eq
  rw [← eq] at mark
  apply v.samePhase (by omega) (by omega) (by omega) mark
  rwa [show i - q + q = i by omega]
theorem highTest (rt : Root p k) (lo : k < n) (end_ : n ≤ k + p) :
    (n = 3 ∧ q = 2 ∧ t = 1 ∧ x 0 = x 2) ∨
    (n = k + 6 ∧ q = 2 ∧ t = 0) := by
  have := u.long
  have := u.tag
  have := u.fits
  have := v.bounds
  by_cases left : 3 * q < n + 1 + t
  · right
    obtain ⟨zero,_,_,_,four,_,six,_⟩ := v.block rt
    have pos : 0 < k := by unfold Root at rt; omega
    have near := v.missed u hi cp clip pos lo (.inl zero) left
    have far : n ≤ k + 6 := by
      by_contra! bad
      have := v.missed u hi cp clip (by omega) bad (.inr six) left
      omega
    have two : q = 2 := by omega
    by_cases tag : t = 1
    · obtain ⟨l,r'⟩ := clip tag
      rcases show n = k + 5 ∨ n = k + 6 by omega with short|long
      · exact False.elim (r' ((cp _ (by omega)).trans (by rwa [show n - q + 1 = k + 4 by omega])))
      exact False.elim (l ((cp _ (by omega)).trans (by rwa [show n - q = k + 4 by omega])))
    exact ⟨by omega,two,by omega⟩
  by_cases next : 1 + q < n
  · have eq := u.copies 1 (by omega) next
    rw [cp _ (by omega),cp _ next] at eq
    exact False.elim (v.notWhole u hi cp clip
      (v.samePhase (by decide) (by omega) (by omega) (.inr v.first.1) eq))
  have eq := u.copies 0 (by omega) (by omega)
  rw [show 0 + q = 2 by omega] at eq
  exact .inl ⟨by omega,by omega,by omega,eq⟩
end HighTurn
end OMA.CurlingCycle

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j l u f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b k m n p q r s t z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clippedBelow (row : BaseRow w C e B M z m)
    (g : Chosen w C e B x a n) (big : 2 ≤ q)
    (win : F3Trace.Window w C e (a + n) j l u f B q 1) :
    x (n - q) ≠ m ∧ x (n - q + 1) ≠ m := by
  have := g.fit _ _ _ _ _ _ win
  have one := (h.higher win).trans_le (row.top _)
  have two := (h.after win big).trans_le (row.top _)
  rw [show a + n - q = a + (n - q) by omega,g.text _ (by omega)] at one
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,g.text _ (by omega)] at two
  exact ⟨one.ne,two.ne⟩
lemma earlyHigh (d : Steep w C e B M z m r b) (v : HighTurn z m r b s p)
    (g : Chosen w C e B x a 3) (cp : ∀ i, i < 3 → x i = highWord z m r b s p i)
    (same : x 0 = x 2) (win : F3Trace.Window w C e (a + 3) j l u f B 2 1) : False := by
  have first := (cp 1 (by decide)).trans v.first.1
  have low : b < z ∧ x 2 = r := by
    rcases v.size with ⟨rfl,_⟩|⟨rfl,lt⟩
    · have i0 : x 0 = s := cp 0 (by decide)
      have i2 : x 2 = z := cp 2 (by decide)
      exact False.elim (v.start.ne' (i0.symm.trans (same.trans i2)))
    exact ⟨lt,cp 2 (by decide)⟩
  have := win.fits
  have high := h.after win (by decide)
  rw [show a + 3 - 2 + 1 = a + 2 by omega,show a + 3 + 1 - 3 * 2 = a - 2 by omega,
    g.text _ (by decide),low.2] at high
  have top : weight e (a - 2) = m := by
    rcases (d.rise.row.top (a - 2)).eq_or_lt with eq|lt
    · exact eq
    exact False.elim (high.ne' (d.unique _ (d.lower.trans high) lt))
  have left : weight e (a - 2 + 1) = b := by
    rw [h.trail win (i := a - 2 + 1) (by omega) (by omega),
      show a - 2 + 1 + 2 = a + 1 by omega,g.text _ (by decide),first]
  have post := d.rise.row.pair (a - 2)
  rw [top,left] at post
  exact h.steepNoLow d post low.1
lemma highRead (d : Steep w C e B M z m r b) (v : HighTurn z m r b s p)
    (g : Chosen w C e B x a n) (hi : n < 3 * p)
    (cp : ∀ i, i < n → x i = highWord z m r b s p i)
    (rt : Root p k) (lo : k < n) (end_ : n ≤ k + p)
    (win : F3Trace.Window w C e (a + n) j l u f B q t) :
    q = 1 ∨ (n = k + 6 ∧ q = 2 ∧ t = 0) := by
  have := win.pos
  by_cases eq : q = 1
  · exact .inl eq
  have big : 2 ≤ q := by omega
  have clip : t = 1 → x (n - q) ≠ m ∧ x (n - q + 1) ≠ m := by
    intro h1
    subst t
    exact h.clippedBelow d.rise.row g big win
  rcases v.highTest (h.chosenTest g win big) hi cp clip rt lo end_ with
    ⟨rfl,rfl,rfl,same⟩|ok
  · exact False.elim (h.earlyHigh d v g cp same win)
  exact .inr ok
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b k m n p r s z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma highSix (d : Steep w C e B M z m r b) (v : HighTurn z m r b s p)
    (g : Chosen w C e B x a (k + 6)) (o : Often (weight e) x (k + 6 + 1))
    (hi : k + 6 < 3 * p) (cp : ∀ i, i < k + 6 → x i = highWord z m r b s p i)
    (rt : Root p k) : x (k + 6) = b := by
  obtain ⟨zero,one,two,three,four,five,_,_⟩ := v.block rt
  have x0 := (cp _ (by omega)).trans zero
  have x1 := (cp _ (by omega)).trans one
  have x2 := (cp _ (by omega)).trans two
  have x3 := (cp _ (by omega)).trans three
  have x4 := (cp _ (by omega)).trans four
  have x5 := (cp _ (by omega)).trans five
  have := v.bounds
  have := d.rise.lt
  have ne : x (k + 6) ≠ z := by
    rw [← x5]
    exact h.wordDouble g (by omega) (show x (k + 5) ≤ x (k + 4) by omega)
  have diff : x (k + 6) ≠ m := by
    intro eq
    have bad := h.wordOrder o (k + 1) 2 (by decide) (by omega) (by
      intro j l u
      rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
      · exact x2.trans x4.symm
      · exact x3.trans x5.symm
      exact x4.trans eq.symm)
    change x (k + 1) < x (k + 3) at bad
    omega
  refine h.selected ?_ d.select
  refine Or.resolve_left (h.byOther d.rise.row.toPreferred g ne d.rise.pick ?_) diff
  intro j l u f q t win
  rcases h.highRead d v g hi cp rt (by omega) (by omega) win with rfl|⟨_,rfl,rfl⟩
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x (k + 4) = x (k + 5) := (h.localFull g win).2.1
      omega
    exact .inl (g.oneSlot (by omega) x5)
  right
  refine ⟨rfl,?_,?_⟩
  · rw [show a + (k + 6) - 2 = a + (k + 4) by omega,g.text _ (by omega),x4]
  change weight e (a + (k + 6) - 3 * 2) = r
  rw [show a + (k + 6) - 3 * 2 = a + k by omega,g.text _ (by omega),x0]
theorem highStep (d : Steep w C e B M z m r b) (v : HighTurn z m r b s p)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1)) (lo : 3 ≤ n)
    (hi : n < 3 * p) (cp : ∀ i, i < n → x i = highWord z m r b s p i) :
    x n = highWord z m r b s p n := by
  obtain ⟨k,rt,l,u⟩ := v.rootBefore lo hi
  obtain ⟨zero,one,two,three,four,five,six,seven⟩ := v.block rt
  by_cases end_ : n = k + 6
  · subst n
    exact (h.highSix d v g o hi cp rt).trans six.symm
  have loc : LocalOnly w C e B (a + n) := by
    intro j l' u' f q t win
    exact (h.highRead d v g hi cp rt l u win).resolve_right fun test => end_ test.1
  have x0 := (cp k l).trans zero
  have := d.rise.lt
  have := d.lower
  have := v.bounds
  by_cases fst : n = k + 1
  · subst n
    rw [one]
    have before := v.before rt (by omega)
    have diff : x (k - 1) ≠ x k := by rwa [cp _ (by omega),x0]
    exact h.localBase d.rise.row.toPreferred g loc diff (show z < x k by omega)
  have x1 := (cp _ (by omega)).trans one
  by_cases snd : n = k + 2
  · subst n
    rw [two]
    exact h.nextUp d.rise g loc (by omega) (show z < x k by omega) x1
  have x2 := (cp _ (by omega)).trans two
  by_cases third : n = k + 3
  · subst n
    rw [three]
    exact h.localBase d.rise.row.toPreferred g loc
      (show x (k + 1) ≠ x (k + 2) by omega) (show z < x (k + 2) by omega)
  have x3 := (cp _ (by omega)).trans three
  by_cases fourth : n = k + 4
  · subst n
    rw [four]
    exact h.nextUp d.rise g loc (by omega) (show z < x (k + 2) by omega) x3
  have x4 := (cp _ (by omega)).trans four
  by_cases fifth : n = k + 5
  · subst n
    rw [five]
    exact h.localBase d.rise.row.toPreferred g loc
      (show x (k + 3) ≠ x (k + 4) by omega) (show z < x (k + 4) by omega)
  have fin : n = k + 7 := by omega
  subst n
  rw [seven (by omega)]
  have x5 := (cp _ (by omega)).trans five
  have x6 := (cp _ (by omega)).trans six
  have bl : b < z := by have := v.size; omega
  have low : Low (weight e) z b := ⟨by rw [← x6]; exact o.present (by omega),bl⟩
  have jump := d.next b low
  exact h.repeatFollower jump.choice jump.pay g o (by omega) x6
    (fun _ _ _ _ _ _ win => h.onlyClip g loc (show x (k + 5) ≠ x (k + 6) by omega) win)
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
abbrev fiveCode := [0,2,0,0,1]
def wideEarly (r : ℕ) (u : Bool) : List Tag :=
  if r = 0 then if u then [CLO,CLJ] else [CLO]
  else if u then [PLO,PLJ,PJL,PJO] else [PLO,PJL,PJO]
def wideLate (r : ℕ) (u : Bool) : List Tag :=
  if u then [PJO,PJL] else if r = 0 then [PJO,PJL,CLJ,PLJ] else [PJO,PJL,PLJ]
def wideAnswers (r : ℕ) (u : Bool) : List (List ℕ) :=
  if r = 0 then if u then [longB] else [smallB,fiveCode]
  else if u then [longA] else [smallA]
set_option maxHeartbeats 2000000 in
lemma wideCert :
    cert [PLO,PLJ,PJL,PJO] [PJO,PJL] [longA] 11 [1] = true ∧
    cert [PLO,PJL,PJO] [PJO,PJL,PLJ] [smallA] 11 [1] = true ∧
    cert [CLO] [PJO,PJL,CLJ,PLJ] [smallB,fiveCode] 11 [1] = true ∧
    canPay fiveCode [PJO,PJL,CLJ] = false := by
  decide +kernel
lemma widePaths (d : Route v 1 n (wideEarly r c₀) (wideLate r c₀)) (st : v 0 = 1) (pos : 0 < n) :
    EndsAs v n (wideAnswers r c₀) := by
  unfold wideEarly wideLate wideAnswers at *
  by_cases eq : r = 0
  · simp only [eq,ite_true] at *
    cases c₀
    · exact d.first st pos wideCert.2.2.1
    exact d.first st pos first_table.2.2.1
  simp only [ite_eq_right eq] at *
  cases c₀
  · exact d.first st pos wideCert.2.1
  exact d.first st pos wideCert.1
lemma wideHead (p : Charge w f A.len X X O j r)
    (ok : Charge w f A.len X X Y j r → c₀ = true) :
    covered w f A.len X O Y j (wideEarly r c₀) := by
  intro b mem paid
  have flag : b.1 = r := by
    rcases p.clip with m|m <;> rcases paid.clip with u|u <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> subst r
  · cases c₀ <;> decide
  · rw [ok paid]; decide
  · cases c₀ <;> decide
  · rw [ok paid]; decide
  · cases c₀ <;> decide
  cases c₀ <;> decide
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma wideTail (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (p : Charge w f A.len X X O j r) (ok : c₀ = true → Charge w f A.len X X Y j r) :
    covered w f A.len X O Y k (wideLate r c₀) := by
  intro t mem paid
  have no (a : Charge w f A.len X X O k r) := lt.ne (h.offset_same p a)
  have one (a : Charge w f A.len X X Y k r) : c₀ = false := by
    cases c₀ with
    | false => rfl
    | true => exact (lt.ne (h.offset_same (ok rfl) a)).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · have := (show Charge w f A.len X X O k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    exact (no paid).elim
  · have := (show Charge w f A.len X X Y k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have eq := h.suffix_unique p.suffix paid.suffix
      change X.1-j+0 = X.1-k+X.1 at eq
      have := b.short
      omega
    exact (no paid).elim
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · cases c₀ with
      | false => decide
      | true =>
        have eq := h.suffix_unique (ok rfl).suffix paid.suffix
        change X.1-j+0 = X.1-k+X.1 at eq
        have := b.short
        omega
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c₀ <;> decide
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c₀ <;> decide
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
structure FiveRead (w : Line) (A C : Marker) (f : ℕ → ℤ) (X O Y : ℤ × Line)
    (j k : ℤ) (g : ℕ) : Prop where
  len : g = 5
  book : Occurs (digits w A C X g) fiveCode
  order : j < k
  start : Charge w f A.len X X O j 0
  tail : Charge w f A.len X X Y k 1
lemma fivePaid (sup : Supported w f A.len X O Y j k v 1 g)
    (l : fiveCode.length = g) (txt : Occurs v fiveCode)
    (cl : covered w f A.len X O Y k (wideLate 0 false)) :
    Charge w f A.len X X Y k 1 := by
  by_contra bad
  have stop : covered w f A.len X O Y k [PJO,PJL,CLJ] := by
    intro t mem p
    have got := cl t mem p
    change t ∈ [PJO,PJL,CLJ,PLJ] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    exact (bad p).elim
  have e := txt.payment (F:=[PJO,PJL,CLJ]) (by rw [l]; exact sup.gives le_rfl stop sup.stop)
  exact Bool.false_ne_true (wideCert.2.2.2.symm.trans e)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fiveRead (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g)
    (short : Supported w f A.len X O Y j k (digits w A C X n) n n)
    (lt : n < g) (high : ∃ i, i < g ∧ digits w A C X g i = 2)
    (kill : ∀ H, halfKey H = true → Occurs (digits w A C X g) H → H.length = g → False) :
    FiveRead w A C f X O Y j k g := by
  classical
  obtain ⟨jk,r,p⟩ := sup.first_high rfl high
  let u := decide (Charge w f A.len X X Y j r)
  have ok : Charge w f A.len X X Y j r ↔ u = true := by simp [u]
  have tail := h.wideTail hi.nn lo jk p ok.mpr
  obtain ⟨H,mem,len,read⟩ := widePaths (sup.route (wideHead p ok.mp) tail (by decide))
    sup.first sup.pos
  by_cases yes : u = true
  · have dead : deadShorter H [PJO,PJL] = true := by
      rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [yes] at mem <;>
        simp only [wideAnswers,ite_true,ite_false,one_ne_zero,List.mem_singleton] at mem <;> subst H
      · exact bookEnds.2.1
      exact bookEnds.1
    rw [yes] at tail
    exact (deadEnd dead read len short.pos lt (short.gives le_rfl tail short.stop)).elim
  have no : u = false := Bool.eq_false_iff.mpr yes
  rw [no] at mem tail
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · change H ∈ [smallB,fiveCode] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact (kill _ bookEnds.2.2.2 read len).elim
    exact ⟨len.symm,read,jk,p,fivePaid sup len read tail⟩
  change H ∈ [smallA] at mem
  rw [List.mem_singleton] at mem
  subst H
  exact (kill _ bookEnds.2.2.1 read len).elim
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
structure FiveSetup (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z a y : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  lo : BreakAt X O k
  hi : BreakAt O Y j
  pos : 0 < countOf w A C S a
  middle : countOf w A C S a < countOf w A C S y
  bigger : countOf w A C S y < countOf w A C S z
  short : 2*countOf w A C S a < countOf w A C S z
  base : token w A C S z (countOf w A C S a-1) = X
  step : token w A C S y (countOf w A C S a-1) = Y
  co : SuffixAt w f O (incoming w A C S z) (O.1-j)
  two : binary w A C X Y (countOf w A C S z)
  read : FiveRead w A C f X O Y j k (countOf w A C S z)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
lemma fiveSetup : ∃ O X Y j k, FiveSetup w A C S f z a y O X Y j k := by
  obtain ⟨n,j,p,s,u,q,win,rfl,second',rfl,i,tag,fo⟩ := mc.clip
  obtain ⟨O,gate⟩ := h.gate_exists
  have row := mc.rise.row
  have key := mc.key
  have lower := mc.exit.2
  obtain ⟨_,_,ey⟩ := mc.onto _ mc.exit
  have proper : CheapEnd w A C S e (weight e n) := by
    apply h.clipEnd win
    intro c k act
    obtain ⟨i',tag',p'⟩ := h.keyedSplit ey row.toPreferred act
    have := forkUnique (h.moveFork p' (x:=n) (y:=i) rfl (tag'.trans tag.symm)) fo
    have := win.pay.shift
    omega
  have fork := h.clipped_fork win fo (by rwa [tag])
  rw [tag] at fork
  unfold TripFork at fork
  have two := ForkList.two fork (h.key_step key mc.target.2)
  have small := h.higher win
  obtain ⟨d,hi,ak⟩ := h.upper_split gate win
  rw [second'] at ak
  obtain ⟨k,lo⟩ := h.lower_split gate row.toPreferred (i:=n-q) rfl
    (small.trans lower) fork.outer
  have known : Known w f (token w A C S z (countOf w A C S (weight e (n-q))-1)) := by
    have := fork.short
    have := fork.pos
    rw [←tag] at *
    exact h.knownA i _ (by omega)
  let X := token w A C S z (countOf w A C S (weight e (n-q))-1)
  let Y := token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1)
  have x : binary w A C X Y (countOf w A C S z) := by
    intro m l
    dsimp only [X,Y,token]
    rw [self_shift fork.bigger.le]
    exact two m l
  have tiny := h.read_max gate known lo hi (row.present n) (x.take fork.bigger.le)
    fork.pos fork.middle rfl (Or.inr proper)
  have full := h.read_preferred gate known lo hi row.toPreferred row.minimum x
  refine ⟨O,X,Y,d,k,gate,lo,hi,fork.pos,fork.middle,fork.bigger,fork.short,rfl,rfl,ak,x,
    h.fiveRead lo hi full tiny fork.bigger ?_ ?_⟩
  · let t := countOf w A C S (weight e (n-q))-1
    have := fork.pos
    have := fork.middle
    have := fork.bigger
    refine ⟨t+1+(countOf w A C S z-countOf w A C S (weight e n)),
      by unfold t; omega,(digitAt (by omega) (by unfold t; omega)).resolve_left ?_⟩
    intro bad
    have eq := (digitLow (by omega) (by unfold t; omega)).mp bad
    rw [show t+1+(countOf w A C S z-countOf w A C S (weight e n))-1=
      t+(countOf w A C S z-countOf w A C S (weight e n)) by omega] at eq
    exact fork.diff eq.symm
  intro H dead occ len
  exact h.key_death row.toPreferred gate hi x key mc.target.2 fork.short occ len dead
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k s : ℤ}
variable {e : ℕ → ℤ} {a b i m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma keyedAside (d : MiddleCase w C e B M z m r a b y)
    (low : weight e n < z) (tag : weight e i = z)
    (first : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) k)
    (cp : w (e n + k) = w (e t + k))
    (f : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) s) : False := by
  obtain ⟨_,_,key⟩ := d.onto _ ⟨d.rise.row.present _,low⟩
  obtain ⟨l,eq,g⟩ := h.keyedSplit key d.rise.row.toPreferred f
  have off := F3Trace.forkUnique first (h.moveFork g (x := n) (y := i) rfl (eq.trans tag.symm))
  subst s
  have := f.high
  have := f.low
  omega
theorem middleWindow (d : MiddleCase w C e B M z m r a b y)
    (nr : weight e n = r) (ty : weight e t = y) (tag : weight e i = z)
    (base : ForkAt w C (e t) (e (t + 1)) (e i) (e (i + 1)) k)
    (fo : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j) (lt : k < j) :
    ∃ l p f q c, F3Trace.Window w C e l j p j f B q c ∧
      weight e l = r ∧ weight e (l - q) = y := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨l,late,hit⟩ := d.present K
  have main := h.moveFork fo (x := l) (y := t) (nr.trans hit.symm) rfl
  obtain ⟨p,s,f,q,c,win⟩ := off _ late t j main
  have shift := win.pay.shift
  have early := lt.trans_le shift
  have low := lt_of_eq_of_lt ty d.exit.2
  have cp := (win.fork.common _ base.nn early).symm.trans (main.common _ base.nn lt)
  have split : ForkAt w C (e (l - q)) (e (l - q + 1)) (e i) (e (i + 1)) k := by
    refine ⟨h.step _,h.step _,base.nn,by have := win.fork.before; omega,base.before,?_,
      cp.trans base.high,base.low⟩
    intro u lo hi
    exact (win.fork.common _ lo (hi.trans early)).symm.trans
      ((main.common _ lo (hi.trans lt)).trans (base.common _ lo hi))
  have small : weight e (l - q) < z := by
    rcases lt_trichotomy (weight e (l - q)) z with lo|eq|gt
    · exact lo
    · exact False.elim (d.rise.row.least _ _ _ split eq)
    rcases (d.rise.row.top (l - q)).eq_or_lt with top|below
    · have l' : LateSplit w C e (weight e i) (weight e (l - q)) := by
        rw [tag,top]
        exact d.rise.pick.late
      have late' := h.lateAt l' split
      exact False.elim (low.not_ge (tag.ge.trans (h.clippedHigher base late').le))
    have eq := d.unique _ gt below
    exact False.elim (h.coding.different win.fork (hit.trans eq.symm))
  have same : weight e (l - q) = weight e t := by
    by_contra ne
    have diff : e (l - q + 1) - e (l - q) ≠ e (t + 1) - e t := by
      rw [← h.val,← h.val]
      omega
    obtain ⟨_,_,left|right⟩ := h.layout.fork (h.step _) (h.step _) (h.late _) (h.late _) diff
    · exact h.keyedAside d small tag split cp left
    exact h.keyedAside d low tag base cp.symm right
  have eq := F3Trace.forkUnique (h.moveFork win.fork (x := l) (y := t) rfl same) main
  subst s
  exact ⟨l,p,f,q,c,win,hit,same.trans ty⟩
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace FiveSetup
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma ne : X ≠ Y := digit_ne (d.lo.chain d.hi).2.less
lemma lettersAt (l : i < g-1) (le : g ≤ 5) :
    selfList w A C g i = if g = i+3 then Y else X := by
  have len := d.read.len
  have a := from_table d.read.book (show fiveCode.length = countOf w A C S z from len.symm)
    l (by omega)
  split
  · have : g-2-i = 1 := by omega
    rw [this] at a
    exact digitHigh (d.two.take (by omega)) (by omega) (by omega) a.symm
  have : atRev fiveCode (g-2-i) = 0 := by
    rcases show g-2-i = 0 ∨ g-2-i = 2 ∨ g-2-i = 3 by omega with e|e|e <;> rw [e] <;> rfl
  rw [this] at a
  exact (digitLow (by omega) (by omega)).mp a.symm
lemma firstBound
    (lo : countOf w A C S (weight e n) < countOf w A C S z)
    (room : countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n))
    (cp : ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
      selfList w A C (countOf w A C S z) i = selfList w A C (countOf w A C S (weight e n)) i) :
    countOf w A C S a = 2 ∧
      (countOf w A C S (weight e n) = 2 ∨ countOf w A C S (weight e n) = 4) := by
  have l := d.read.len
  have := d.short
  have := d.pos
  have u := cp 0 (by omega)
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega)] at u
  have := d.ne
  have ex : countOf w A C S (weight e n) ≠ 3 := by split_ifs at u <;> first | omega | contradiction
  by_cases v : countOf w A C S a = 2
  · exact ⟨v,by omega⟩
  have w' := cp 1 (by omega)
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega)] at w'
  split_ifs at w' <;> first | omega | contradiction
lemma four (two : countOf w A C S a = 2) : countOf w A C S y = 4 := by
  have l := d.read.len
  have := d.middle
  have := d.bigger
  have t := d.step
  unfold token at t
  rw [d.lettersAt (by omega) (by omega)] at t
  split at t
  · omega
  exact (d.ne t).elim
end FiveSetup
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
lemma fiveCounts (d : FiveSetup w A C S f z a y O X Y j k) :
    countOf w A C S a = 2 ∧ countOf w A C S y = 4 ∧
      (countOf w A C S b = 2 ∨ countOf w A C S b = 4) := by
  obtain ⟨n,key,eq⟩ := mc.key
  obtain ⟨i,t,s,u⟩ := h.keyHit key
  obtain ⟨room,cp⟩ := h.key_agree u
  have l := (h.count_lt n t).mpr (by rw [u.base,eq]; exact mc.target.2)
  rw [u.base] at l
  obtain ⟨two,both⟩ := d.firstBound l room cp
  rw [eq] at both
  exact ⟨two,d.four two,both⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
def Spot (w : Line) (A C : Marker) (S : Row) (e f : ℕ → ℤ) (z i : ℕ) (x : ℤ) :=
  ∃ n a, weight e n = z ∧ Passage w A C e f n a (countOf w A C S z) ∧ f (a+1+i) = e n+x
def Piece (w : Line) (e : ℕ → ℤ) (z : ℕ) (x : ℤ) (X : ℤ × Line) :=
  ∃ n, weight e n = z ∧ 0 ≤ x ∧ ∀ u, 0 ≤ u → u < X.1 → w (e n+(x+u)) = X.2 u
lemma Spot.step (pos : Spot w A C S e f z i x) (l : i < countOf w A C S z-1)
    (eq : token w A C S z i = X) : Spot w A C S e f z (i+1) (x+X.1) := by
  obtain ⟨n,a,t,p,c⟩ := pos
  have size := litSize ((p.self _ l).trans eq)
  exact ⟨n,a,t,p,by rw [←add_assoc]; omega⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma startSpot (seen : OMA.CurlingWords.Present (weight e) z) :
    Spot w A C S e f z 0 S.span := by
  obtain ⟨n,a,t,p,_⟩ := h.latePass seen
  exact ⟨n,a,t,p,h.cross_pos p.start⟩
lemma spotPiece (pos : Spot w A C S e f z i x) (l : i < countOf w A C S z-1)
    (eq : token w A C S z i = X) : Piece w e z x X := by
  obtain ⟨n,a,t,p,c⟩ := pos
  have := (h.within p (by omega : a < a+1+i) (by omega)).1
  refine ⟨n,t,by omega,?_⟩
  intro u lo hi
  rw [← add_assoc,← c]
  exact litDigit ((p.self _ l).trans eq) lo hi
lemma spotEnd (gate : Gate w C f O) (pos : Spot w A C S e f z i x)
    (l : i+1 = countOf w A C S z) : Piece w e z x O ∧ (z:ℤ) = x+O.1-S.span := by
  obtain ⟨n,a,t,p,c⟩ := pos
  rw [show a+1+i = a+countOf w A C S z by omega] at c
  have eq := h.gate_label gate p.stop
  have := h.cross_pos p.stop
  have := litSize eq
  have := h.val n
  have := (h.trace.strict.monotone (by omega : a+1 ≤ a+countOf w A C S z))
  have := p.start.2.1
  refine ⟨⟨n,t,by omega,?_⟩,by omega⟩
  intro u lo hi
  rw [←add_assoc,←c]
  exact litDigit eq lo hi
lemma spotDiff (pos : Spot w A C S e f z i x) (seen : OMA.CurlingWords.Present (weight e) y)
    (eq : countOf w A C S z = i+countOf w A C S y) : (z:ℤ)-y = x-S.span := by
  obtain ⟨n,a,t,p,c⟩ := pos
  obtain ⟨b,_,tag⟩ := seen 0
  have hb := h.count_pos b
  rw [tag] at hb
  have := h.pass_depth p (by omega : a < a+1+i) (by omega) (b:=b) (by rw [tag]; omega)
  have := h.val n
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
def ChoiceAt (w : Line) (C : Marker) (e : ℕ → ℤ) (z y : ℕ) (j : ℤ) :=
  ∃ i n, weight e i = z ∧ weight e n = y ∧ ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atStart (fo : ChoiceAt w C e z y j) : S.span ≤ j := by
  obtain ⟨i,n,_,_,u⟩ := fo
  by_contra! bad
  have first := h.layout.firstText (h.step n).start (h.step i).start (h.late n) (h.late i)
    j u.nn bad
  rw [u.high,u.low] at first
  omega
lemma atPieces (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x Y) :
    (∀ u, 0 ≤ u → u < X.1 → u < Y.1 → x+u < j → X.2 u = Y.2 u) ∧
      (x ≤ j → j-x < X.1 → j-x < Y.1 → X.2 (j-x) = 2 ∧ Y.2 (j-x) = 3) := by
  obtain ⟨a,b,ea,eb,fork⟩ := fo
  obtain ⟨i,eq,nn,cp⟩ := l
  obtain ⟨n,tag,_,cq⟩ := r
  have d := h.moveFork fork (eb.trans tag.symm) (ea.trans eq.symm)
  constructor
  · intro u p s t b
    rw [←cp _ p s,←cq _ p t]
    exact (d.common _ (by omega) b).symm
  intro pos s t
  rw [←cp _ (by omega) s,←cq _ (by omega) t,show x+(j-x) = j by omega]
  exact ⟨d.low,d.high⟩
lemma atSame (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x X)
    (p : x ≤ j) : x+X.1 ≤ j := by
  by_contra! bad
  obtain ⟨a,b⟩ := (h.atPieces fo l r).2 p (by omega) (by omega)
  omega
lemma atBreak (fo : ChoiceAt w C e z y j) (l : Piece w e z x X) (r : Piece w e y x Y)
    (p : x ≤ j) (br : BreakAt X Y k) : j = x+k := by
  obtain ⟨c,d⟩ := h.atPieces fo l r
  have := br.short
  have := br.long
  rcases lt_trichotomy j (x+k) with t|t|t
  · obtain ⟨a,b⟩ := d p (by omega) (by omega)
    have := br.pre (j-x) (by omega) (by omega)
    omega
  · exact t
  have := c k br.nn br.short br.long t
  have := br.low
  have := br.high
  omega
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace FiveSetup
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma word : token w A C S z 0 = X ∧ token w A C S z 1 = X ∧
    token w A C S z 2 = Y ∧ token w A C S z 3 = X := by
  have l := d.read.len
  unfold token
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega),
    d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega),l]
  simp
lemma head (l : countOf w A C S b = 2 ∨ countOf w A C S b = 4) : token w A C S b 0 = X := by
  unfold token
  rw [d.lettersAt (by omega) (by omega),ite_eq_right (by omega)]
lemma nextY (l : countOf w A C S b = 4) : token w A C S b 1 = Y := by
  unfold token
  rw [d.lettersAt (by omega) (by omega),ite_eq_left (by omega)]
lemma upperA (l : countOf w A C S a = 2) : incoming w A C S a = Y := by
  have := d.read.len
  rw [incoming_eq (z:=z) (by omega),show countOf w A C S z-countOf w A C S a-1 = 2 by omega]
  exact d.word.2.2.1
lemma xy : BreakAt X Y j := by
  have g := (d.lo.chain d.hi).2
  rwa [min_eq_right d.read.order.le] at g
end FiveSetup
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fivePieces : Piece w e z S.span X ∧ Piece w e z (S.span+X.1) X ∧
    (z:ℤ)-a = X.1+X.1+Y.1 := by
  have two := (h.fiveCounts mc d).1
  have := d.read.len
  obtain ⟨l,r,s,_⟩ := d.word
  have p := h.startSpot mc.rise.row.minimum
  have p' := p.step (by omega) l
  have p'' := (p'.step (by omega) r).step (by omega) s
  have := h.spotDiff p'' mc.small.1 (by omega)
  exact ⟨h.spotPiece p (by omega) l,h.spotPiece p' (by omega) r,by omega⟩
lemma fiveWidth (u : SplitAt w C e z a n i t s) :
    s = S.span+X.1+Y.1+j := by
  have p := h.fullK d.gate u mc.small.1
  rw [d.upperA (h.fiveCounts mc d).1] at p
  have eq := h.triangle d.read.start.suffix.symm d.read.tail.suffix.symm p
    (by change X.1-j+0 < X.1-k+X.1; have := d.hi.nn; have := d.lo.short; omega)
  change S.span+((z:ℤ)-s-(a:ℤ)) = X.1-j+0 at eq
  have := (h.fivePieces mc d).2.2
  omega
lemma fiveImage : b = a ∧ k = Y.1+j := by
  obtain ⟨two,_,num⟩ := h.fiveCounts mc d
  obtain ⟨n,key,eq⟩ := mc.key
  obtain ⟨i,t,s,u⟩ := h.keyHit key
  have fork : ChoiceAt w C e z b s := ⟨t,n,u.base,eq,u.fork⟩
  obtain ⟨l,r,_⟩ := h.fivePieces mc d
  have first := h.startSpot mc.target.1
  have next := first.step (by omega) (d.head num)
  have bound := h.atSame fork l (h.spotPiece first (by omega) (d.head num)) (h.atStart fork)
  have size := h.fiveWidth mc d u
  rcases num with sm|lg
  · have tag := (h.spotEnd d.gate next (by omega)).1
    have := h.atBreak fork r tag bound d.lo
    obtain ⟨c,_,p⟩ := mc.small.1 0
    have v := h.count_eq n c
    rw [eq,p] at v
    exact ⟨v.mp (by omega),by omega⟩
  have := h.atBreak fork r (h.spotPiece next (by omega) (d.nextY lg)) bound d.xy
  have := d.hi.long
  have := d.hi.nn
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma suffixStart (s : SuffixAt w f X Y p) : A.len ≤ p := by
  obtain ⟨i,n,_,_,g⟩ := s.proof
  have low (a : ℕ) := preceded h.layout.actual h.layout.best h.layout.live
    (h.trace.step (a+1)).start (h.lateA (a+1))
  have cp : Tail w w (f (i+1)) (f (n+1)) (A.len+1) := by
    intro u l r
    by_cases t : -A.len ≤ u
    · exact (h.trace.step i).hit.same (h.trace.step n).hit u t r
    rw [show f (i+1)+u = f (i+1)-A.len-1 by omega,
      show f (n+1)+u = f (n+1)-A.len-1 by omega,low,low]
  have := g.le cp (by rw [show f (n+1)-(A.len+1) = f (n+1)-A.len-1 by omega,low])
  omega
end ATape
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
omit d in
lemma fiveSizes : countOf w A C S z < countOf w A C S r ∧
    countOf w A C S r < countOf w A C S m := by
  obtain ⟨i,eq⟩ := mc.rise.row.sample
  obtain ⟨n,tag⟩ := mc.rise.row.maxSeen
  obtain ⟨u,_,hit⟩ := mc.present 0
  rw [←eq,←tag,←hit,h.count_lt,h.count_lt,eq,tag,hit]
  exact ⟨mc.lower,mc.upper⟩
lemma fiveStart : token w A C S m 0 = X ∧ token w A C S m 1 = X ∧
    token w A C S m 2 = Y ∧ token w A C S m 3 = X := by
  have r := h.rise_pay mc.rise.pay
  have := d.read.len
  obtain ⟨x₀,x₁,x₂,x₃⟩ := d.word
  exact ⟨(prefix_token r (by omega)).trans x₀,(prefix_token r (by omega)).trans x₁,
    (prefix_token r (by omega)).trans x₂,(prefix_token r (by omega)).trans x₃⟩
lemma fiveGap : countOf w A C S m = countOf w A C S r+3 := by
  obtain ⟨n,g,tag⟩ := mc.select
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  have d' := h.completeSplit win cmp (src : weight e (n-3*q) = r)
  have fo : ChoiceAt w C e m a _ := ⟨_,_,cmp,tag.trans (h.fiveImage mc d).1,win.fork⟩
  obtain ⟨two,_,_⟩ := h.fiveCounts mc d
  obtain ⟨lo,hi⟩ := h.fiveSizes mc
  have := d.read.len
  have bound := (h.key_agree d').1
  rw [tag,(h.fiveImage mc d).1] at bound
  by_contra bad
  have p := h.startSpot mc.rise.row.maximum
  have t := h.startSpot mc.small.1
  obtain ⟨left,right,_⟩ := h.fiveStart mc d
  have x := d.head (Or.inl two)
  have p' := p.step (by omega) left
  have t' := t.step (by omega) x
  have past := h.atSame fo (h.spotPiece p (by omega) left) (h.spotPiece t (by omega) x) (h.atStart fo)
  have eq := h.atBreak fo (h.spotPiece p' (by omega) right)
    (h.spotEnd d.gate t' (by omega)).1 past d.lo
  have width := h.suffixStart (h.fullK d.gate d' mc.present)
  have nn := d.lo.nn
  have clip : X.1-k < A.len := (d.read.tail.clip.resolve_left (by omega)).2
  have pos := h.layout.best.left.pos
  rcases show countOf w A C S m = 1+countOf w A C S r ∨
      countOf w A C S m = 2+countOf w A C S r by omega with m₁|m₂
  · have := h.spotDiff p' mc.present m₁
    omega
  have := h.spotDiff (p'.step (by omega) right) mc.present m₂
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atBeyond (fo : ChoiceAt w C e z y s) (l : Piece w e z x Y) (r : Piece w e y x Z)
    (p : x ≤ s) (a : BreakAt O Y j) (b : BreakAt O Z j) : x+j < s := by
  by_contra! bad
  obtain ⟨u,v⟩ := (h.atPieces fo l r).2 p (by have := a.long; omega) (by have := b.long; omega)
  rcases show s-x = j ∨ s-x < j by omega with e|e
  · rw [e,a.high] at u
    omega
  have := a.pre (s-x) (by omega) e
  have := b.pre (s-x) (by omega) e
  omega
end Stream
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveHigher : BreakAt O (token w A C S r 1) j := by
  obtain ⟨u,br,c⟩ := h.pay_in d.gate mc.rise.pay
  have eq := h.suffix_unique c d.co
  have := h.fiveGap mc d
  have := d.read.len
  rw [show u = j by omega,show countOf w A C S z-1 = 4 by omega] at br
  unfold token
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 1+(countOf w A C S m-countOf w A C S r) = 4 by omega]
  exact br
lemma fiveTwin : Piece w e y S.span X ∧ Piece w e y (S.span+X.1) Y ∧
    Piece w e r S.span X ∧ Piece w e r (S.span+X.1) (token w A C S r 1) := by
  have four := (h.fiveCounts mc d).2.1
  have := d.read.len
  have := (h.fiveSizes mc).1
  have := h.fiveGap mc d
  have x := d.head (Or.inr four)
  have left := h.startSpot mc.exit.1
  have right := h.startSpot mc.present
  have g : token w A C S r 0 = X := by
    unfold token
    rw [self_shift (z:=countOf w A C S m) (by omega),
      show 0+(countOf w A C S m-countOf w A C S r) = 3 by omega]
    exact (h.fiveStart mc d).2.2.2
  exact ⟨h.spotPiece left (by omega) x,
    h.spotPiece (left.step (by omega) x) (by omega) (d.nextY four),
    h.spotPiece right (by omega) g,
    h.spotPiece (right.step (by omega) g) (by omega) rfl⟩
lemma fiveWindow : ∃ n s p u q l, F3Trace.Window w C e n s p s u B q l ∧
    weight e n = r ∧ weight e (n-q) = y ∧ S.span+X.1+j < s := by
  obtain ⟨n,_,_,_,_,_,_,_,_,tag,i,eq,fo⟩ := mc.clip
  obtain ⟨a,_,l⟩ := mc.present 0
  have ne : e (a+1)-e a ≠ e (n+1)-e n := by
    rw [←h.val,←h.val,tag,l]
    have := mc.lower
    have := mc.exit.2
    omega
  obtain ⟨x₁,x₂,y₁,y₂⟩ := h.fiveTwin mc d
  have br := h.fiveHigher mc d
  have main : ChoiceAt w C e z y _ := ⟨_,_,eq,tag,fo⟩
  obtain ⟨p,q,_⟩ := h.fivePieces mc d
  have off := h.atBreak main q x₂ (h.atSame main p x₁ (h.atStart main)) d.xy
  obtain ⟨s,_,left|right⟩ := h.layout.fork (h.step _) (h.step _) (h.late _) (h.late _) ne
  · have ab : ChoiceAt w C e y r s := ⟨_,_,tag,l,left⟩
    have gt := h.atBeyond ab x₂ y₂ (h.atSame ab x₁ y₁ (h.atStart ab)) d.hi br
    obtain ⟨n',p',u',q',r',win,h₁,h₂⟩ := h.middleWindow mc l tag eq fo left (by omega)
    exact ⟨n',_,_,_,_,_,win,h₁,h₂,gt⟩
  have ab : ChoiceAt w C e r y s := ⟨_,_,l,tag,right⟩
  have gt := h.atBeyond ab y₂ x₂ (h.atSame ab y₁ x₁ (h.atStart ab)) br d.hi
  exact (h.keyedAside mc (by rw [tag]; exact mc.exit.2) eq fo
    (right.common _ fo.nn (by omega)) right).elim
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveNoFull (u : SplitAt w C e y (weight e i) n t g s) (gt : S.span+X.1+j < s) : False := by
  obtain ⟨two,four,_⟩ := h.fiveCounts mc d
  have less : weight e i < y := by rw [←u.source,←u.base]; exact u.lt
  have bound := mc.minimum _ ⟨mc.rise.row.present i,less.trans mc.exit.2⟩
  have ll : countOf w A C S a ≤ countOf w A C S (weight e i) := by
    obtain ⟨l,_,la⟩ := mc.small.1 0
    rw [←la,h.count_le,la]
    exact bound
  have sm : countOf w A C S (weight e i) < countOf w A C S y := by
    rw [←u.base,h.count_lt,u.base]
    exact less
  have p := h.fullK d.gate u (mc.rise.row.present i)
  have first := d.head (Or.inr four)
  have one := (h.startSpot mc.exit.1).step (by omega) first
  have nn := d.hi.nn
  have gap := d.lo.short
  have size := (h.fiveImage mc d).2
  rcases show countOf w A C S (weight e i) = 3 ∨ countOf w A C S (weight e i) = 2 by omega with eq|eq
  · rw [incoming_eq sm,show countOf w A C S y-countOf w A C S (weight e i)-1 = 0 by omega,
      show selfList w A C (countOf w A C S y) 0 = X from first] at p
    have ck := h.suffix_unique p d.read.start.suffix
    change S.span+((y:ℤ)-s-weight e i) = X.1-j+0 at ck
    have := h.spotDiff one (mc.rise.row.present i) (by omega)
    omega
  rw [incoming_eq sm,show countOf w A C S y-countOf w A C S (weight e i)-1 = 1 by omega,
    show selfList w A C (countOf w A C S y) 1 = Y from d.nextY four] at p
  have ck := h.triangle d.read.start.suffix.symm d.read.tail.suffix.symm p
    (by change X.1-j+0 < X.1-k+X.1; omega)
  change S.span+((y:ℤ)-s-weight e i) = X.1-j+0 at ck
  have := h.spotDiff (one.step (by omega) (d.nextY four)) (mc.rise.row.present i) (by omega)
  omega
lemma fivePartial : RiseAt w A C S y r ∧ ∃ u, BreakAt O (token w A C S r 3) u := by
  obtain ⟨n,s,p,u,q,l,win,targ,cmp,gt⟩ := h.fiveWindow mc d
  have := win.small
  rcases show l = 0 ∨ l = 1 by omega with rfl|rfl
  · exact (h.fiveNoFull mc d (h.completeSplit win cmp rfl) gt).elim
  have p := h.rise_partial win
  obtain ⟨t,hi,_⟩ := h.upper_split d.gate win
  rw [targ,cmp] at p hi
  rw [(h.fiveCounts mc d).2.1] at hi
  exact ⟨p,t,hi⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
lemma step_slide (l : countOf w A C S m = countOf w A C S r+3) :
    token w A C S m (i+3) = token w A C S r i := by
  unfold token
  rw [self_shift (z:=countOf w A C S m) (by omega : countOf w A C S r ≤ countOf w A C S m),
    show countOf w A C S m-countOf w A C S r = 3 by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma fiveChain : token w A C S m 4 = Y ∧ token w A C S m 5 = X ∧
    ∃ u, BreakAt O (token w A C S m 6) u := by
  have gap := h.fiveGap mc d
  have four := (h.fiveCounts mc d).2.1
  obtain ⟨v,u,hi⟩ := h.fivePartial mc d
  have tag : token w A C S y 2 = X := by
    unfold token
    rw [d.lettersAt (by omega) (by omega),ite_eq_right (by omega)]
  rw [show 4 = (1:ℕ)+3 by decide,show 5 = (2:ℕ)+3 by decide,show 6 = (3:ℕ)+3 by decide,
    step_slide gap,step_slide gap,step_slide gap]
  exact ⟨(prefix_token v (by omega)).trans (d.nextY four),(prefix_token v (by omega)).trans tag,u,hi⟩
lemma fiveSeven (b₁ : letters w f (c+1) = X) (b₂ : letters w f (c+2) = X)
    (b₄ : letters w f (c+4) = X) (b₅ : letters w f (c+5) = Y) (b₆ : letters w f (c+6) = X)
    (hi : BreakAt O (letters w f (c+7)) u) (win : F3Trace.Window w A f (c+7) u p s x B q t)
    (fit : 3*q ≤ 7+t) : False := by
  have := win.small
  have := win.pos
  have bill := h.charge win
  rcases show (q = 1 ∧ t = 0) ∨ (q = 1 ∧ t = 1) ∨ (q = 2 ∧ t = 0) ∨ (q = 2 ∧ t = 1) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show c+7-1 = c+6 by omega,show viewed (c+7) 1 0 = c+6 by unfold viewed; omega,
        show c+7+0-3*1 = c+4 by omega,b₆,b₄] at bill
    exact bill.suffix.ne rfl
  · rw [show c+7-1 = c+6 by omega,show viewed (c+7) 1 1 = c+6 by unfold viewed; omega,
        show c+7+1-3*1 = c+5 by omega,b₆,b₅] at bill
    have br : BreakAt (letters w f (c+7-1)) (letters w f (c+7)) s := BreakAt.ofFork win.fork
    rw [show c+7-1 = c+6 by omega,b₆] at br
    have eq := h.offset_same bill d.read.tail
    obtain ⟨ne,z⟩ := d.lo.chain hi
    have := br.unique z
    have := win.pay.shift
    omega
  · rw [show c+7-2 = c+5 by omega,show viewed (c+7) 2 0 = c+5 by unfold viewed; omega,
        show c+7+0-3*2 = c+1 by omega,b₅,b₁] at bill
    have eq := h.suffix_unique bill.suffix d.read.tail.suffix.symm
    change Y.1-s+0 = X.1-k+X.1 at eq
    have := win.fork.nn
    have := d.lo.short
    have := (h.fiveImage mc d).2
    have := d.hi.nn
    omega
  rw [show c+7-2 = c+5 by omega,show viewed (c+7) 2 1 = c+6 by unfold viewed; omega,
      show c+7+1-3*2 = c+2 by omega,b₅,b₆,b₂] at bill
  exact bill.suffix.ne rfl
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma middleBlocked (mc : MiddleCase w C e B M z m r a b y) : False := by
  obtain ⟨O,X,Y,j,k,d⟩ := h.fiveSetup mc
  obtain ⟨n,c,tag,p,offer⟩ := h.latePass mc.rise.row.maximum
  obtain ⟨l₁,l₂,_,l₄⟩ := h.fiveStart mc d
  obtain ⟨l₅,l₆,u,hi⟩ := h.fiveChain mc d
  have := h.fiveGap mc d
  have := (h.fiveSizes mc).1
  have := d.read.len
  have letter (i : ℕ) (l : i < 7) : letters w f (c+(i+1)) = token w A C S m i := by
    rw [show c+(i+1) = c+1+i by omega]
    exact p.self _ (by omega)
  have br : BreakAt O (letters w f (c+7)) u := by rw [letter 6 (by decide)]; exact hi
  have base : letters w f c = O := h.gate_label d.gate p.start
  have fo : ForkAt w A (f (c+7)) (f (c+7+1)) (f c) (f (c+1)) u := by
    have cmp := br
    rw [←base] at cmp
    exact cmp.toFork (h.trace.step _) (h.trace.step _)
  obtain ⟨p',s,t,q,i,win⟩ := offer _ (by omega) c u fo
  obtain ⟨v,_,_,_,_,up,prev,targ,_⟩ := mc.rise.pay.pay
  have main := h.moveFork up.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [prev]; exact mc.rise.pick) main
    (by rw [prev]; omega : countOf w A C S (weight e (v-1)) < 7) (by omega)
  have fit := h.internal p (by omega : c < c+7) (by omega) least win
  exact h.fiveSeven mc d ((letter 0 (by decide)).trans l₁) ((letter 1 (by decide)).trans l₂)
    ((letter 3 (by decide)).trans l₄) ((letter 4 (by decide)).trans l₅)
    ((letter 5 (by decide)).trans l₆) br win (by omega)
end ATape
theorem Stream.noMiddleCase (h : Stream w A C R S B M L e)
    (d : MiddleCase w C e B M z m r a b y) : False := by
  obtain ⟨f,g⟩ := h.tape
  exact g.middleBlocked d
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem steepOnly (rise : FirstRise w C e B M z m m) :
    ∃ r b, Steep w C e B M z m r b := by
  apply h.steepCase rise
  intro t low
  refine ⟨low,?_⟩
  intro pair
  obtain ⟨_,_,_,_,d⟩ := h.toMiddleCase (h.anchored rise ⟨low,pair⟩)
  exact h.noMiddleCase d
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open OMA.CurlingWords OMA.CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m r z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
theorem noSteep (d : Steep w C e B M z m r b) : False := by
  obtain ⟨s,p,v,seed⟩ := h.steepStart d
  have := v.bounds
  have ban : ¬ Often (weight e) (highWord z m r b s p) (3 * p) := by
    intro word
    have bad := h.wordOrder word 0 p (by omega) (by omega) (by
      intro j l _
      rw [Nat.zero_add,Nat.zero_add]
      exact v.turnEq l)
    rw [Nat.zero_add,v.first.2.1] at bad
    exact v.start.not_ge bad.le
  obtain ⟨n,x,a,lo,hi,o,g,cp,diff⟩ := h.firstChange seed (by omega) ban
  exact diff (h.highStep d v g o lo hi cp)
theorem noLast (d : FirstRise w C e B M z m m) : False := by
  obtain ⟨_,_,steep⟩ := h.steepOnly d
  exact h.noSteep steep
end Stream
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
omit h in
lemma rising (rise : FirstRise w C e B M z m m') : OMA.CurlingWords.Present (weight e) m := by
  obtain ⟨i,_,eq⟩ := rise.pick
  rw [←eq]
  exact rise.row.present i
lemma sideExit (rise : FirstRise w C e B M z m m') (l : z < weight e i) (u : weight e i < m) :
    ∃ n a b s, SplitAt w C e m (weight e i) n a b s := by
  obtain ⟨_,_,_,_,_,_,_,_,n,g,_⟩ := h.sixRise rise
    (h.highTriple rise (rise.row.present i) l) u
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  exact ⟨_,_,_,_,h.completeSplit win cmp (src : weight e (n-3*q) = weight e i)⟩
end Stream
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma sideStep (row : BaseRow w C e B M z m') (seen : OMA.CurlingWords.Present (weight e) m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    (two : binary w A C X Y (countOf w A C S m)) :
    ∃ V k, (V = O ∨ V = X ∨ V = Y) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass seen
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
  have le : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←mc,h.count_lt,mc]; exact lt
  obtain ⟨room,same⟩ := h.key_agree d
  rw [show countOf w A C S m-countOf w A C S z-2 = t by omega] at room same
  have pos := r.pos
  have no : letters w f (a+1+t) ≠ letters w f (v+1+t) := by
    have p' := p
    have q' := q
    rw [←mc] at p' r eq same
    rw [←nu] at q' room same
    exact h.dif_step p' q' r (by rw [nu,mc]; exact lt) fo eq room same
  have zt := h.fullK gate d row.minimum
  have p' := p
  rw [←mc] at p' eq zt
  obtain ⟨nn,inc,origin⟩ := h.into_step p' d.source eq zt
  rw [mc] at eq zt origin
  have br := h.carry_fork p q (t:=t) (by omega) room same no fo nn.le
  rw [p.self _ (by omega)] at br
  refine ⟨_,_,?_,br,Or.inr ⟨rfl,?_⟩,?_⟩
  · by_cases ed : t+1 = countOf w A C S (weight e n)
    · left
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    right
    rw [q.self _ (by omega)]
    exact two.take le.le _ (by omega)
  · unfold token
    rw [←p.self _ (by omega)]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t)) < A.len
    have u := h.boundK zt
    rw [inc,origin] at u
    change f (a+1+t+1+1)-(e c+j) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at u
    omega
  have id : Amount (token w A C S m t) (incoming w A C S z) (e c+j-f (a+1+t)) 1 =
      S.span+((m:ℤ)-j-(z:ℤ)) := by
    unfold token
    rw [←p.self _ (by omega),inc,origin]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t))+(f (a+1+t+1+1)-f (a+1+t+1)) = _
    omega
  rwa [id]
lemma sideTurn (row : BaseRow w C e B M z m') (seen : OMA.CurlingWords.Present (weight e) m) (up : FirstPay w C e B z z m)
    (big : 1 < countOf w A C S z) (d : SplitAt w C e m z n i b s) (lt : weight e n < m) :
    ∃ t O X Y j k, Turn w A C S f z m t O X Y j k := by
  have r := h.rise_pay up
  obtain ⟨_,wide,all⟩ := (h.full_rise r d lt).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨k,lo⟩ := h.first_low gate row.toPreferred row.minimum big
  obtain ⟨j,hi,co⟩ := h.pay_in gate up
  have hit : Known w f (token w A C S z 0) := by
    obtain ⟨u,tag⟩ := row.sample
    rw [←tag] at big ⊢
    exact h.knownA u _ (by omega)
  have same : token w A C S m 0 = token w A C S z 0 := by
    unfold token
    rw [self_shift r.lt.le]
    exact r.per _ (by omega)
  have x := binary_of_two all (by omega : 0 < countOf w A C S m-1)
    (by omega : countOf w A C S z-1 < countOf w A C S m-1) same rfl (digit_ne (lo.chain hi).2.less)
  obtain ⟨t,eq⟩ : ∃ t, countOf w A C S m = t+countOf w A C S z+2 :=
    ⟨countOf w A C S m-countOf w A C S z-2,by omega⟩
  obtain ⟨V,l,br,cmp,bill⟩ := h.sideStep row seen r d lt gate eq x
  obtain ⟨low,bill'⟩ := h.turn_bill hit lo hi (x t (by omega)) co br cmp bill
  obtain ⟨h',_,h0⟩ := seen 0
  have high := h.lower_triple (m:=m) ⟨h',h0⟩ big eq rfl low x
  rw [high] at co bill'
  exact ⟨t,O,_,_,j,k,gate,big,eq,lo,hi,x,rfl,rfl,low,high,co,bill'⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma sideKnown (row : BaseRow w C e B M z m') : Known w f X := by
  obtain ⟨i,tag⟩ := row.sample
  rw [←turn.first,←tag]
  exact h.knownA i 0 (by have p := turn.pos; rw [←tag] at p; omega)
lemma sideLow (seen : OMA.CurlingWords.Present (weight e) m) (row : BaseRow w C e B M z m')
    (sup : Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z)) :
    ∀ i, 0 < i → i < countOf w A C S z → digits w A C X (countOf w A C S z) i = 0 := by
  intro i pos lt
  refine (sup.mid i pos lt).resolve_right ?_
  intro high
  obtain ⟨cmp,_,r,u,cl⟩ := h.classify (h.sideKnown turn row) turn.small turn.big sup
    ⟨i,lt,high⟩ (Or.inr turn.co)
  cases u
  · exact h.short_block turn cmp cl sup
  obtain ⟨i,_,tag⟩ := seen 0
  have free := h.free i
  rw [tag] at free
  apply turn.no_attach free cl.len cl.read
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact endChecks.2.1
  exact endChecks.1
end ATape
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma sideTwo (seen : OMA.CurlingWords.Present (weight e) m) (turn : Turn w A C S f z m t O X Y j k) (row : BaseRow w C e B M z m') :
    countOf w A C S z = 2 ∧ Charge w f A.len X X O k 1 := by
  have sup := h.read_preferred turn.gate (h.sideKnown turn row) turn.small turn.big
    row.toPreferred row.minimum (turn.two.take (by have := turn.size; omega))
  exact unary_step (h.sideLow turn seen row sup) turn.pos sup (by rcases turn.bill.clip with c|c <;> omega)
lemma sideRead (turn : Turn w A C S f z m t O X Y j k)
    (rise : FirstRise w C e B M z m m') (two : countOf w A C S z = 2) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S m)) 3
      (countOf w A C S m) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass (Stream.rising rise)
  have := turn.size
  apply h.support (h.makeScript turn.gate turn.two p) p (by decide) (by omega)
    turn.gate (h.sideKnown turn rise.row) turn.small turn.big
  intro i l hi b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  obtain ⟨n,_,_,_,_,win,cmp,targ,_⟩ := rise.pay.pay
  have main := h.moveFork win.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [cmp]; exact rise.pick) main
    (by rw [cmp]; omega : countOf w A C S (weight e (n-1)) < i) hi
  have := h.internal p (by omega : a < a+i) (by omega) least v
  exact ⟨p',s,u,q,r,v,by omega⟩
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma sideCount (rise : FirstRise w C e B M z m m') (two : countOf w A C S z = 2)
    (p : Charge w f A.len X X O k 1) : countOf w A C S m = 4 := by
  have sup := h.sideRead turn rise two
  have := turn.size
  apply turnFour (h.turnRoute turn p sup) (by omega) sup.first
  · apply (digitLow (by decide) (by omega)).mpr
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  refine (sup.mid 2 (by decide) (by omega)).resolve_left ?_
  intro bad
  have eq := (digitLow (by omega) (by omega)).mp bad
  have y := turn.next
  rw [two] at y
  exact turn.different (eq.symm.trans y)
lemma sideMiddle (rise : FirstRise w C e B M z m m')
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : z < weight e a) (u : weight e a < m) : False := by
  have mid : countOf w A C S (weight e a) = 3 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    obtain ⟨b,_,e'⟩ := Stream.rising rise 0
    have lo := h.count_lt i a
    have hi := h.count_lt a b
    rw [eq] at lo
    rw [e'] at hi
    omega
  obtain ⟨n,i,b,s,exit⟩ := h.sideExit rise l u
  exact h.turnBan turn (rise.row.present a) exit (by omega)
    ((prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first) p
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma markedStep (row : BaseRow w C e B M z m') (seen : OMA.CurlingWords.Present (weight e) m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    :
    ∃ V k, ((t+1 = countOf w A C S (weight e n) ∧ V = O) ∨
      (t+1 < countOf w A C S (weight e n) ∧ V = token w A C S (weight e n) t)) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass seen
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
  obtain ⟨room,same⟩ := h.key_agree d
  rw [show countOf w A C S m-countOf w A C S z-2 = t by omega] at room same
  have pos := r.pos
  have no : letters w f (a+1+t) ≠ letters w f (v+1+t) := by
    have p' := p
    have q' := q
    rw [←mc] at p' r eq same
    rw [←nu] at q' room same
    exact h.dif_step p' q' r (by rw [nu,mc]; exact lt) fo eq room same
  have zt := h.fullK gate d row.minimum
  have p' := p
  rw [←mc] at p' eq zt
  obtain ⟨nn,inc,origin⟩ := h.into_step p' d.source eq zt
  rw [mc] at eq zt origin
  have br := h.carry_fork p q (t:=t) (by omega) room same no fo nn.le
  rw [p.self _ (by omega)] at br
  refine ⟨_,_,?_,br,Or.inr ⟨rfl,?_⟩,?_⟩
  · by_cases ed : t+1 = countOf w A C S (weight e n)
    · refine Or.inl ⟨ed,?_⟩
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    exact Or.inr ⟨by omega,q.self _ (by omega)⟩
  · unfold token
    rw [←p.self _ (by omega)]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t)) < A.len
    have u := h.boundK zt
    rw [inc,origin] at u
    change f (a+1+t+1+1)-(e c+j) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at u
    omega
  have id : Amount (token w A C S m t) (incoming w A C S z) (e c+j-f (a+1+t)) 1 =
      S.span+((m:ℤ)-j-(z:ℤ)) := by
    unfold token
    rw [←p.self _ (by omega),inc,origin]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t))+(f (a+1+t+1+1)-f (a+1+t+1)) = _
    omega
  rwa [id]
lemma sideBig (rise : FirstRise w C e B M z m m') (big : 1 < countOf w A C S z)
    (d : SplitAt w C e m z n i b s) (lo : z < weight e n) (lt : weight e n < m) : False := by
  have seen := Stream.rising rise
  obtain ⟨_,_,_,_,_,_,p⟩ := h.sideTurn rise.row seen rise.pay big d lt
  obtain ⟨two,bill⟩ := h.sideTwo seen p rise.row
  exact h.sideMiddle p rise two (h.sideCount p rise two bill) bill lo lt
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
noncomputable def tourCode (w : Line) (A C : Marker) (O : ℤ × Line) (n i : ℕ) :=
  if i = 0 ∨ i = n then O else selfList w A C n (i-1)
lemma tourInside (pos : 0 < i) (lt : i < countOf w A C S m) :
    tourCode w A C O (countOf w A C S m) i = token w A C S m (i-1) := by
  unfold tourCode
  rw [ite_eq_right (by omega)]
  rfl
structure LanePay (w : Line) (A C : Marker) (f : ℕ → ℤ) (O : ℤ × Line)
    (n i q r : ℕ) (s : ℤ) : Prop where
  pos : 0 < q
  clip : r ≤ 1
  fit : 3*q ≤ i+r
  br : BreakAt (tourCode w A C O n (i-q)) (tourCode w A C O n i) s
  bill : Charge w f A.len (tourCode w A C O n (i-q)) (tourCode w A C O n (viewed i q r))
    (tourCode w A C O n (i+r-3*q)) s r
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma readTour (gate : Gate w C f O) (p : Passage w A C e f n a g) (hi : i ≤ g) :
    letters w f (a+i) = tourCode w A C O g i := by
  unfold tourCode
  split
  next d =>
    rcases d with rfl|rfl
    · exact h.gate_label gate p.start
    exact h.gate_label gate p.stop
  rw [show a+i = a+1+(i-1) by omega]
  exact p.self _ (by omega)
lemma lanePay (rise : FirstRise w C e B M z m m')
    (gate : Gate w C f O) (gt : countOf w A C S z < i) (le : i ≤ countOf w A C S m)
    (known : Known w f X) (br : BreakAt X (tourCode w A C O (countOf w A C S m) i) j) :
    ∃ q r s, LanePay w A C f O (countOf w A C S m) i q r s := by
  obtain ⟨n,a,tag,p,off⟩ := h.latePass (Stream.rising rise)
  obtain ⟨b,eq⟩ := known
  have cmp := br
  rw [←eq,←h.readTour gate p le] at cmp
  have fork := cmp.toFork (h.trace.step b) (h.trace.step (a+i))
  obtain ⟨x,s,u,q,r,d⟩ := off _ (by omega) b j fork
  obtain ⟨v,_,_,_,_,up,prev,targ,_⟩ := rise.pay.pay
  have main := h.moveFork up.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [prev]; exact rise.pick) main (i:=i)
    (by rw [prev]; exact gt) le
  have fit := h.internal p (by omega : a < a+i) (by omega) least d
  have := d.small
  have := d.pos
  have pay := h.charge d
  have decision : BreakAt (letters w f (a+i-q)) (letters w f (a+i)) s := BreakAt.ofFork d.fork
  rw [show a+i-q = a+(i-q) by omega,h.readTour gate p (by omega)] at decision pay
  rw [h.readTour gate p le] at decision
  rw [show viewed (a+i) q r = a+viewed i q r by unfold viewed; omega,
    show a+i+r-3*q = a+(i+r-3*q) by omega,h.readTour gate p (by unfold viewed; omega),
    h.readTour gate p (by omega)] at pay
  exact ⟨q,r,s,d.pos,d.small,by omega,decision,pay⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
lemma laneEnd (pay : LanePay w A C f O g g q r s)
    (size : g = 4 ∨ g = 6)
    (lo : BreakAt X O k) (hi : BreakAt O Y j) (part : X.1-k < A.len)
    (first : selfList w A C g 0 = Y)
    (pen : selfList w A C g (g-3) = X) (last : selfList w A C g (g-2) = Y) : False := by
  have := pay.pos
  have := pay.clip
  have := pay.fit
  have br := pay.br
  have bill := pay.bill
  have head : tourCode w A C O g 1 = Y := by
    unfold tourCode
    rw [ite_eq_right (by omega)]
    exact first
  have tail : tourCode w A C O g (g-1) = Y := by
    unfold tourCode
    rw [ite_eq_right (by omega),show g-1-1 = g-2 by omega,last]
  have edge : tourCode w A C O g (g-2) = X := by
    unfold tourCode
    rw [ite_eq_right (by omega),show g-2-1 = g-3 by omega,pen]
  have stop : tourCode w A C O g g = O := by simp [tourCode]
  rcases show q = 1 ∨ (q = 2 ∧ g = 6) by omega with one|⟨two,len⟩
  · rw [one,tail,stop] at br
    exact hi.anti br
  rw [two,edge,stop] at br
  have eq := lo.unique br
  rcases show r = 0 ∨ r = 1 by omega with zero|one
  · rw [zero,two,edge] at bill
    have u := bill.clip
    omega
  rw [one,two,show viewed g 2 1 = g-1 by unfold viewed; omega,
    show g+1-3*2 = 1 by omega,head,tail] at bill
  exact bill.suffix.ne rfl
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneNext (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 1) j)
    (len : 2 < countOf w A C S m) :
    ∃ s, BreakAt (token w A C S m 0) (token w A C S m 1) s ∧
      Charge w f A.len (token w A C S m 0) (token w A C S m 0) O s 1 := by
  have br : BreakAt O (tourCode w A C O (countOf w A C S m) 2) j := by
    rw [tourInside (by decide) len]
    exact hi
  have known : Known w f O := by
    obtain ⟨n,_,_,tag⟩ := gate
    exact ⟨n,tag⟩
  obtain ⟨q,r,s,pay⟩ := h.lanePay rise gate (by omega) len.le known br
  have := pay.pos
  have := pay.clip
  have := pay.fit
  have eq : q = 1 := by omega
  have ee : r = 1 := by omega
  subst q r
  have d := pay.br
  have p := pay.bill
  have start : tourCode w A C O (countOf w A C S m) 0 = O := by simp [tourCode]
  have low : tourCode w A C O (countOf w A C S m) 1 = token w A C S m 0 :=
    tourInside (by decide) (by omega)
  rw [show 2-1 = (1:ℕ) by decide,low,tourInside (by decide) len] at d
  rw [show viewed 2 1 1 = 1 by rfl,show 2+1-3*1 = (0:ℕ) by decide,
    show 2-1 = (1:ℕ) by decide,start,low] at p
  exact ⟨s,d,p⟩
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneRepeat (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 2 < countOf w A C S m) (rep : token w A C S m 0 = token w A C S m 1) : False := by
  rw [rep] at hi
  obtain ⟨_,v,_⟩ := h.laneNext rise one gate hi len
  exact digit_ne v.less rep
lemma laneOne (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 2 < countOf w A C S m) (lo : z < weight e n) (lt : weight e n < m)
    (size : countOf w A C S (weight e n)+1 = countOf w A C S m)
    (cp : ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+1))
    (br : BreakAt (token w A C S m (countOf w A C S m-3))
      (token w A C S (weight e n) (countOf w A C S m-3)) k) : False := by
  have short : countOf w A C S m = 3 := by
    by_contra bad
    exact h.laneRepeat rise one gate hi len (cp 0 (by omega))
  rw [show countOf w A C S m-3 = 0 by omega] at br
  have id : token w A C S (weight e n) 0 = token w A C S m 1 := by
    unfold token
    rw [self_shift (z:=countOf w A C S m) (by omega),
      show 0+(countOf w A C S m-countOf w A C S (weight e n)) = 1 by omega]
  rw [id] at br
  obtain ⟨s,u,bill⟩ := h.laneNext rise one gate (hi.chain br).2 len
  obtain ⟨_,_,_,_,d⟩ := h.sideExit rise lo lt
  have inc : incoming w A C S (weight e n) = token w A C S m 0 := by
    rw [incoming_eq (z:=m) (by omega),show countOf w A C S m-countOf w A C S (weight e n)-1 = 0 by omega]
    rfl
  let X := token w A C S m 0
  apply h.no_adjacent gate d (rise.row.present n) size.symm (k:=Amount X X s 1)
  · rw [inc]
    exact bill.suffix
  rw [inc]
  change X.1 < X.1-s+X.1
  have l : s < X.1 := u.short
  omega
end ATape
end OMA.CurlingProof.Isolated

namespace OMA.CurlingProof.Isolated
open Alternating F1Rows OMA.CurlingRotation F3Trace OMA.CurlingDecisions OMA.CurlingLeast OMA.CurlingWords OMA.CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma laneTwo (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (gate : Gate w C f O) (hi : BreakAt O (token w A C S m 0) j)
    (len : 4 ≤ countOf w A C S m)
    (cp : ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+2))
    (lo : BreakAt (token w A C S m (countOf w A C S m-3)) O k)
    (part : (token w A C S m (countOf w A C S m-3)).1-k < A.len) : False := by
  obtain ⟨n,_,tag⟩ := Stream.rising rise 0
  have bound : countOf w A C S m ≤ 6 := by
    by_contra! bad
    have free := h.free n
    rw [tag] at free
    apply free 0 2 (by decide) (by omega)
    intro i l r
    exact cp i (by omega)
  have size : countOf w A C S m = 4 ∨ countOf w A C S m = 6 := by
    by_contra! bad
    rw [show countOf w A C S m-3 = 0+2 by omega,←cp 0 (by omega)] at lo
    exact lo.anti hi
  have last : token w A C S m (countOf w A C S m-2) = token w A C S m 0 := by
    rcases size with eq|eq
    · rw [show countOf w A C S m-2 = 0+2 by omega,←cp 0 (by omega)]
    rw [show countOf w A C S m-2 = 2+2 by omega,←cp 2 (by omega),←cp 0 (by omega)]
  have end_ : tourCode w A C O (countOf w A C S m) (countOf w A C S m) = O := by simp [tourCode]
  have known : Known w f (token w A C S m (countOf w A C S m-3)) := by
    rw [←tag] at len ⊢
    exact h.knownA n _ (by omega)
  obtain ⟨_,_,_,d⟩ := h.lanePay rise gate (by omega) le_rfl known (by rw [end_]; exact lo)
  exact laneEnd d size lo hi part rfl rfl last
lemma unitSource (rise : FirstRise w C e B M z m m') (one : countOf w A C S z = 1)
    (d : SplitAt w C e m z n i b s) (l : z < weight e n) (r : weight e n < m) : False := by
  have base := h.rise_pay rise.pay
  obtain ⟨_,de,_⟩ := (h.full_rise base d r).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨u,hi,_⟩ := h.pay_in gate rise.pay
  rw [one,show 1-1 = (0:ℕ) by decide] at hi
  have more : 1 < countOf w A C S (weight e n) := by
    rw [←one,←d.source,h.count_lt,d.source]
    exact l
  have less : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←d.base,h.count_lt,d.base]
    exact r
  obtain ⟨_,cp⟩ := h.key_agree d
  rw [one] at cp
  have period (p : ℕ) (eq : countOf w A C S m-countOf w A C S (weight e n) = p) :
      ∀ i, i < countOf w A C S m-3 → token w A C S m i = token w A C S m (i+p) := by
    intro i v
    rw [←eq]
    exact (cp i (by omega)).trans (self_shift less.le i)
  obtain ⟨V,k,casesV,br,bill⟩ := h.markedStep rise.row (Stream.rising rise) base d r gate
    (t:=countOf w A C S m-3) (by omega)
  rcases casesV with ⟨sz,rfl⟩|⟨sz,rfl⟩
  · exact h.laneTwo rise one gate hi (by omega) (period 2 (by omega)) br
      (bill.clip.resolve_left (by omega)).2
  exact h.laneOne rise one gate hi (by omega) l r (by omega) (period 1 (by omega)) br
end ATape
end OMA.CurlingProof.Isolated
