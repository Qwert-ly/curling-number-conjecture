module

public import Curling.Orbit

@[expose] public section

/-!
# Selecting stable rows

Obtain a maximal pair, two longest recurrent rows, and a case split according to which marker can repeat before a change of station.

Proof credit: @Qwert-ly.
-/

/- Bounding the hard words and fixing the two longest rows -/

namespace OMA.CurlingProof
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}
lemma Actual.square_inside (v : Actual w B M) (h : Internal w a k B)
    (s : Short w t d) (late : 2*a+6*k < t) : a+2*d ≤ t := by
  have := v.bp
  have := h.nn
  have := h.bound
  have fit := v.square_fits (by omega) s.1
  by_contra! bad
  obtain ⟨j,nj,_,ne,pat⟩ := v.mismatch s.1 fit (by omega)
  have avoid (i p : ℤ) (c : CuAt w i p) (l : a+3*k < i) : a+3*p < i := by
    have := h.inside (i-a) p (by omega) (by rwa [show a+(i-a) = i by omega])
    omega
  by_cases e : d ≤ j
  · have := avoid (t+d) d ⟨s.1.1,pat.sub (by omega) (by omega)⟩ (by omega)
    omega
  obtain ⟨i,p,side,_,_,cu,long⟩ := v.expose
    (pat.tail (i:=t-d+j) (h:=d+j) (by omega) le_rfl)
    (by omega) (by omega) (by omega) ne
  have := avoid i p cu.1 (by omega)
  have eq : i = t+j := by omega
  by_cases u : j ≤ p
  · exact s.2 p (by omega) (cu.1.square (by omega) (by omega))
  exact cu.forbidAbove (by omega : p < d) (by omega) (pat.sub
    (show t-2*d ≤ t-d by omega) le_rfl) (by omega) (by omega) (by omega)
theorem Actual.recropDirect (v : Actual w B M) (nn : 0 ≤ a) :
    ∃ D : ℤ, B ≤ D ∧ Actual (repad w a) D M := by
  obtain ⟨K,inK⟩ := v.internal a.toNat
  have h := inK a nn (by omega)
  have bound := h.bound
  let D := a+6*K+1
  have de : D = a+6*K+1 := rfl
  have bp := v.bp
  have f := v.enlarge (show B ≤ D by omega)
  have strong (i r p : ℤ) (hi : D ≤ i) (hr : 3 ≤ r) (fit : r*p ≤ i)
      (pow : Power (repad w a) i r p) : r ≤ repad w a i := by
    rw [repad_at (by omega)]
    exact v.strong _ r p (by omega) hr (by omega) ((repad_power fit).mp pow)
  refine ⟨D,by omega,⟨⟨by omega,fun _ h => ite_eq_left h,?_,?_,?_,?_⟩,v.top,strong,?_⟩⟩
  · intro i hi
    have g := f.law (a+i) (by omega)
    refine ⟨by rw [repad_at (by omega)]; exact g.bounds,?_,?_⟩
    · rw [repad_at (by omega)]
      intro high
      obtain ⟨p,u,l⟩ := g.high high
      exact ⟨p,(repad_power (l.trans hi)).mpr u,l⟩
    exact fun r p hr le => strong i r p hi (by omega) (le.trans hi)
  · intro i hi
    obtain ⟨_,s⟩ := v.support (a+i) (by omega)
    obtain ⟨d,_,sq⟩ := leastSquare s
    have := v.square_inside h sq (by omega)
    have e : Same (offset w a) (repad w a) (i-2*d) i :=
      fun _ l _ => (repad_at (by omega)).symm
    have h : SqAt (offset w a) i d := offset_square.mpr sq.1
    exact ⟨d,h.1,e.move h.1 h.2⟩
  · exact fun i p hi le => strong i 3 p hi le_rfl le
  · intro i hi hit
    rw [repad_at (by omega)] at hit
    obtain ⟨p,fit,u⟩ := v.mark _ (by omega) hit
    have le := (h.inside i p (by omega) u).le
    exact ⟨p,le,(repad_power (r:=3) le).mpr u⟩
  intro i hi k l h
  obtain ⟨j,lo,r,g⟩ := v.windows (a+i) (by omega) k l h
  exact ⟨j-a,by omega,by omega,by rw [repad_at (by omega),show a+(j-a) = j by omega,g]⟩
end DiscardingPrefixes
section StableOrigin
variable {w z x : Line} {A C : Marker} {B M K t m a b : ℤ}
theorem Actual.late_completion (v : Actual w B M) (r : Repeats w z (t-m) m)
    (big : cutoff B M < m) (N : ℤ) :
    ∃ c d, N ≤ c ∧ Tail z w t c m ∧ d < m ∧ SqAt w c d := by
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨L,late⟩ := v.late_triple N
  let K := max m L
  have k : K = max m L := rfl
  obtain ⟨E,after⟩ := v.later (3*K)
  obtain ⟨a,lo,u⟩ := r (max E 0+3*K+1)
  have u' := u.tail.flip
  rw [sub_add_cancel] at u'
  let c := a+m
  have eq : c = a+m := rfl
  obtain ⟨b,hi,bl⟩ := after (c-3*K) (by omega)
  have e := bl.tail
  rw [sub_add_cancel] at e
  obtain ⟨h,pos,ne,tail⟩ := v.diverge (by omega) (by omega) (by omega) e
  obtain ⟨s,p,side,hit,fit,cu,long⟩ := v.expose tail (by omega) (by omega) (by omega) ne
  have part : Tail w w c (s-h) K := by
    rcases side with f|f
    · rw [show s-h = c by omega]
      exact Tail.refl _ _ _
    rw [show s-h = b+3*K by omega]
    exact e.sub (by omega)
  have inC : ContainsWord w c K s p :=
    ⟨hit,cu,fit,by omega,s-h,by omega,by omega,part⟩
  obtain ⟨x,q,_,j,_,_,_,_,size,g,obs,link⟩ := v.lift (by omega) inC
  obtain ⟨i,d,xs,lt,sq⟩ := v.completion v.top obs g j big
  obtain ⟨y,_,nn,raw⟩ := late x q (by omega) g obs
  obtain ⟨b,hi,_,copy⟩ := raw.forward g.prim (h:=2*m) (by omega) (i-2*m)
  have f := copy.tail.flip
  rw [sub_add_cancel] at f
  exact ⟨_,d,by show N ≤ b+2*m; omega,
    ((u'.trans (link.sub (by omega))).trans xs).trans (f.sub (by omega)),lt,
    f.sq sq (by omega)⟩
theorem Actual.eventual_boundDirect (v : Actual w B M)
    (u : A.recurs (repad w a)) (h : EventuallyHard (repad w a) A) :
    A.len ≤ cutoff B M := by
  obtain ⟨L,hard⟩ := h
  by_contra! big
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨c,d,hi,atC,lt,sq⟩ :=
    v.late_completion (repad_repeats.mp u.repeat) big (a+2*A.len+max L 0)
  have tail : Tail w (repad w a) c (c-a) (2*A.len) := by
    intro i l r
    rw [repad_at (by omega),show a+(c-a+i) = c+i by omega]
  exact (not_le_of_gt lt) (hard (c-a) (by omega)
    (atC.trans (tail.sub (by omega))) d (tail.sq sq (by omega)))
theorem Actual.stableDirect (v : Actual w B M) (K : ℤ) :
    ∃ a D, B ≤ a ∧ B ≤ D ∧ Actual (repad w a) D M ∧ Stable (repad w a) K := by
  obtain ⟨L,late⟩ := v.recurrent_tail (2*K)
  let a := max B (L-2*K)
  have ae : a = max B (L-2*K) := rfl
  have := v.bp
  obtain ⟨D,bd,next⟩ := v.recropDirect (a:=a) (by omega)
  refine ⟨a,D,by omega,bd,next,?_⟩
  intro t n nn le
  apply repad_repeats.mpr
  have e := (late (a+t+2*K) (by omega) (2*K) le_rfl).repeat
  change Repeats w w (a+t+2*K-2*K) (2*K) at e
  rw [show a+t+2*K-2*K = a+t by omega] at e
  intro N
  obtain ⟨c,l,h⟩ := e N
  have orig : Block w (repad w a) (a+t) t n :=
    (repad_copy nn).mp (fun _ _ _ => rfl)
  exact ⟨c,l,(h.sub le).trans orig⟩
end StableOrigin
section LateGaps
variable {w : Line} {B M a i t L : ℤ}
lemma Actual.high_after (v : Actual w B M) (late : 2*B ≤ a) (low : w a = 2)
    (lt : a < t) (hi : 4 ≤ w t) : w t < t-a := by
  have := v.bp
  obtain ⟨p,d,_⟩ := (v.law t (by omega)).high hi
  have pp := d.1
  have := mul_le_mul_of_nonneg_right hi pp.le
  have := mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ w t by omega)
  by_contra! bad
  have tail : NoTwo w (t-p) t := by
    intro k l h hit
    have := v.force k p (by omega) (by omega) ⟨pp,d.2.sub (by omega) h.le⟩
    omega
  exact tail.extend pp d.2 le_rfl a (by omega) lt low
lemma Actual.shorten_gap (v : Actual w B M) (ll : 4*B ≤ L)
    (often : ∀ k, L ≤ k → ∀ d, d ≤ B+7 → (Marker.mk k d).recurs w)
    (la : L ≤ a) (low : w a = 2) (pos : 0 < i) (sm : i ≤ 6)
    (gap : NoTwo w (a+1) (a+i))
    (short : ∀ p, CuAt w (a+i) p → i ≤ 3*p) :
    ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+i) = 2 := by
  classical
  have := v.bp
  have := v.top
  have ex : ∃ n : ℕ, i ≤ n ∧ n < i+B ∧ ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+n) = 2 := by
    obtain ⟨k,l,h,e⟩ := v.windows (a+i+B) (by omega) 2 le_rfl (by omega)
    exact ⟨(k-a).toNat,by omega,by omega,a,la,fun _ _ _ => rfl,by rwa [show a+↑(k-a).toNat = k by omega]⟩
  let n : ℤ := Nat.find ex
  have en : n = (Nat.find ex:ℤ) := rfl
  obtain ⟨le,up,b,lb,bl,fin⟩ := Nat.find_spec ex
  change i ≤ n at le
  change w (b+n) = 2 at fin
  rcases le.eq_or_lt with eq|lt
  · exact ⟨b,lb,bl,eq.symm ▸ fin⟩
  obtain ⟨c,lc,rep⟩ := (often (b+n+1) (by omega) (n+1) (by omega)).repeat (3*L+12)
  change Block w w c (b+n+1-(n+1)) (n+1) at rep
  rw [show b+n+1-(n+1) = b by omega] at rep
  have same := bl.trans (rep.flip.sub (by omega))
  have first := same 0 le_rfl pos
  rw [add_zero,add_zero,low] at first
  have mid : NoTwo w (c+1) (c+i) := by
    intro k l h hit
    exact gap (a+(k-c)) (by omega) (by omega) (by
      rw [same _ (by omega) (by omega),show c+(k-c) = k by omega,hit])
  have last := (rep n (by omega) (by omega)).trans fin
  have hit : w (c+i) = 3 := by
    have := (v.law (c+i) (by omega)).bounds
    have ne : w (c+i) ≠ 2 := by
      intro e
      have := Nat.find_min' ex (m:=i.toNat)
        ⟨by omega,by omega,c,by omega,same,by rwa [Int.toNat_of_nonneg pos.le]⟩
      omega
    by_contra! bad
    have hi : 4 ≤ w (c+i) := by omega
    obtain ⟨p,pow,_⟩ := (v.law (c+i) (by omega)).high hi
    have pp := pow.1
    have span := mul_le_mul_of_nonneg_right hi pp.le
    have f : w (c+i)*p < i := by
      have tail : NoTwo w (c+i-p) (c+i) := by
        intro k l h e
        have := v.force k p (by omega) (by omega) ⟨pp,pow.2.sub (by omega) h.le⟩
        omega
      by_contra! fail
      exact tail.extend pp pow.2 le_rfl c (by omega) (by omega) first.symm
    have := short p (same.tail.flip.cube (pow.cube (by omega)) (by omega))
    omega
  obtain ⟨p,fit,d⟩ := v.mark _ (by omega : B ≤ c+i) hit
  have pp := d.1
  have inside : i ≤ 3*p := by
    by_contra! bad
    exact (not_le_of_gt bad) (short p (same.tail.flip.cube d bad.le))
  have ge : i ≤ p := by
    by_contra! bad
    exact mid (c+p) (by omega) (by omega)
      ((d.2 c (by omega) (by omega)).symm.trans first.symm)
  have prior : Block w w c (c-p) i := by
    intro k l h
    have e := d.2 (c-p+k) (by omega) (by omega)
    rwa [show c-p+k+p = c+k by omega,eq_comm] at e
  obtain ⟨K,lo,_,_,clear,exit⟩ := v.align (by omega) fit d ⟨c,by omega,by omega,first.symm⟩
  have upper : K < c+n := lt_of_not_ge fun bad => clear _ (by omega) (by omega) last
  have := Nat.find_min' ex (m:=(K-c).toNat)
    ⟨by omega,by omega,c-p,by omega,same.trans prior,
      by rw [show c-p+↑(K-c).toNat = K-p by omega,exit.two]⟩
  omega
end LateGaps
section DirectPair
variable {w : Line} {B M : ℤ}
theorem Actual.wide_pair (v : Actual w B M) (large : 4 ≤ M) :
    ∃ A C, LivePair w A C := by
  have := v.bp
  obtain ⟨U,late⟩ := v.recurrent_tail (B+7)
  let L := max U (4*B)
  have ll : 4*B ≤ L := le_max_right _ _
  have often (k : ℤ) (lk : L ≤ k) := late k ((le_max_left _ _).trans lk)
  obtain ⟨t,lt,_,hit⟩ := v.windows (L+2*B) (by omega) 4 (by omega) large
  obtain ⟨m,le,pos,low,gap⟩ := gap_label (v.windows t (by omega) 2 le_rfl (by omega))
  let a := t-(m:ℤ)
  have ae : a = t-(m:ℤ) := rfl
  have la : L ≤ a := by omega
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) hit.ge
  have h : NoTwo w (a+1) (a+6) := by
    intro i l r
    by_cases lt : i < t
    · exact gap i l lt
    rw [show i = t by omega,hit]
    decide
  have early (k : ℤ) (lo : 1 ≤ k) (hi : k ≤ 4) : w (a+k) = 3 := by
    have := (v.law (a+k) (by omega)).bounds
    have := h (a+k) (by omega) (by omega)
    have := v.high_after (by omega : 2*B ≤ a) low (by omega : a < a+k)
    omega
  have pow : Power w (a+5) 4 1 := by
    refine ⟨by decide,?_⟩
    intro j l r
    rw [show j+1 = a+(j+1-a) by omega,early _ (by omega) (by omega)]
    rw [show j = a+(j-a) by omega,early _ (by omega) (by omega)]
  have high := v.strong _ 4 1 (by omega) (by omega) (by omega) pow
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) high
  have five : w (a+5) = 4 := by omega
  have four := early 4 (by omega) le_rfl
  have last (p : ℤ) (cu : CuAt w (a+6) p) : 6 ≤ 3*p := by
    have := cu.1
    by_contra! small
    have : p = 1 := by omega
    subst p
    have e := cu.2 (a+4) (by omega) (by omega)
    rw [show a+4+1 = a+5 by omega,four,five] at e
    omega
  obtain ⟨x,lx,ex,two⟩ := v.shorten_gap ll often la low (i:=2)
    (by omega) (by omega) (h.sub le_rfl (by omega)) (fun _ d => by have := d.1; omega)
  obtain ⟨y,ly,ey,endp⟩ := v.shorten_gap ll often la low (i:=6)
    (by omega) le_rfl h last
  have hi : w (x+3-2) = 3 := by
    rw [show x+3-2 = x+1 by omega,← ex _ (by omega) (by omega),early _ le_rfl (by omega)]
  have lo : w (x+3-1) = 2 := by rwa [show x+3-1 = x+2 by omega]
  have left : w (y+7-2) = 4 := by
    rw [show y+7-2 = y+5 by omega,← ey _ (by omega) (by omega),five]
  have l : w (y+7-1) = 2 := by rwa [show y+7-1 = y+6 by omega]
  refine ⟨⟨x+3,2⟩,⟨y+7,2⟩,⟨two_marker (by omega) lo,two_marker (by omega) l,?_⟩,
    often _ (by omega) _ (by omega),often _ (by omega) _ (by omega)⟩
  intro b d atB atD
  change Tail w w (x+3) b 2 at atB
  change Tail w w (y+7) d 2 at atD
  have e := atB (-2) le_rfl (by decide)
  have f := atB (-1) (by decide) (by decide)
  have g := atD (-2) le_rfl (by decide)
  have r := atD (-1) (by decide) (by decide)
  change w (x+3-2) = w (b-2) at e
  change w (x+3-1) = w (b-1) at f
  change w (y+7-2) = w (d-2) at g
  change w (y+7-1) = w (d-1) at r
  change b ≤ d-2 ∨ d ≤ b-2
  by_contra! bad
  rcases (show b-2 = d-1 ∨ b = d ∨ d-2 = b-1 by omega) with eq|eq|eq
  · rw [eq] at e
    omega
  · subst b
    omega
  rw [eq] at g
  omega
end DirectPair
section FinalProtocol
variable {w : Line} {B M : ℤ}
theorem Actual.protocol (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ A C, LatePair z A C → LivePair z A C) → ∃ A C, LivePair z A C)
    (isolated : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → ¬ S.repeats → False)
    (both : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → R.repeats → S.repeats → False) : False := by
  have pos := v.bp
  have k := cutoff_ge B M
  obtain ⟨a,D,_,_,g,f⟩ := v.stableDirect (cutoff B M)
  have up (P Q : Marker) (u : LatePair (repad w a) P Q) : LivePair (repad w a) P Q :=
    f.upgrade g.toHistory u (v.eventual_boundDirect u.freqA u.hardA)
      (v.eventual_boundDirect u.freqC u.hardC)
  obtain ⟨A,C,u⟩ := start _ _ _ g f (by omega) up
  obtain ⟨P,Q,h⟩ := u.maximize g
  obtain ⟨R,p⟩ := h.toLivePair.row g
  obtain ⟨S,q⟩ := h.toLivePair.flip.row g
  have best : StrongPair (repad w a) P Q := ⟨h,fun F G y => h.largest _ _ (up F G y)⟩
  by_cases r : R.repeats
  · by_cases s : S.repeats
    · exact both _ _ _ _ _ _ g best p q r s
    exact isolated _ _ _ _ _ _ g best p q s
  exact isolated _ _ _ _ _ _ g best.swap q p r
theorem Actual.binary_start {z : Line} {D K : ℤ} (g : Actual z D 3) (f : Stable z K)
    (pos : 0 < K) (up : ∀ A C, LatePair z A C → LivePair z A C) :
    ∃ A C, LivePair z A C := by
  obtain ⟨A,C,u⟩ := Duo.two_markers g f pos
  exact ⟨A,C,up A C u⟩
end FinalProtocol
end OMA.CurlingProof
