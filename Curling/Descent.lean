module

public import Curling.Wheel

@[expose] public section

/-!
# Recurrence, marked words and descent

Transport the relevant suffix constraints back to the line and bound the length of a recurrent, eventually hard word.

Proof credit: @Qwert-ly.
-/

/- The recurrence after a finite initial segment -/

namespace OMA.CurlingProof
section ChronologicalLift
structure Actual (w : Line) (B M : ℤ) : Prop extends History w B M where
  top : 3 ≤ M
  strong : ∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i
  windows : ∀ i, 2*B ≤ i → Window w i B M
variable {w x : Line} {a t B M p q d i j c l k h : ℤ}
lemma Actual.least (A : Actual w B M) (late : B ≤ i) (hit : w i = 3) :
    ∃ r, 3*r ≤ i ∧ LeastCu w i r := by
  obtain ⟨p,fit,cu⟩ := A.mark i late hit
  obtain ⟨r,le,least⟩ := leastCube cu
  exact ⟨r,by omega,least⟩
structure ContainsWord (w : Line) (c l t p : ℤ) : Prop where
  hit : w t = 3
  cube : LeastCu w t p
  fit : 3*p ≤ t
  long : l ≤ p
  part : ∃ j, t-3*p+l ≤ j ∧ j ≤ t ∧ Tail w w c j l
lemma ContainsWord.rotate (h : ContainsWord w c l t p) :
    ∃ j, t-3*p+l ≤ j ∧ j ≤ t-p ∧ Tail w w c j l := by
  obtain ⟨j,lo,hi,copy⟩ := h.part
  by_cases early : j ≤ t-p
  · exact ⟨j,lo,early,copy⟩
  have size := h.long
  have v := h.cube.1.2.tail (i:=j-p) (h:=l) (by omega) (by omega)
  rw [sub_add_cancel] at v
  exact ⟨j-p,by omega,by omega,copy.trans v.flip⟩
/-- The chronological descent only needs the property being carried
to survive an earlier large cube in the last turn. -/
theorem Actual.ascend (A : Actual w B M) (R : ℤ → ℤ → Prop)
    (keep : ∀ t p i r, B < p → 3*p ≤ t → LeastCu w t p → R t p →
      t-p ≤ i → i < t → p ≤ r → w i = 3 → 3*r ≤ i → LeastCu w i r → R i r)
    (big : B < p) (fit : 3*p ≤ t) (hit : w t = 3) (cu : LeastCu w t p) (has : R t p) :
    ∃ y r i, i ≤ t ∧ p ≤ r ∧ w i = 3 ∧ 3*r ≤ i ∧ LeastCu w i r ∧ R i r ∧
      Circle y r B M ∧ Same w y (i-3*r) i := by
  have bp := A.bp
  suffices go : ∀ n : ℕ, ∀ t p : ℤ, t ≤ n → B < p → 3*p ≤ t →
      w t = 3 → LeastCu w t p → R t p →
      ∃ y r i, i ≤ t ∧ p ≤ r ∧ w i = 3 ∧ 3*r ≤ i ∧ LeastCu w i r ∧ R i r ∧
        Circle y r B M ∧ Same w y (i-3*r) i from
    go t.toNat t p (by omega) big fit hit cu has
  intro n
  induction n with
  | zero => intro t p le h f; omega
  | succ n ih =>
    intro t p le h f mark least part
    obtain ⟨y,pr,same⟩ := least.root
    by_contra bad
    apply bad
    refine ⟨y,p,t,le_rfl,le_rfl,mark,f,least,part,?_,same⟩
    refine makeCircle A.bp h (by have := A.top; omega : 2 ≤ M) pr same ?_
    intro i lo hi
    have law := A.law i (by omega)
    refine ⟨law.bounds,fun r d hr _ bound pow => A.strong i r d
      (by omega) hr (by omega) pow,?_,law.high,A.windows i (by omega)⟩
    intro three
    obtain ⟨r,rfit,root⟩ := A.least (by omega : B ≤ i) three
    by_cases small : r < p
    · exact ⟨r,small,root.1⟩
    obtain ⟨z,s,u,l,b,e,v,c,a,g',same'⟩ := ih i r (by omega) (by omega) rfit three root
      (keep t p i r h f least part lo hi (by omega) three rfit root)
    exact False.elim (bad ⟨z,s,u,by omega,by omega,e,v,c,a,g',same'⟩)
theorem Actual.lift (A : Actual w B M) (big : B < l)
    (u : ContainsWord w c l t p) :
    ∃ y r i j, i ≤ t ∧ w i = 3 ∧ 3*r ≤ i ∧ LeastCu w i r ∧ l ≤ r ∧
      Circle y r B M ∧ Observed w y r ∧ Tail w y c j l := by
  have size := u.long
  obtain ⟨y,r,i,le,ge,hit,fit,cu,v,g,e⟩ :=
    A.ascend (ContainsWord w c l) (fun t p i r _ _ _ v lo hi bound mark fit cu => by
      obtain ⟨j,left,right,copy⟩ := v.rotate
      have := v.long
      exact ⟨mark,cu,fit,by omega,j,by omega,by omega,copy⟩)
      (by omega : B < p) u.fit u.hit u.cube u
  obtain ⟨j,lo,hi,tail⟩ := v.part
  have rp := g.prim.1
  exact ⟨y,r,i,j,le,hit,fit,cu,v.long,g,
    ⟨i-3*r,i-3*r,by omega,fun _ l h => e _ (by omega) (by omega)⟩,tail.trans (e.tail lo hi)⟩
lemma Actual.expose (A : Actual w B M) (tail : Tail w w i j h)
    (big : B ≤ h) (lo : h ≤ i) (hi : h ≤ j) (ne : w i ≠ w j) :
    ∃ a p, (a = i ∨ a = j) ∧ w a = 3 ∧ 3*p ≤ a ∧ LeastCu w a p ∧ h < 3*p := by
  rcases (A.law i (by omega)).mismatch (A.law j (by omega))
      (tail.sub big) ne with ⟨hit,low⟩ | ⟨low,hit⟩
  · obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ i) hit
    refine ⟨i,p,Or.inl rfl,hit,fit,least,?_⟩
    by_contra! small
    have := A.force _ _ (by omega : B ≤ j) (by omega) (tail.cube least.1 small)
    omega
  obtain ⟨p,fit,least⟩ := A.least (by omega : B ≤ j) hit
  refine ⟨j,p,Or.inr rfl,hit,fit,least,?_⟩
  by_contra! small
  have := A.force _ _ (by omega : B ≤ i) (by omega) (tail.flip.cube least.1 small)
  omega
lemma Actual.mismatch (A : Actual w B M) (sq : SqAt w t d)
    (fit : 2*d ≤ t) (large : B < d) :
    ∃ j, 0 ≤ j ∧ j < d+B ∧ w (t-d+j) ≠ w (t-d+j+d) ∧
      Pat w (t-2*d) (t-d+j+d) d := by
  classical
  have pos := sq.1
  have bp := A.bp
  have top := A.top
  obtain ⟨u,lo,hi,low⟩ := A.windows (t+d+B) (by omega) 2 le_rfl (by omega)
  have ex : ∃ n : ℕ, (n:ℤ) < d+B ∧ w (t-d+n) ≠ w (t-d+n+d) := by
    by_contra! all
    have pattern : Pat w (t-d) (t+d+B) d := by
      intro i l h
      have e := all (i-(t-d)).toNat (by omega)
      rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega] at e
    have cu : CuAt w u d := ⟨pos,(sq.2.unite pattern (by omega)).sub (by omega) hi.le⟩
    have := A.force u d (by omega) (by omega) cu
    omega
  obtain ⟨lt,ne⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,by omega,lt,ne,sq.2.unite (c:=t-d) ?_ (by omega)⟩
  intro i l h
  by_contra bad
  refine Nat.find_min ex (show (i-(t-d)).toNat < Nat.find ex by omega) ⟨by omega,?_⟩
  rwa [show t-d+((i-(t-d)).toNat:ℤ) = i by omega]
end ChronologicalLift
end OMA.CurlingProof

namespace OMA.CurlingProof
section Markers
variable {w x y : Line} {Q B M t m u v c i p : ℤ}
def Hard (x : Line) (t m : ℤ) : Prop :=
  ∀ j, Tail x x t j m → ∀ d, SqAt x j d → m ≤ d
lemma Hard.move (hard : Hard x t m) (cu : Cubed x y p) (pr : MinCyc y p)
    (len : m ≤ p) (tail : Tail x y t u m) : Hard y u m := by
  intro i copy d sq
  by_contra! small
  obtain ⟨j,atJ⟩ := cu.realize pr (le_refl (2*p)) i
  have pos := pr.1
  have old := (tail.trans copy).trans (atJ.sub (by omega))
  exact (not_le_of_gt small) (hard j old d (atJ.sq sq (by omega)))
lemma Tail.square (copy : Tail x x c (c+p) m) (pos : 0 < p) (len : p ≤ m) :
    SqAt x (c+p) p := by
  refine ⟨pos,?_⟩
  intro j lo hi
  have e := copy (j-c) (by omega) (by omega)
  rwa [show c+(j-c) = j by omega,show c+p+(j-c) = j+p by omega] at e
lemma Hard.period (hard : Hard x t m) (tail : Tail x x t c m)
    (cu : CuAt x i p) (lo : i-3*p+m ≤ c) (hi : c ≤ i) : m ≤ p := by
  by_cases fit : i-p ≤ c
  · exact hard c tail p (cu.square fit hi)
  by_contra! small
  have copy := cu.2.tail (i:=c) (h:=m) lo (by omega)
  exact (not_le_of_gt small) (hard _ (tail.trans copy) p (copy.square cu.1 small.le))
variable {a K P h i : ℤ}
/-- If all ending squares have room for a factor, then that factor
already occurs inside *every* maximal least cube. Move its first
occurrence back by half a visible square. -/
theorem Cap.recall (c : Cap x Q P) (g : Circle x Q B M) (big : B ≤ 2*P)
    (free : HoleFree x Q) (u : LeastCu x K P) (hard : Hard x i h) :
    ∃ j, K-3*P+h ≤ j ∧ j ≤ K ∧ Tail x x i j h := by
  classical
  let b := K-3*P+h
  have exists_ : ∃ n : ℕ, Tail x x i (b+n) h := by
    let r := (i-b)%Q
    have nn : 0 ≤ r := Int.emod_nonneg _ g.prim.1.ne'
    refine ⟨r.toNat,(g.prim.2.1.matchCut ?_ h).flip⟩
    rw [Int.toNat_of_nonneg nn, show i-(b+r) = i-b-r by omega]
    exact Int.dvd_self_sub_emod
  let j := b+Nat.find exists_
  have copy : Tail x x i j h := Nat.find_spec exists_
  refine ⟨j,by dsimp [j,b]; omega,?_,copy⟩
  by_contra! late
  obtain ⟨q,v,_,fits⟩ := c.visible g big free u late.le
  have pp := v.1.1
  have room := hard _ copy _ v.1
  have old := v.1.2.tail (i := j-q) (h := h) (by omega) (by omega)
  rw [sub_add_cancel] at old
  have eq : j = b+Nat.find exists_ := rfl
  have le : b ≤ j-q := by dsimp [b]; omega
  apply Nat.find_min exists_ (show (j-q-b).toNat < Nat.find exists_ by omega)
  rw [show b+((j-q-b).toNat:ℤ) = j-q by omega]
  exact copy.trans old.flip

/-- The same child works simultaneously for all hard factors.
This removes the factor-dependent choice of smaller circle. -/
theorem Departure.inheritAll (dep : Departure x a K P B)
    (c : Cap x Q P) (g : Circle x Q B M) (big : B ≤ P)
    (free : HoleFree x Q) (child : Circle y P B M) (same : Same x y a K)
    (hard : Hard x i h) :
    h ≤ P ∧ ∃ j, Tail x y i j h ∧ Hard y j h := by
  have bp := g.bp
  obtain ⟨j,lo,hi,eq⟩ := c.recall g (by omega) free dep.least hard
  have le := hard.period eq dep.least.1 lo hi
  have t := eq.trans (same.tail (by have := dep.length; omega) hi)
  exact ⟨le,j,t,hard.move ⟨a,same.sub le_rfl dep.length⟩ child.prim le t⟩

theorem History.hard_bound (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (hard : Hard x t m) :
    m ≤ cutoff B M := by
  have sz := hard t (Tail.refl x t m) Q ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  by_contra! bad
  have bp := g.bp
  have k := cutoff_ge B M
  suffices aux : ∀ n : ℕ, ∀ x (Q t : ℤ), Q ≤ n → m ≤ Q → Observed w x Q →
      Circle x Q B M → Hard x t m → False from
    aux Q.toNat x Q t (by omega) sz obs g hard
  intro n
  induction n with
  | zero => intro x Q t le len; omega
  | succ n ih =>
    intro z R u le len seen good h
    obtain ⟨P,c⟩ := good.cap top
    have size := c.large good (by omega)
    have free := f.holeless seen good c size
    obtain ⟨a,K,y,dep,gy,same⟩ := c.root good (by omega)
    obtain ⟨mp,j,_,next⟩ := dep.inheritAll c good (by omega) free gy same h
    have lt := c.ratio good (by omega)
    have inside : Inside z y P := ⟨a,same.sub le_rfl (by have := dep.length; omega)⟩
    exact ih y P j (by omega) mp (seen.subsquare f good (by omega) inside) gy next
theorem History.completion (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (t : ℤ) (late : cutoff B M < m) :
    ∃ j d, Tail x x t j m ∧ d < m ∧ SqAt x j d := by
  by_contra no
  apply (not_le_of_gt late)
  refine f.hard_bound (t:=t) top obs g ?_
  intro j tail d sq
  exact le_of_not_gt (fun lt => no ⟨j,d,tail,lt,sq⟩)
end Markers
end OMA.CurlingProof

namespace OMA.CurlingProof
section HistoryPowers
variable {w : Line} {t j d B M P r p : ℤ}
lemma History.square_fits (f : History w B M) (late : 2*B ≤ t)
    (sq : SqAt w t d) : 2*d ≤ t := by
  have pos := sq.1
  have bp := f.bp
  by_contra! bad
  by_cases far : t ≤ d
  · have eq := sq.2 (t-1-d) (by omega) (by omega)
    rw [show t-1-d+d = t-1 by omega,f.pad _ (by omega)] at eq
    have := (f.law (t-1) (by omega)).bounds
    omega
  have eq := sq.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at eq
  have := (f.law (-1+d) (by omega)).bounds
  omega
end HistoryPowers
end OMA.CurlingProof

namespace OMA.CurlingProof
section Canonical
variable {x y z : Line} {Q P B M a b c m p d i j h R : ℤ}
lemma Block.flip (e : Block x y a b m) : Block y x b a m :=
  fun _ lo hi => (e _ lo hi).symm
lemma Block.sub (e : Block x y a b m) (le : h ≤ m) : Block x y a b h :=
  fun _ lo hi => e _ lo (hi.trans_le le)
lemma Block.trans (e : Block x y a b m) (g : Block y z b c m) : Block x z a c m :=
  fun _ lo hi => (e _ lo hi).trans (g _ lo hi)
lemma Tail.block (e : Tail x y (a+m) (b+m) m) : Block x y a b m := by
  intro i lo hi
  have cmp := e (i-m) (by omega) (by omega)
  rwa [show a+m+(i-m) = a+i by omega,show b+m+(i-m) = b+i by omega] at cmp
lemma Block.cube (e : Block x y a b m) (cu : CuAt x (a+j) p)
    (lo : 3*p ≤ j) (hi : j ≤ m) : CuAt y (b+j) p :=
  (e.sub hi).tail.cube cu lo
end Canonical
end OMA.CurlingProof

namespace OMA.CurlingProof
section RepeatedWords
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}
lemma Actual.diverge (A : Actual w B M) (low : m ≤ i) (big : B < m)
    (diff : i < j) (copy : Tail w w i j m) :
    ∃ k, 0 ≤ k ∧ w (i+k) ≠ w (j+k) ∧ Tail w w (i+k) (j+k) (m+k) := by
  classical
  have bp := A.bp
  have ex : ∃ n : ℕ, w (i+n) ≠ w (j+n) := by
    by_contra! all
    have top := A.top
    obtain ⟨z,lo,hi,two⟩ := A.windows (i+3*(j-i)+B) (by omega) 2 le_rfl (by omega)
    have cube : CuAt w z (j-i) := by
      refine ⟨by omega,?_⟩
      intro u left right
      have e := all (u-i).toNat
      rwa [show i+((u-i).toNat:ℤ) = u by omega,
        show j+((u-i).toNat:ℤ) = u+(j-i) by omega] at e
    have := A.force z (j-i) (by omega) (by omega) cube
    omega
  let k : ℤ := Nat.find ex
  refine ⟨k,by dsimp [k]; omega,Nat.find_spec ex,?_⟩
  intro u lo hi
  rw [add_assoc,add_assoc]
  by_cases neg : k+u < 0
  · exact copy _ (by omega) neg
  have eq : k = (Nat.find ex:ℤ) := rfl
  have v := not_not.mp (Nat.find_min ex (show (k+u).toNat < Nat.find ex by omega))
  rwa [Int.toNat_of_nonneg (by omega : 0 ≤ k+u)] at v
end RepeatedWords
end OMA.CurlingProof

namespace OMA.CurlingProof
section FirstDeparture
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}
structure Jump (w : Line) (a p : ℤ) : Prop where
  start : 0 ≤ a
  low : w a = 2
  high : w (a+3*p) = 3
  least : LeastCu w (a+3*p) p
end FirstDeparture
end OMA.CurlingProof

namespace OMA.CurlingProof
section DepartureBounds
variable {w : Line} {B M a p q : ℤ}
lemma Jump.double (u : Jump w a p) (v : Jump w a q) (lt : p < q) : 2*p < q := by
  by_contra! bad
  have pp := u.least.1.1
  have big := v.least.1.2
  have small := u.least.1.2
  have e := big (a+3*p-q) (by omega) (by omega)
  rw [sub_add_cancel,u.high] at e
  have f := small (a+2*p-q) (by omega) (by omega)
  rw [show a+2*p-q+p = a+3*p-q by omega,e] at f
  have h := big (a+2*p-q) (by omega) (by omega)
  rw [sub_add_cancel,f] at h
  have g := small (a+p) (by omega) (by omega)
  rw [show a+p+p = a+2*p by omega,← h] at g
  have z := small a (by omega) (by omega)
  rw [u.low,g] at z
  omega
theorem Actual.separate (A : Actual w B M) (u : Jump w a p) (v : Jump w a q)
    (large : 2*B ≤ p) (lt : p < q) : ¬ Tail w w (a+p) (a+q) B := by
  intro copy
  have bp := A.bp
  have nn := u.start
  have top := A.top
  have gap := u.double v lt
  obtain ⟨i,lo,hi,low⟩ := A.windows (a+p) (by omega) 2 le_rfl (by omega)
  have big := v.least.1.2
  have small := u.least.1.2
  have mirror : Pat w (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have eq := copy (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at eq
      exact eq.symm
    have eq := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at eq
    exact eq.symm.trans (small _ (by omega) (by omega))
  have cu : CuAt w (i+q+2*p) p := ⟨by omega,mirror.sub (by omega) (by omega)⟩
  have force := A.force _ _ (by omega : B ≤ i+q+2*p) (by omega) cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (small i (by omega) (by omega)).trans (small (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,low] at eq
  omega
lemma unique_bound {α : Type} (r : α → ℤ → Prop) (s : Finset α)
    (un : ∀ x p q, r x p → r x q → p = q) :
    ∃ N : ℤ, ∀ x ∈ s, ∀ p, r x p → p ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases yes : ∃ p, r a p
    · obtain ⟨p,hit⟩ := yes
      refine ⟨max N p,?_⟩
      intro x hx q v
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x
        rw [un _ _ _ v hit]
        exact le_max_right _ _
      exact (bound _ mem q v).trans (le_max_left _ _)
    refine ⟨N,?_⟩
    intro x hx q v
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x
      exact False.elim (yes ⟨q,v⟩)
    exact bound _ mem q v
lemma Actual.fixed (A : Actual w B M) (a : ℤ) :
    ∃ N : ℤ, ∀ p, Jump w a p → p ≤ N := by
  let digit := Fin B.toNat → Fin (M+1).toNat
  let R (x : digit) (p : ℤ) := Jump w a p ∧ 2*B ≤ p ∧
    ∀ i : Fin B.toNat, w (a+p-B+i.val) = (x i).val
  have same (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : Tail w w (a+p) (a+q) B := by
    intro i lo hi
    let k : Fin B.toNat := ⟨(B+i).toNat,by omega⟩
    have eq := (u.2.2 k).trans (v.2.2 k).symm
    have val : (k.val:ℤ) = B+i := by dsimp [k]; omega
    rwa [show a+p-B+k.val = a+p+i by omega,show a+q-B+k.val = a+q+i by omega] at eq
  have unique (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact False.elim (A.separate u.1 v.1 u.2.1 lt (same x p q u v))
    · exact eq
    exact False.elim (A.separate v.1 u.1 v.2.1 gt (same x q p v u))
  obtain ⟨N,all⟩ := unique_bound R Finset.univ unique
  refine ⟨max N (2*B),?_⟩
  intro p jump
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  have nn := jump.start
  have law (i : Fin B.toNat) := (A.law (a+p-B+i.val) (by omega)).bounds
  let x : digit := fun i => ⟨(w (a+p-B+i.val)).toNat,by have := law i; omega⟩
  refine (all x (Finset.mem_univ x) p ⟨jump,by omega,?_⟩).trans (le_max_left _ _)
  intro i
  dsimp [x]
  have := law i
  omega
theorem Actual.bounded_starts (A : Actual w B M) (n : ℕ) :
    ∃ N : ℤ, ∀ a p : ℤ, a ≤ n → Jump w a p → p ≤ N := by
  induction n with
  | zero =>
    obtain ⟨N,all⟩ := A.fixed 0
    refine ⟨N,?_⟩
    intro a p le h
    have := h.start
    rw [show a = 0 by omega] at h
    exact all p h
  | succ n ih =>
    obtain ⟨L,first⟩ := ih
    obtain ⟨N,all⟩ := A.fixed (n+1:ℕ)
    refine ⟨max L N,?_⟩
    intro a p le h
    by_cases earlier : a ≤ n
    · exact (first _ p earlier h).trans (le_max_left _ _)
    rw [show a = ((n+1:ℕ):ℤ) by omega] at h
    exact (all p h).trans (le_max_right _ _)
end DepartureBounds
end OMA.CurlingProof

namespace OMA.CurlingProof
section InternalSupport
variable {w : Line} {B M a p t d : ℤ}
lemma History.cube_fits (f : History w B M) (late : 2*B ≤ t)
    (cu : CuAt w t d) : 3*d ≤ t := by
  have sq := f.square_fits late (cu.square (a:=t) (by have := cu.1; omega) le_rfl)
  by_contra! bad
  have bp := f.bp
  have e := cu.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at e
  have u := cu.2 (-1+d) (by omega) (by omega)
  have := (f.law (-1+d+d) (by omega)).bounds
  omega
lemma Actual.slide (A : Actual w B M) (nn : 0 ≤ a) (big : 2*B ≤ p)
    (cu : CuAt w (a+3*p) p) : ∃ s, a ≤ s ∧ s < a+B ∧ Jump w s p := by
  classical
  have bp := A.bp
  have top := A.top
  obtain ⟨i,lo,hi,two⟩ := A.windows (a+3*p+B) (by omega) 2 le_rfl (by omega)
  have extend (k : ℤ) (kp : 0 ≤ k)
      (eq : ∀ j, 0 ≤ j → j < k → w (a+2*p+j) = w (a+3*p+j)) :
      CuAt w (a+3*p+k) p := by
    refine ⟨cu.1,?_⟩
    intro j l r
    by_cases early : j+p < a+3*p
    · exact cu.2 j (by omega) early
    have e := eq (j-(a+2*p)) (by omega) (by omega)
    rwa [show a+2*p+(j-(a+2*p)) = j by omega,show a+3*p+(j-(a+2*p)) = j+p by omega] at e
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ w (a+2*p+n) ≠ w (a+3*p+n) := by
    by_contra! all
    have v : CuAt w i p := by
      have h := extend (i-(a+3*p)) (by omega) (by
        intro j l r
        have e := all j.toNat (by omega)
        rwa [Int.toNat_of_nonneg l] at e)
      rwa [show a+3*p+(i-(a+3*p)) = i by omega] at h
    have := A.force i p (by omega) (by omega) v
    omega
  let k : ℤ := Nat.find ex
  have kn : k = (Nat.find ex:ℤ) := rfl
  obtain ⟨kb,ne⟩ := Nat.find_spec ex
  have v := extend k (by omega) (by
    intro j l r
    have eq : ¬ (w (a+2*p+j.toNat) ≠ w (a+3*p+j.toNat)) :=
      fun bad => Nat.find_min ex (show j.toNat < Nat.find ex by omega) ⟨by omega,bad⟩
    rw [Int.toNat_of_nonneg l] at eq
    exact not_not.mp eq)
  let u := a+3*p+k
  have un : u = a+3*p+k := rfl
  change CuAt w u p at v
  change w (a+2*p+k) ≠ w (a+3*p+k) at ne
  rw [show a+2*p+k = u-p by omega,← un] at ne
  have back := v.2.tail (i:=u-p) (h:=B) (by omega) (by omega)
  rw [sub_add_cancel] at back
  have diff := (A.law (u-p) (by omega)).mismatch (A.law u (by omega)) back ne
  have force := A.force u p (by omega) (by omega) v
  have low : w (u-p) = 2 := by omega
  have least : LeastCu w u p := by
    refine ⟨v,?_⟩
    intro r lt other
    obtain ⟨d,_,small⟩ := v.earlier other lt
    have room := A.cube_fits (by omega : 2*B ≤ u-p) small
    have := A.force _ _ (by omega) room small
    omega
  have start : w (u-3*p) = 2 := by
    rw [v.2 _ (by omega) (by omega),v.2 (u-3*p+p) (by omega) (by omega),
      show u-3*p+p+p = u-p by omega,low]
  exact ⟨u-3*p,by omega,by omega,by omega,start,by rw [sub_add_cancel]; omega,
    by rwa [sub_add_cancel]⟩
theorem Actual.initial_cubes (A : Actual w B M) (n : ℕ) :
    ∃ K : ℤ, 2*B ≤ K ∧ ∀ a p : ℤ, 0 ≤ a → a ≤ n → CuAt w (a+3*p) p → p ≤ K := by
  obtain ⟨L,bound⟩ := A.bounded_starts (n+B.toNat)
  refine ⟨max L (2*B),le_max_right _ _,?_⟩
  intro a p nn le cu
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  obtain ⟨s,_,hi,jump⟩ := A.slide nn (by omega) cu
  exact (bound s p (by omega) jump).trans (le_max_left _ _)
structure Internal (w : Line) (a K B : ℤ) : Prop where
  nn : 0 ≤ a
  bound : 2*B ≤ K
  cap : ∀ p, CuAt w (a+3*p) p → p ≤ K
  inside : ∀ j p, 3*K < j → CuAt w (a+j) p → 3*p < j
theorem Actual.internal (A : Actual w B M) (n : ℕ) :
    ∃ K, ∀ a : ℤ, 0 ≤ a → a ≤ n → Internal w a K B := by
  obtain ⟨K,ge,bound⟩ := A.initial_cubes n
  refine ⟨K,?_⟩
  intro a nn le
  refine ⟨nn,ge,fun p => bound a p nn le,?_⟩
  intro j p late cu
  have bp := A.bp
  have room := A.cube_fits (by omega : 2*B ≤ a+j) cu
  by_contra! bad
  have := bound (a+j-3*p) p (by omega) (by omega) (by rwa [sub_add_cancel])
  omega
end InternalSupport
end OMA.CurlingProof

namespace OMA.CurlingProof
section TailCoverage
variable {w : Line} {a b t n B M K : ℤ}
lemma Actual.later (A : Actual w B M) (n : ℤ) :
    ∃ N : ℤ, ∀ a, N < a → ∃ b, a < b ∧ Block w w a b n := by
  let Alphabet := Fin n.toNat → Fin (M+1).toNat
  let label (a : ℤ) (ha : B ≤ a) : Alphabet := fun k =>
    ⟨(w (a+k.val)).toNat,by
      have := (A.law (a+k.val) (by omega)).bounds
      omega⟩
  let last (x : Alphabet) (a : ℤ) := (∃ ha, label a ha = x) ∧
    ∀ b, a < b → ¬ Block w w a b n
  have order (x : Alphabet) (i j : ℤ) (l : last x i) (r : last x j) : j ≤ i := by
    by_contra! bad
    obtain ⟨⟨hi,u⟩,none⟩ := l
    obtain ⟨⟨hj,v⟩,_⟩ := r
    apply none _ bad
    intro k lo up
    let d : Fin n.toNat := ⟨k.toNat,by omega⟩
    have eq := congrArg Fin.val (congrFun (u.trans v.symm) d)
    change (w (i+k.toNat)).toNat = (w (j+k.toNat)).toNat at eq
    rw [Int.toNat_of_nonneg lo] at eq
    have := (A.law (i+k) (by omega)).bounds
    have := (A.law (j+k) (by omega)).bounds
    omega
  obtain ⟨L,high⟩ := unique_bound last Finset.univ fun x i j l r =>
    le_antisymm (order x j i r l) (order x i j l r)
  refine ⟨max B L,?_⟩
  intro a late
  have h : B ≤ a := by omega
  by_contra! bad
  have := high (label a h) (Finset.mem_univ _) a ⟨⟨h,rfl⟩,bad⟩
  omega

/-- Fix the desired length *before* choosing a late cut. A whole
tail of this length at every such cut lies on a legal observed
circle of at least that circumference. The point of divergence
may be arbitrarily far to the right. -/
theorem Actual.cover_tail (A : Actual w B M) (big : B < K) :
    ∃ N : ℤ, ∀ c, N ≤ c → ∃ x q j, K ≤ q ∧ Circle x q B M ∧ Observed w x q ∧
      Tail w x c j K := by
  have := A.bp
  obtain ⟨E,after⟩ := A.later (3*K)
  refine ⟨max E 0+3*K+1,?_⟩
  intro c late
  obtain ⟨b,hi,bl⟩ := after (c-3*K) (by omega)
  have e := bl.tail
  rw [sub_add_cancel] at e
  obtain ⟨h,pos,ne,tail⟩ := A.diverge (by omega) (by omega) (by omega) e
  obtain ⟨s,p,side,hit,fit,cu,long⟩ := A.expose tail (by omega) (by omega) (by omega) ne
  have part : Tail w w c (s-h) K := by
    rcases side with f|f
    · rw [show s-h = c by omega]
      exact Tail.refl _ _ _
    rw [show s-h = b+3*K by omega]
    exact e.sub (by omega)
  have inC : ContainsWord w c K s p :=
    ⟨hit,cu,fit,by omega,s-h,by omega,by omega,part⟩
  obtain ⟨x,q,_,j,_,_,_,_,size,g,obs,link⟩ := A.lift (by omega) inC
  exact ⟨x,q,j,size,g,obs,link⟩
end TailCoverage
end OMA.CurlingProof

namespace OMA.CurlingProof
section LateOccurrences
variable {w x y : Line} {a b h n B M p q t : ℤ}
lemma Block.forward (u : Block w x a b n) (pr : MinCyc x q)
    (room : h+q ≤ n) (t : ℤ) : ∃ c, a ≤ c ∧ c < a+q ∧ Block w x c t h := by
  let z := (t-b)%q
  have low : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have high : z < q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,by omega,?_⟩
  intro i l r
  rw [add_assoc,u _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
def Repeats (w x : Line) (t h : ℤ) : Prop :=
  ∀ N : ℤ, ∃ a, N ≤ a ∧ Block w x a t h
lemma Actual.late_triple (A : Actual w B M) (N : ℤ) :
    ∃ L : ℤ, ∀ x q, L ≤ q → Circle x q B M → Observed w x q →
      ∃ a b, N ≤ a ∧ Block w x a b (3*q) := by
  obtain ⟨K,_,bound⟩ := A.initial_cubes N.toNat
  refine ⟨K+1,?_⟩
  intro x q big g obs
  obtain ⟨a,b,nn,bl⟩ := obs.promote A.toHistory g
  refine ⟨a,b,?_,bl⟩
  by_contra! bad
  have cu : CuAt x (b+3*q) q := ⟨g.prim.1,g.prim.2.1.onSeg _ _⟩
  have := bound a q nn (by omega) (bl.flip.cube cu le_rfl le_rfl)
  omega
end LateOccurrences
end OMA.CurlingProof

namespace OMA.CurlingProof
section Nuclei
def TwoBefore (x : Line) (i d : ℤ) : Prop :=
  ∃ j, i-d ≤ j ∧ j < i ∧ x j = 2
end Nuclei
section InternalPromotion
variable {x y z : Line} {Q R P B M p q d a b t h i K D : ℤ}
lemma CuAt.meets (cu : CuAt x t p) (lo : t-3*p ≤ a) (hi : a < t) (low : x a = 2) :
    TwoBefore x t p := by
  by_contra bad
  have gap : NoTwo x (t-p) t := fun i l h v => bad ⟨i,l,h,v⟩
  exact gap.extend cu.1 cu.2 le_rfl a lo hi low
end InternalPromotion
end OMA.CurlingProof

namespace OMA.CurlingProof
section RootedSearch
variable {w x y : Line} {B M q p D K a i t : ℤ}
lemma Actual.enlarge (A : Actual w B M) (le : B ≤ D) : Actual w D M := by
  have bp := A.bp
  refine ⟨⟨by omega,A.pad,?_,fun i hi => A.support i (by omega),
    fun i p hi => A.force i p (by omega),fun i hi => A.mark i (by omega)⟩,
    A.top,fun i r p hi => A.strong i r p (by omega),?_⟩
  · intro i hi
    have law := A.law i (by omega)
    refine ⟨law.bounds,?_,?_⟩
    · intro high
      obtain ⟨d,pow,fit⟩ := law.high high
      exact ⟨d,pow,fit.trans le⟩
    · exact fun r p high fit => A.strong i r p (by omega) (by omega) (by omega)
  · intro i hi z lo up
    obtain ⟨j,l,h,hz⟩ := A.windows i (by omega) z lo up
    exact ⟨j,by omega,h,hz⟩
end RootedSearch
end OMA.CurlingProof

namespace OMA.CurlingProof
section Prediction
structure Predictor (x : Line) (L : ℤ) (N : ℕ) : Prop where
  low : ∀ i, L ≤ i → 2 ≤ x i
  force : ∀ i p, L ≤ i-3*p → 3*p ≤ (N:ℤ) → CuAt x i p → 3 ≤ x i
  high : ∀ a b i, L ≤ a → L ≤ b → x a = 2 → 0 < i → Block x x a b i →
    4 ≤ x (a+i) → x (a+i) ≤ x (b+i)
variable {x : Line} {L Q a b t B M p i : ℤ} {N m j n : ℕ}
lemma Actual.predict (A : Actual x B M) (large : 2*B ≤ L) (N : ℕ) : Predictor x L N := by
  have bp := A.bp
  refine ⟨fun i _ => (A.law i (by omega)).bounds.1,?_,?_⟩
  · intro i p _ _ cu
    have := cu.1
    exact A.force i p (by omega) (by omega) cu
  intro a b i la lb low pos copy high
  obtain ⟨p,pow,span⟩ := (A.law _ (by omega : B ≤ a+i)).high high
  have pp := pow.1
  have := mul_le_mul_of_nonneg_right high pp.le
  have tail : NoTwo x (a+i-p) (a+i) := by
    intro j lo hi hit
    have cu : CuAt x j p := ⟨pp,pow.2.sub (by omega) hi.le⟩
    have := A.force j p (by omega) (by omega) cu
    omega
  have gap := tail.extend pp pow.2 le_rfl
  have fit : x (a+i)*p ≤ i := by
    by_contra! bad
    exact gap a (by omega) (by omega) low
  exact (A.law (b+i) (by omega)).lower _ p high span
    ⟨pp,copy.tail.pat pp pow.2 fit⟩
lemma Predictor.inGap (g : Predictor x L N) (la : L ≤ a) (lb : L ≤ b)
    (low : x a = 2) (start : x b = 2) (gap : NoTwo x (a+1) (a+i))
    (other : NoTwo x (b+1) (b+i)) : Block x x a b i := by
  suffices h : ∀ j : ℕ, (j:ℤ) ≤ i → Block x x a b j from
    fun k lo hi => h (k+1).toNat (by omega) k lo (by omega)
  intro j
  induction j with
  | zero => intro _ _ _ _; omega
  | succ j ih =>
    intro size k lo hi
    have prev := ih (by omega)
    by_cases early : k < j
    · exact prev _ lo early
    by_cases first : k = 0
    · rw [first,add_zero,add_zero,low,start]
    have eq : k = (j:ℤ) := by omega
    subst k
    have := gap (a+j) (by omega) (by omega)
    have := other (b+j) (by omega) (by omega)
    have := g.low (a+j) (by omega)
    have := g.low (b+j) (by omega)
    have := g.high a b j la lb low (by omega) prev
    have := g.high b a j lb la start (by omega) prev.flip
    omega
end Prediction
end OMA.CurlingProof

namespace OMA.CurlingProof
section OrdinaryCuts
open Finset
variable {x : Line} {L a A : ℤ} {B N m k : ℕ}
def PriorTwo (x : Line) (a : ℤ) (m : ℕ) : Prop :=
  x a = 2 ∧ NoTwo x (a+1) (a+m)
lemma prior_exists (h : ∃ j, a-(B:ℤ) ≤ j ∧ j < a ∧ x j = 2) :
    ∃ d ∈ range B, PriorTwo x (a-↑(d+1)) (d+1) := by
  classical
  obtain ⟨j,l,r,e⟩ := h
  have hit : ∃ d : ℕ, d < B ∧ x (a-↑(d+1)) = 2 := by
    refine ⟨(a-j-1).toNat,by omega,?_⟩
    rwa [show a-↑((a-j-1).toNat+1) = j by omega]
  obtain ⟨lt,low⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,mem_range.mpr lt,low,?_⟩
  intro i lo hi eq
  apply Nat.find_min hit (show (a-i-1).toNat < Nat.find hit by omega)
  refine ⟨by omega,?_⟩
  rwa [show a-↑((a-i-1).toNat+1) = i by omega]
end OrdinaryCuts
section AlignExits
structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p
variable {x : Line} {a b B K M Q t p i : ℤ}
lemma ExitAt.start (h : ExitAt x t p) : x (t-3*p) = 2 := by
  have := h.least.1.1
  rw [h.least.1.2 _ (by omega) (by omega),h.least.1.2 (t-3*p+p) (by omega) (by omega),
    show t-3*p+p+p = t-p by omega,h.two]
def Aligns (x : Line) (t B p : ℤ) : Prop :=
  ∃ K, t ≤ K ∧ K < t+p ∧ K < t+B ∧ NoTwo x t (K+1) ∧ ExitAt x K p
lemma Actual.matched (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p)
    (ne : x (t-p) ≠ x t) : x (t-p) = 2 ∧ x t = 3 := by
  have bp := g.bp
  have pp := cu.1
  have high := g.force _ _ (by omega) fit cu
  have e := cu.2.tail (i:=t-p) (h:=2*p) (by omega) (by omega)
  rw [sub_add_cancel] at e
  by_cases big : B ≤ p
  · have := (g.law (t-p) (by omega)).mismatch (g.law t (by omega))
      (e.sub (by omega)) ne
    omega
  obtain ⟨j,l,r,low⟩ := two
  have start := cu.2 (j-p) (by omega) (by omega)
  rw [sub_add_cancel,low] at start
  have copy : Block x x (j-p) j (t-j) := by
    intro i lo hi
    have := cu.2 (j-p+i) (by omega) (by omega)
    rwa [show j-p+i+p = j+i by omega] at this
  have pred := g.predict le_rfl 0
  have left := pred.high _ _ _ (by omega) (by omega) start (by omega) copy
  have right := pred.high _ _ _ (by omega) (by omega) low (by omega) copy.flip
  rw [show j-p+(t-j) = t-p by omega,show j+(t-j) = t by omega] at left right
  have := (g.law (t-p) (by omega)).bounds.1
  omega
lemma Actual.align (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p) : Aligns x t B p := by
  classical
  have bp := g.bp
  have pos := cu.1
  have any : ∃ n : ℕ, x (t-p+n) = 2 := by
    obtain ⟨j,l,r,e⟩ := two
    exact ⟨(j-(t-p)).toNat,by rwa [show t-p+↑(j-(t-p)).toNat = j by omega]⟩
  let k : ℤ := Nat.find any
  have ke : k = (Nat.find any:ℤ) := rfl
  have kp : k < p := by
    obtain ⟨j,l,r,e⟩ := two
    have := Nat.find_min' any (m:=(j-(t-p)).toNat)
      (by rwa [show t-p+↑(j-(t-p)).toNat = j by omega])
    omega
  have low : x (t+k-p) = 2 := by
    rw [show t+k-p = t-p+Nat.find any by omega]
    exact Nat.find_spec any
  have extend (n : ℕ) (le : (n:ℤ) ≤ k) : CuAt x (t+n) p := by
    induction n with
    | zero => simpa using cu
    | succ n ih =>
      have v := ih (by omega)
      have same : x (t+n-p) = x (t+n) := by
        by_contra ne
        have meet : TwoBefore x (t+n) p := by
          refine v.meets (a:=t+k-p) (by omega) (by omega) low
        have l := (g.matched (by omega) (by omega) v meet ne).1
        exact Nat.find_min any (show n < Nat.find any by omega)
          (by rwa [show t-p+n = t+n-p by omega])
      simpa only [Nat.cast_succ,← add_assoc] using v.step same
  have last : CuAt x (t+k) p := extend _ le_rfl
  have force := g.force _ _ (by omega) (by omega) last
  have gap : NoTwo x t (t+k+1) := by
    intro i l h eq
    have v := extend (i-t).toNat (by omega)
    rw [show t+↑(i-t).toNat = i by omega] at v
    have := g.force i p (by omega) (by omega) v
    omega
  obtain ⟨j,l,r,e⟩ := g.windows (t+B) (by omega) 2 le_rfl (by have := g.top; omega)
  have kb : k < B := by
    by_contra! bad
    exact gap j (by omega) (by omega) e
  have hit := (g.matched (by omega) (by omega) last
    ⟨t+k-p,le_rfl,by omega,low⟩ (by omega)).2
  refine ⟨t+k,by omega,by omega,by omega,gap,hit,low,last,?_⟩
  intro q lt other
  obtain ⟨d,_,small⟩ := last.earlier other lt
  have room := g.cube_fits (by omega : 2*B ≤ t+k-p) small
  have := g.force _ _ (by omega) room small
  omega
end AlignExits
end OMA.CurlingProof

namespace OMA.CurlingProof
section GapLabels
variable {x : Line} {a b p q Q B M t : ℤ} {m n : ℕ}
def GapAtEnd (x : Line) (t : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ x (t-m) = 2 ∧ NoTwo x (t-m+1) t
lemma gap_label (w : ∃ j, t-B ≤ j ∧ j < t ∧ x j = 2) :
    ∃ m : ℕ, (m:ℤ) ≤ B ∧ GapAtEnd x t m := by
  have w' : ∃ j, t-(B.toNat:ℤ) ≤ j ∧ j < t ∧ x j = 2 := by
    obtain ⟨j,l,r,low⟩ := w
    exact ⟨j,by omega,r,low⟩
  obtain ⟨d,mem,low,gap⟩ := prior_exists w'
  have := Finset.mem_range.mp mem
  rw [sub_add_cancel] at gap
  exact ⟨d+1,by omega,by omega,low,gap⟩
lemma GapAtEnd.short (v : GapAtEnd x t m) (low : x a = 2) (lt : a < t) : a ≤ t-m := by
  by_contra! bad
  exact v.2.2 a (by omega) lt low
lemma GapAtEnd.tail (pred : Predictor x a 0)
    (u : GapAtEnd x (a+p) m) (v : GapAtEnd x (a+q) m)
    (low : x a = 2) (pp : 0 < p) (qp : 0 < q) :
    Tail x x (a+p) (a+q) m := by
  have l := u.short low (by omega)
  have r := v.short low (by omega)
  have e := pred.inGap (i:=m) l r u.2.1 v.2.1
    (by rw [sub_add_cancel]; exact u.2.2) (by rw [sub_add_cancel]; exact v.2.2)
  have h := e.tail
  rwa [sub_add_cancel,sub_add_cancel] at h
lemma ExitAt.baseJump (u : ExitAt x (a+3*p) p) : Jump (offset x a) 0 p := by
  have lo := u.start
  rw [show a+3*p-3*p = a by omega] at lo
  refine ⟨le_rfl,?_,?_,?_⟩
  · simpa only [offset,add_zero] using lo
  · rw [zero_add]
    exact u.three
  rw [zero_add,offset_least]
  exact u.least
lemma ExitAt.distinguish (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (lt : p < q) (pred : Predictor x a 0)
    (ban : ∀ i, a+3*p ≤ i → x i = 2 → ¬ CuAt x i p)
    (small : GapAtEnd x (a+p) m) (large : GapAtEnd x (a+q) m) : False := by
  have pp := u.least.1.1
  have low := u.start
  rw [show a+3*p-3*p = a by omega] at low
  have gap := u.baseJump.double v.baseJump lt
  have same := GapAtEnd.tail pred small large low pp (by omega)
  let i := a+p-m
  have ie : i = a+p-m := rfl
  have lo : a ≤ i := small.short low (by omega)
  have hi : i < a+p := by have := small.1; omega
  have two : x i = 2 := small.2.1
  have big := v.least.1.2
  have little := u.least.1.2
  have mirror : Pat x (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have h := same (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at h
      exact h.symm
    have h := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at h
    exact h.symm.trans (little _ (by omega) (by omega))
  have cu : CuAt x (i+q+2*p) p := ⟨pp,mirror.sub (by omega) (by omega)⟩
  apply ban _ (by omega) _ cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (little i (by omega) (by omega)).trans (little (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,two] at eq
  exact eq.symm
lemma Actual.labels (g : Actual x B M) (late : 2*B ≤ a)
    (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (sl : GapAtEnd x (a+p) m) (sr : GapAtEnd x (a+q) m) : p = q := by
  have bp := g.bp
  have pp := u.least.1.1
  have qp := v.least.1.1
  have ban (r : ℤ) (pos : 0 < r) (i : ℤ) (h : a+3*r ≤ i) (low : x i = 2) (cu : CuAt x i r) :
      False := by
    have := g.force _ _ (by omega) (by omega) cu
    omega
  rcases lt_trichotomy p q with less|equal|gt
  · exact False.elim (u.distinguish v less (g.predict late 0) (ban p pp) sl sr)
  · exact equal
  exact False.elim (v.distinguish u gt (g.predict late 0) (ban q qp) sr sl)
end GapLabels
end OMA.CurlingProof

namespace OMA.CurlingProof
section DisjointMarkers
structure Marker where
  stop : ℤ
  len : ℤ
def Marker.ends (A : Marker) (z : Line) (t : ℤ) := Tail z z A.stop t A.len
structure HardEnd (z : Line) (A : Marker) : Prop where
  pos : 0 < A.len
  low : z (A.stop-1) = 2
  hard : Hard z A.stop A.len
def Apart (z : Line) (A C : Marker) : Prop :=
  ∀ a c, A.ends z a → C.ends z c → a ≤ c-C.len ∨ c ≤ a-A.len
structure EndPair (z : Line) (A C : Marker) : Prop where
  left : HardEnd z A
  right : HardEnd z C
  apart : Apart z A C
variable {z : Line} {B M a b c d t : ℤ} {A C D E : Marker}
lemma Marker.here (A : Marker) (z : Line) : A.ends z A.stop := Tail.refl _ _ _
lemma Marker.ends.low (v : A.ends z a) (h : HardEnd z A) : z (a-1) = 2 := by
  have eq := v (-1) (by have := h.pos; omega) (by omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
  exact eq.symm
lemma Marker.ends.same (v : A.ends z a) (u : A.ends z b) : Tail z z a b A.len :=
  Tail.trans (Tail.flip v) u
lemma Marker.ends.transfer (v : A.ends z a) (e : Tail z z a b d) (le : A.len ≤ d) :
    A.ends z b := Tail.trans v (e.sub le)
lemma Marker.ends.square (v : A.ends z a) (h : HardEnd z A) (sq : SqAt z a d) :
    A.len ≤ d ∧ A.ends z (a-d) := by
  have le := h.hard a v d sq
  exact ⟨le,v.transfer sq.tail.flip le⟩
lemma HardEnd.distance (h : HardEnd z A) (u : A.ends z a) (v : A.ends z b) (lt : a < b) :
    a ≤ b-A.len := by
  by_contra! bad
  have e := u.same v
  have s : SqAt z b (b-a) := by
    have copy : Tail z z a (a+(b-a)) A.len := by rwa [show a+(b-a) = b by omega]
    have := copy.square (by omega) (by omega)
    rwa [show a+(b-a) = b by omega] at this
  have := h.hard _ v _ s
  omega
lemma Apart.flip (u : Apart z A C) : Apart z C A := fun _ _ x y => (u _ _ y x).symm
lemma EndPair.flip (u : EndPair z A C) : EndPair z C A := ⟨u.right,u.left,u.apart.flip⟩
lemma EndPair.nontrivial (u : EndPair z A C) : 1 < A.len := by
  have := u.left.pos
  have := u.right.pos
  by_contra! small
  have e : A.ends z C.stop := by
    intro i l h
    rw [show i= -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,u.left.low,u.right.low]
  have := u.apart _ _ e (C.here z)
  omega
lemma two_marker (h : z (t-2) ≠ 2) (l : z (t-1) = 2) : HardEnd z ⟨t,2⟩ := by
  refine ⟨by change (0:ℤ) < 2; decide,l,?_⟩
  change Hard z t 2
  intro j e d sq
  by_contra! bad
  have := sq.1
  have eq : d = 1 := by omega
  subst d
  have f := e.flip.sq sq (by omega)
  have g := f.2 (t-2) (by omega) (by omega)
  rw [show t-2+1 = t-1 by omega,l] at g
  exact h g
end DisjointMarkers
end OMA.CurlingProof

namespace OMA.CurlingProof
section PrecedingWords
variable {z : Line} {A C D E : Marker} {a c d B M : ℤ}
def Clean (z : Line) (A D : Marker) : Prop :=
  A.len ≤ D.len ∧ A.ends z D.stop ∧
    ∀ u t, D.ends z t → A.ends z u → u < t → u ≤ t-D.len
lemma Clean.occurs (k : Clean z A D) (e : D.ends z a) : A.ends z a :=
  k.2.1.transfer e k.1
lemma Clean.hardEnd (k : Clean z A D) (h : HardEnd z A) : HardEnd z D := by
  refine ⟨h.pos.trans_le k.1,k.2.1.low h,?_⟩
  intro t copy d sq
  obtain ⟨_,prior⟩ := (k.occurs copy).square h sq
  have := sq.1
  have := k.2.2 _ _ copy prior (by omega)
  omega
lemma HardEnd.clean (h : HardEnd z A) : Clean z A A :=
  ⟨le_rfl,A.here z,fun _ _ v u => h.distance u v⟩
end PrecedingWords
end OMA.CurlingProof

namespace OMA.CurlingProof
section MarkerCountdown
variable {z : Line} {A C D E : Marker} {a b c d t u r s m n B M : ℤ}
structure NextEnd (z : Line) (C : Marker) (a c : ℤ) : Prop where
  later : a < c
  hit : C.ends z c
  first : ∀ b, a < b → C.ends z b → c ≤ b
structure UntilEnd (z : Line) (A C : Marker) (a c : ℤ) : Prop extends NextEnd z C a c where
  fromA : A.ends z a
lemma NextEnd.unique (f : NextEnd z C a b) (g : NextEnd z C a c) : b = c :=
  le_antisymm (f.first c g.later g.hit) (g.first b f.later f.hit)
lemma NextEnd.middle (f : NextEnd z C a c) (l : a ≤ b) (r : b < c) : NextEnd z C b c :=
  ⟨r,f.hit,fun _ lt => f.first _ (l.trans_lt lt)⟩
lemma UntilEnd.room (v : UntilEnd z A C a c) (g : EndPair z A C) : C.len ≤ c-a := by
  have := g.left.pos
  have := g.apart a c v.fromA v.hit
  have := v.later
  omega
lemma Marker.ends.copy (h : A.ends z a) (e : Tail z z c t m) (l : c-m ≤ a-A.len)
    (r : a ≤ c) : A.ends z (t-(c-a)) := by
  intro i lo hi
  rw [h _ lo hi,show a+i = c+(a-c+i) by omega,e _ (by omega) (by omega)]
  congr 1
  omega
lemma UntilEnd.transfer (u : UntilEnd z A C a c) (g : EndPair z A C)
    (copy : Tail z z c t (c-a+A.len)) : UntilEnd z A C (t-(c-a)) t := by
  have pos := g.left.pos
  have lt := u.later
  have fromA := u.fromA.copy copy (by omega) lt.le
  have span := u.room g
  refine ⟨⟨by omega,u.hit.transfer copy (by omega),?_⟩,fromA⟩
  intro b early h
  by_contra! bad
  have := g.apart _ _ fromA h
  have back := h.copy copy.flip (by omega) bad.le
  have := u.first _ (by omega) back
  omega
theorem UntilEnd.clean (u : UntilEnd z A C a c) (g : EndPair z A C) :
    Clean z C ⟨c,c-a+A.len⟩ := by
  have pos := g.left.pos
  have span := u.room g
  refine ⟨show C.len ≤ c-a+A.len by omega,u.hit,?_⟩
  intro b t copy h lt
  have v := u.transfer g copy
  have := g.apart _ _ v.fromA h
  change b ≤ t-(c-a+A.len)
  by_contra! bad
  have := g.right.pos
  have := v.first _ (by omega) h
  omega
end MarkerCountdown
end OMA.CurlingProof

namespace OMA.CurlingProof
section MarkerReturns
variable {z : Line} {A C : Marker} {B M a b t k h n : ℤ}
structure ReturnTo (z : Line) (A : Marker) (a b : ℤ) : Prop extends NextEnd z A a b where
  start : A.ends z a
lemma ReturnTo.span (u : ReturnTo z A a b) (h : HardEnd z A) : A.len ≤ b-a := by
  have := h.distance u.start u.hit u.later
  omega
end MarkerReturns
section CommonReturns
variable {z : Line} {A C : Marker} {B M a b c t r p : ℤ}
theorem ReturnTo.prefix_free {d : ℤ} (u : ReturnTo z A a b) (v : ReturnTo z A c d)
    (h : HardEnd z A) (le : b-a ≤ d-c) (e : Block z z a c (b-a)) : b-a = d-c := by
  have copy := e.tail
  rw [show a+(b-a) = b by omega] at copy
  have atC := u.hit.transfer copy (u.span h)
  have := u.later
  have := v.first _ (by omega) atC
  omega
end CommonReturns
end OMA.CurlingProof

namespace OMA.CurlingProof
section TwoRows
structure Row where
  text : Line
  len : ℤ
  a : ℤ
  c : ℤ
def Row.span (R : Row) := R.c-R.a
def Row.hit (R : Row) (x : Line) (t : ℤ) := Tail R.text x R.a t R.len
def Row.repeats (R : Row) : Prop :=
  ∃ i, R.a < i ∧ i < R.c ∧ R.hit R.text i
end TwoRows
end OMA.CurlingProof
