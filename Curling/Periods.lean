module

public import Curling.Basic

@[expose] public section

/-!
# Periods and the obstruction at a generated two

Work on half-open intervals of a line. A square at t uses the entries just before t. Keep the witness length separate from the number of copies.

Proof credit: @Qwert-ly.
-/

/- Periods, repeated suffixes and minimal witnesses -/

namespace OMA.CurlingProof
abbrev Line := ℤ → ℤ
def Pat (x : Line) (a b p : ℤ) : Prop :=
  ∀ i, a ≤ i → i+p < b → x i = x (i+p)
def Cyc (x : Line) (p : ℤ) : Prop :=
  ∀ i, x i = x (i+p)
def MinCyc (x : Line) (p : ℤ) : Prop :=
  0 < p ∧ Cyc x p ∧ ∀ e, 0 < e → e < p → ¬ Cyc x e
def Same (x y : Line) (a b : ℤ) : Prop :=
  ∀ i, a ≤ i → i < b → x i = y i
def SqAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-2*p) t p
def CuAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-3*p) t p
variable {x y z : Line} {p q a b c d t : ℤ}
lemma Pat.sub (h : Pat x a b p) (ac : a ≤ c) (db : d ≤ b) : Pat x c d p :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.flip (h : Same x y a b) : Same y x a b :=
  fun i hi hj => (h i hi hj).symm
lemma Same.sub (h : Same x y a b) (ac : a ≤ c) (db : d ≤ b) : Same x y c d :=
  fun i hi hj => h i (by omega) (by omega)
lemma Same.move (h : Same x y a b) (pos : 0 < p) (k : Pat x a b p) :
    Pat y a b p := by
  intro i lo hi
  rw [← h i lo (by omega), ← h (i+p) (by omega) hi, k i lo hi]
lemma Cyc.onSeg (h : Cyc x p) (a b : ℤ) : Pat x a b p := fun i _ _ => h i
lemma Cyc.back (h : Cyc x p) (i : ℤ) : x i = x (i-p) := by
  have e := h (i-p)
  rw [show i-p+p = i by omega] at e
  exact e.symm
lemma Cyc.diff (h : Cyc x p) (g : Cyc x q) : Cyc x (p-q) := by
  intro i
  rw [← add_sub_assoc, ← g.back (i+p), ← h i]
lemma spread {R : ℤ → Prop} (pos : 0 < p)
    (step : ∀ i, R i ↔ R (i+p)) (first : ∀ i, a ≤ i → i < a+p → R i) :
    ∀ i, R i := by
  have both (n : ℕ) (i : ℤ) (lo : a-n ≤ i) (hi : i < a+p+n) : R i := by
    induction n generalizing i with
    | zero => exact first i (by omega) (by omega)
    | succ n ih =>
      by_cases l : i < a
      · exact (step i).mpr (ih (i+p) (by omega) (by omega))
      by_cases r : i < a+p
      · exact first i (by omega) r
      have e := (step (i-p)).mp (ih (i-p) (by omega) (by omega))
      rwa [show i-p+p = i by omega] at e
  intro i
  exact both ((a-i).toNat+(i-a).toNat) i (by omega) (by omega)
lemma Cyc.allShift (h : Cyc x p) (pos : 0 < p)
    (loc : ∀ i, a ≤ i → i < a+p → x i = x (i+q)) : Cyc x q := by
  refine spread (R:=fun i => x i = x (i+q)) pos ?_ loc
  intro i
  rw [show i+p+q = i+q+p by omega, ← h i, ← h (i+q)]
lemma Cyc.ofPat (h : Cyc x p) (pos : 0 < p) (loc : Pat x a b q)
    (len : a+p+q ≤ b) : Cyc x q :=
  h.allShift (a:=a) pos (fun i lo hi => loc i lo (by omega))
lemma Pat.extend (h : Pat x a b p) (pos : 0 < p) :
    ∃ y, Cyc y p ∧ Same x y a b := by
  let y : Line := fun i => x (a+(i-a)%p)
  have per : Cyc y p := by
    intro i
    dsimp only [y]
    rw [show i+p-a = i-a+p by omega, Int.add_emod_right]
  refine ⟨y,per,?_⟩
  have aux (n : ℕ) (i : ℤ) (lo : a ≤ i) (hi : i < b) (bd : i-a ≤ n) :
      x i = y i := by
    induction n generalizing i with
    | zero =>
      have e : i = a := by omega
      subst i
      simp [y]
    | succ n ih =>
      by_cases l : i < a+p
      · dsimp only [y]
        rw [Int.emod_eq_of_lt (by omega : 0 ≤ i-a) (by omega : i-a< p),
          show a+(i-a) = i by omega]
      have e := h (i-p) (by omega) (by omega)
      rw [show i-p+p = i by omega] at e
      exact e.symm.trans ((ih (i-p) (by omega) (by omega) (by omega)).trans
        (per.back i).symm)
  exact fun i lo hi => aux (i-a).toNat i lo hi (by omega)
def Short (x : Line) (t d : ℤ) : Prop :=
  SqAt x t d ∧ ∀ e, e < d → ¬ SqAt x t e
def LeastCu (x : Line) (t p : ℤ) : Prop :=
  CuAt x t p ∧ ∀ e, e < p → ¬ CuAt x t e
lemma MinCyc.forbid (h : MinCyc x p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False :=
  h.2.2 q small lt (h.2.1.ofPat h.1 seg len)
lemma MinCyc.forbidAbove (h : MinCyc x p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (len : a+p+q ≤ b) : False := by
  have g := h.2.1.ofPat h.1 seg len
  exact h.2.2 (q-p) (by omega) (by omega) (g.diff h.2.1)
lemma LeastCu.root (h : LeastCu x t p) :
    ∃ y, MinCyc y p ∧ Same x y (t-3*p) t := by
  obtain ⟨y,per,same⟩ := h.1.2.extend h.1.1
  refine ⟨y,⟨h.1.1,per,?_⟩,same⟩
  intro e ep ed ey
  exact h.2 e ed ⟨ep,(same.flip.sub (by omega) le_rfl).move ep (ey.onSeg _ _)⟩
lemma LeastCu.forbid (h : LeastCu x t p) (small : 0 < q) (lt : q < p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  exact pr.forbid small lt ((eq.sub lo hi).move small seg) len
lemma LeastCu.forbidAbove (h : LeastCu x t p) (lt : p < q) (sm : q < 2*p)
    (seg : Pat x a b q) (lo : t-3*p ≤ a) (hi : b ≤ t) (len : a+p+q ≤ b) : False := by
  obtain ⟨y,pr,eq⟩ := h.root
  have pos := h.1.1
  exact pr.forbidAbove lt sm ((eq.sub lo hi).move (by omega) seg) len
lemma CuAt.step (h : CuAt x t p) (e : x (t-p) = x t) : CuAt x (t+1) p := by
  refine ⟨h.1,?_⟩
  intro i lo hi
  by_cases lt : i+p< t
  · exact h.2 i (by omega) lt
  · rw [show i+p = t by omega,show i = t-p by omega]
    exact e
lemma CuAt.square (h : CuAt x t p) (lo : t-p ≤ a) (hi : a ≤ t) :
    SqAt x a p := ⟨h.1,h.2.sub (by omega) hi⟩
lemma Pat.unite (h : Pat x a b p) (k : Pat x c d p)
    (middle : c+p ≤ b) : Pat x a d p := by
  intro i lo hi
  by_cases l : i< c
  · exact h i lo (by omega)
  · exact k i (by omega) hi
def offset (x : Line) (a : ℤ) : Line := fun i => x (a+i)
lemma offset_pat : Pat (offset x t) a b p ↔ Pat x (t+a) (t+b) p := by
  constructor
  · intro h i lo hi
    have e := h (i-t) (by omega) (by omega)
    change x (t+(i-t)) = x (t+(i-t+p)) at e
    rwa [show t+(i-t) = i by omega,show t+(i-t+p) = i+p by omega] at e
  · intro h i lo hi
    change x (t+i) = x (t+(i+p))
    rw [← add_assoc]
    exact h (t+i) (by omega) (by omega)
lemma offset_cube : CuAt (offset x t) a p ↔ CuAt x (t+a) p := by
  unfold CuAt
  rw [offset_pat,show t+(a-3*p) = t+a-3*p by omega]
lemma offset_square : SqAt (offset x t) a p ↔ SqAt x (t+a) p := by
  unfold SqAt
  rw [offset_pat,show t+(a-2*p) = t+a-2*p by omega]
lemma offset_least : LeastCu (offset x t) a p ↔ LeastCu x (t+a) p := by
  simp only [LeastCu,offset_cube]
lemma MinCyc.firstMismatch {Q : ℤ} (h : MinCyc x Q)
    (dp : 0< d) (lt : d< Q) (t : ℤ) :
    ∃ j : ℤ, 0≤ j ∧ x (t+j) ≠ x (t+j+d) ∧ Pat x t (t+j+d) d := by
  classical
  have ex : ∃ n : ℕ, x (t+n) ≠ x (t+n+d) := by
    by_contra! all
    apply h.2.2 d dp lt
    apply h.2.1.allShift (a:=t) h.1
    intro i lo _
    have e := all (i-t).toNat
    rwa [show t+((i-t).toNat:ℤ) = i by omega] at e
  refine ⟨Nat.find ex,by omega,Nat.find_spec ex,?_⟩
  intro i lo hi
  have n : ¬ (x (t+(i-t).toNat) ≠ x (t+(i-t).toNat+d)) :=
    Nat.find_min ex (by omega)
  rw [show t+((i-t).toNat:ℤ) = i by omega] at n
  exact not_not.mp n
end OMA.CurlingProof

namespace OMA.CurlingProof
section Rules
variable {x y z : Line} {t i j a b c d e k l s h r p q B M Q : ℤ}
def Tail (x y : Line) (i j h : ℤ) : Prop :=
  ∀ u, -h ≤ u → u < 0 → x (i+u) = y (j+u)
lemma Tail.flip (u : Tail x y i j h) : Tail y x j i h :=
  fun v lo hi => (u v lo hi).symm
lemma Tail.sub (u : Tail x y i j h) (le : l ≤ h) : Tail x y i j l :=
  fun v lo hi => u v (by omega) hi
lemma Tail.trans (u : Tail x y i j h) (v : Tail y z j k h) : Tail x z i k h :=
  fun n lo hi => (u n lo hi).trans (v n lo hi)
lemma Tail.refl (x : Line) (i h : ℤ) : Tail x x i i h := fun _ _ _ => rfl
lemma Same.tail (u : Same x y a b) (lo : a+h ≤ i) (hi : i ≤ b) :
    Tail x y i i h := fun v l r' => u _ (by omega) (by omega)
lemma Pat.tail (u : Pat x a b p) (lo : a+h ≤ i) (hi : i+p ≤ b) :
    Tail x x i (i+p) h := by
  intro v l r'
  rw [show i+p+v = i+v+p by omega]
  exact u _ (by omega) (by omega)
lemma Tail.pat (u : Tail x y i j h) (pos : 0 < p)
    (w : Pat x (i-l) i p) (le : l ≤ h) : Pat y (j-l) j p := by
  intro v lo hi
  have left := u (v-j) (by omega) (by omega)
  have right := u (v-j+p) (by omega) (by omega)
  rw [show j+(v-j) = v by omega] at left
  rw [show j+(v-j+p) = v+p by omega, ← add_assoc] at right
  rw [← left,← right]
  exact w _ (by omega) (by omega)
lemma Tail.cube (u : Tail x y i j h) (w : CuAt x i p) (le : 3*p ≤ h) :
    CuAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma Tail.sq (u : Tail x y i j h) (w : SqAt x i p) (le : 2*p ≤ h) :
    SqAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma SqAt.tail (w : SqAt x t p) : Tail x x (t-p) t p := by
  have u := w.2.tail (i:=t-p) (h:=p) (by omega) (by omega)
  rwa [show t-p+p = t by omega] at u
def Power (x : Line) (t r p : ℤ) : Prop := 0 < p ∧ Pat x (t-r*p) t p
lemma Power.cube (w : Power x t r p) (hr : 3 ≤ r) : CuAt x t p := by
  have e := mul_le_mul_of_nonneg_right hr w.1.le
  exact ⟨w.1,w.2.sub (by omega) le_rfl⟩
structure LocalRule (x : Line) (t B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
  lower : ∀ r p, 4 ≤ r → r*p ≤ B → Power x t r p → r ≤ x t
lemma LocalRule.copy (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (high : 4 ≤ x i) : x i ≤ y j := by
  obtain ⟨p,w,le⟩ := u.high high
  exact v.lower _ _ high le ⟨w.1,tail.pat w.1 w.2 le⟩
lemma LocalRule.mismatch (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (ne : x i ≠ y j) :
    (x i = 3 ∧ y j = 2) ∨ (x i = 2 ∧ y j = 3) := by
  have lo := u.bounds.1
  have hi := v.bounds.1
  have a := u.copy v tail
  have b' := v.copy u tail.flip
  omega
structure Rule (x : Line) (t Q B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  force : ∀ r p, 3 ≤ r → p < Q → Power x t r p → r ≤ x t
  mark : x t = 3 → ∃ p, p < Q ∧ CuAt x t p
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
def Window (x : Line) (i B M : ℤ) : Prop :=
  ∀ z : ℤ, 2 ≤ z → z ≤ M → ∃ j, i-B ≤ j ∧ j < i ∧ x j = z
structure Circle (x : Line) (Q B M : ℤ) : Prop where
  prim : MinCyc x Q
  bp : 0 < B
  bq : B < Q
  top : 2 ≤ M
  law : ∀ i, Rule x i Q B M
  windows : ∀ i, Window x i B M
lemma Rule.small (u : Rule x i Q B M) (bq : B < Q) : LocalRule x i B M := by
  refine ⟨u.bounds,u.high,?_⟩
  intro r p hr le w
  have pos := w.1
  have := mul_le_mul_of_nonneg_right hr pos.le
  exact u.force r p (by omega) (by omega) w
lemma Circle.localRule (g : Circle x Q B M) (i : ℤ) : LocalRule x i B M :=
  (g.law i).small g.bq
lemma Circle.force (g : Circle x Q B M) (lt : p < Q) (w : CuAt x i p) : 3 ≤ x i :=
  (g.law i).force 3 p le_rfl lt w
lemma Circle.ban (g : Circle x Q B M) (lt : p < Q) (low : x i = 2)
    (w : CuAt x i p) : False := by have := g.force lt w; omega
lemma Circle.two (g : Circle x Q B M) (a : ℤ) :
    ∃ i, a ≤ i ∧ i < a+B ∧ x i = 2 := by
  obtain ⟨i,lo,hi,e⟩ := g.windows (a+B) 2 le_rfl g.top
  exact ⟨i,by omega,hi,e⟩
lemma Circle.gap (g : Circle x Q B M) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) : b-a ≤ 3*p+B := by
  obtain ⟨i,lo,hi,two⟩ := g.two (a+3*p)
  by_contra! bad
  exact g.ban lt two ⟨pos,w.sub (by omega) (by omega)⟩
lemma leastCube (w : CuAt x i p) : ∃ r, r ≤ p ∧ LeastCu x i r := by
  classical
  have e : ∃ n : ℕ, CuAt x i n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : CuAt x i r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
lemma Circle.least (g : Circle x Q B M) (three : x i = 3) :
    ∃ p, p < Q ∧ LeastCu x i p := by
  obtain ⟨p,lt,w⟩ := (g.law i).mark three
  obtain ⟨r,le,v⟩ := leastCube w
  exact ⟨r,by omega,v⟩
lemma Circle.cubeSmall (g : Circle x Q B M) (lt : p < Q) (w : CuAt x t p) :
    2*p < Q := by
  by_contra! bad
  exact g.prim.forbid w.1 lt w.2 (by omega)
lemma MinCyc.fit (pr : MinCyc y p) (_pos : 3 ≤ r) (lt : d < p)
    (w : Power y i r d) : r*d < 2*p := by
  by_contra! bad
  exact pr.forbid w.1 lt w.2 (by omega)
lemma Cyc.shiftTail (per : Cyc x p) (i h : ℤ) : Tail x x i (i+p) h := by
  intro u _ _
  rw [show i+p+u = i+u+p by omega]
  exact per _
lemma Cyc.stepRule (per : Cyc x p) (i : ℤ) :
    Rule x i Q B M ↔ Rule x (i+p) Q B M := by
  have step (j k : ℤ) (eq : x j = x k) (u : ∀ h, Tail x x j k h)
      (v : ∀ h, Tail x x k j h) (w : Rule x j Q B M) : Rule x k Q B M := by
    refine ⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩
    · intro r d hr lt pow
      rw [← eq]
      exact w.force _ _ hr lt ⟨pow.1,(v (r*d)).pat pow.1 pow.2 le_rfl⟩
    · intro e
      obtain ⟨d,lt,cu⟩ := w.mark (eq.trans e)
      exact ⟨d,lt,(u (3*d)).cube cu le_rfl⟩
    · rw [← eq]
      intro hi
      obtain ⟨d,pow,le⟩ := w.high hi
      exact ⟨d,⟨pow.1,(u B).pat pow.1 pow.2 le⟩,le⟩
  exact ⟨step i _ (per i) (per.shiftTail i) (fun h => (per.shiftTail i h).flip),
    step _ i (per i).symm (fun h => (per.shiftTail i h).flip) (per.shiftTail i)⟩
lemma Cyc.stepWindow (per : Cyc x p) (i : ℤ) :
    Window x i B M ↔ Window x (i+p) B M := by
  constructor
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j+p,by omega,by omega,(per j).symm.trans e⟩
  · intro w z lo hi
    obtain ⟨j,l,u,e⟩ := w z lo hi
    exact ⟨j-p,by omega,by omega,(per.back j).symm.trans e⟩
structure LastTurn (x : Line) (i p B M : ℤ) : Prop where
  bounds : 2 ≤ x i ∧ x i ≤ M
  force : ∀ r d, 3 ≤ r → d < p → r*d ≤ 2*p → Power x i r d → r ≤ x i
  mark : x i = 3 → ∃ d, d < p ∧ CuAt x i d
  high : 4 ≤ x i → ∃ d, Power x i (x i) d ∧ x i*d ≤ B
  win : Window x i B M
lemma LastTurn.move (w : LastTurn x i p B M) (bp : B < p) (pr : MinCyc y p)
    (eq : x i = y i) (tail : Tail x y i i (2*p)) :
    Rule y i p B M ∧ Window y i B M := by
  have pos := pr.1
  refine ⟨⟨by rw [← eq]; exact w.bounds,?_,?_,?_⟩,?_⟩
  · intro r d hr lt pow
    have fit := pr.fit hr lt pow
    rw [← eq]
    exact w.force r d hr lt fit.le ⟨pow.1,tail.flip.pat pow.1 pow.2 fit.le⟩
  · intro three
    obtain ⟨d,lt,cu⟩ := w.mark (eq.trans three)
    have fit : 2*d < p := by
      by_contra! bad
      apply pr.forbid cu.1 lt (a:=i-min (3*d) (2*p)) (b:=i)
      · exact tail.pat cu.1 (cu.2.sub (by omega) le_rfl) (by omega)
      · omega
    exact ⟨d,lt,tail.cube cu (by omega)⟩
  · rw [← eq]
    intro hi
    obtain ⟨d,pow,le⟩ := w.high hi
    exact ⟨d,⟨pow.1,tail.pat pow.1 pow.2 (by omega)⟩,le⟩
  · intro z lo hi
    obtain ⟨j,l,u,e⟩ := w.win z lo hi
    have a' := tail (j-i) (by omega) (by omega)
    rw [show i+(j-i) = j by omega] at a'
    exact ⟨j,l,u,a'.symm.trans e⟩
lemma makeCircle (bp : 0 < B) (big : B < p) (top : 2 ≤ M) (pr : MinCyc y p)
    (matchY : Same x y (t-3*p) t)
    (test : ∀ i, t-p ≤ i → i < t → LastTurn x i p B M) :
    Circle y p B M := by
  have all (i : ℤ) (lo : t-p ≤ i) (hi : i < t-p+p) :
      Rule y i p B M ∧ Window y i B M :=
    (test i lo (by omega)).move big pr (matchY i (by omega) (by omega))
      (matchY.tail (by omega) (by omega))
  exact ⟨pr,bp,big,top,
    spread (a:=t-p) pr.1 pr.2.1.stepRule (fun i l u => (all i l u).1),
    spread (a:=t-p) pr.1 pr.2.1.stepWindow (fun i l u => (all i l u).2)⟩
end Rules
end OMA.CurlingProof

namespace OMA.CurlingProof
section Runs
variable {x y : Line} {Q B M a b i j t K p q r d h u : ℤ}
structure Run (x : Line) (a K p : ℤ) : Prop where
  pos : 0 < p
  pat : Pat x a K p
  left : x (a-1) ≠ x (a-1+p)
  right : x (K-p) ≠ x K
lemma MinCyc.maximal (pr : MinCyc x Q) (pos : 0 < p) (lt : p < Q)
    (w : Pat x a b p) (_len : a+p ≤ b) :
    ∃ l K, l ≤ a ∧ b ≤ K ∧ Run x l K p := by
  classical
  obtain ⟨j,jp,ne,pat⟩ := pr.firstMismatch pos lt (b-p)
  have ex : ∃ n : ℕ, x (a-1-n) ≠ x (a-1-n+p) := by
    by_contra! all
    apply pr.2.2 p pos lt
    refine pr.2.1.allShift (a:=a-Q) pr.1 ?_
    intro i lo hi
    have e := all (a-1-i).toNat
    rwa [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
  let l := a-(Nat.find ex : ℤ)
  let K := b-p+j+p
  have el : l-1 = a-1-Nat.find ex := by dsimp [l]; omega
  refine ⟨l,K,by dsimp [l]; omega,by dsimp [K]; omega,pos,?_,?_,?_⟩
  · intro i lo hi
    by_cases left : i < a
    · have e : ¬ x (a-1-(a-1-i).toNat) ≠ x (a-1-(a-1-i).toNat+p) :=
        Nat.find_min ex (by dsimp [l] at lo; omega)
      rw [show a-1-((a-1-i).toNat:ℤ) = i by omega] at e
      exact not_not.mp e
    by_cases early : i+p < b
    · exact w i (by omega) early
    exact pat i (by omega) hi
  · rw [el]
    exact Nat.find_spec ex
  · rw [show K-p = b-p+j by dsimp [K]; omega]
    exact ne
lemma Run.noEarlier (run : Run x a K p) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (cu : CuAt x i p) : False :=
  run.left (cu.2 _ (by omega) (by have := run.pos; omega))
lemma CuAt.earlier (w : CuAt x i p) (v : CuAt x i q) (lt : q < p) :
    ∃ d, d < p ∧ CuAt x (i-p) d := by
  have qp := v.1
  by_cases sm : 3*q ≤ 2*p
  · exact ⟨q,lt,w.2.tail (i:=i-p) (h:=3*q) (by omega) (by omega) |>.flip.cube
      (by rw [show i-p+p = i by omega]; exact v) le_rfl⟩
  refine ⟨p-q,by omega,by omega,?_⟩
  intro j lo hi
  rw [w.2 j (by omega) (by omega),show j+p = j+(p-q)+q by omega]
  exact (v.2 _ (by omega) (by omega)).symm
structure Departure (x : Line) (a K p B : ℤ) : Prop extends Run x a K p where
  length : a+3*p ≤ K
  bound : K ≤ a+3*p+B
  two : x (K-p) = 2
  three : x K = 3
  least : LeastCu x K p
  excess : ∀ i, a+3*p ≤ i → i < K → x i ≠ 2
lemma Circle.departure (g : Circle x Q B M) (run : Run x a K p)
    (big : B ≤ p) (lt : p < Q) (len : a+3*p ≤ K) :
    Departure x a K p B := by
  have pos := run.pos
  have cube : CuAt x K p := ⟨pos,run.pat.sub (by omega) le_rfl⟩
  have high := g.force lt cube
  have tail := run.pat.tail (i:=K-p) (h:=B) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  have mm := (g.localRule _).mismatch (g.localRule _) tail run.right
  have two : x (K-p) = 2 := by omega
  have bound := g.gap pos lt run.pat
  refine ⟨run,len,by omega,two,by omega,⟨cube,?_⟩,?_⟩
  · intro q qp v
    obtain ⟨d,dp,w⟩ := cube.earlier v qp
    exact g.ban (by omega) two w
  · intro i lo hi low
    exact g.ban lt low ⟨pos,run.pat.sub (by omega) (by omega)⟩
lemma Circle.enclose (g : Circle x Q B M) (cu : CuAt x t p)
    (big : B ≤ p) (lt : p < Q) :
    ∃ a K, a ≤ t-3*p ∧ t ≤ K ∧ Departure x a K p B := by
  have pos := cu.1
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal pos lt cu.2 (by omega)
  exact ⟨a,K,lo,hi,g.departure run big lt (by omega)⟩
lemma Departure.root (w : Departure x a K p B) :
    ∃ y, MinCyc y p ∧ Same x y a K := by
  obtain ⟨y,per,same⟩ := w.pat.extend w.pos
  refine ⟨y,⟨w.pos,per,?_⟩,same⟩
  intro q pos lt cyc
  have := w.length
  exact w.least.2 q lt ⟨pos,(same.flip.sub (by omega) le_rfl).move pos (cyc.onSeg _ _)⟩
lemma Departure.start (w : Departure x a K p B) : x (K-3*p) = 2 := by
  have pos := w.pos
  have len := w.length
  rw [w.pat _ (by omega) (by omega),w.pat (K-3*p+p) (by omega) (by omega),
    show K-3*p+p+p = K-p by omega,w.two]
/-- The ratio only requires a cube starting with 2 and the prohibition
of a proper cube just before 2. No bound on gaps is involved. -/
lemma CuAt.ratio (w : CuAt x K p) (start : x (K-3*p) = 2)
    (pr : MinCyc x Q) (lt : p < Q)
    (ban : ∀ i d, d < Q → x i = 2 → ¬ CuAt x i d) :
    5*p < 2*Q := by
  have pos := w.1
  have small : 2*p < Q := by
    by_contra! bad
    exact pr.forbid pos lt w.2 (by omega)
  let d := Q-2*p
  let u := K-3*p
  have eq : u = K-3*p := rfl
  have ed : d = Q-2*p := rfl
  by_contra! bad
  have copy (i : ℤ) (lo : u-d ≤ i) (hi : i+d < u+p) : x i = x (i+d) := by
    rw [pr.2.1 i,w.2 (i+d) (by omega) (by omega),
      w.2 (i+d+p) (by omega) (by omega),show i+d+p+p = i+Q by omega]
  have low : x (u+2*d) = 2 := by
    by_cases e : 2*d = p
    · rw [show u+2*d = u+p by omega,← w.2 u (by omega) (by omega)]
      exact start
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact start
  apply ban _ d (by omega) low
  exact ⟨by omega,fun i lo hi => copy _ (by omega) (by omega)⟩
lemma Departure.ratio (w : Departure x a K p B) (g : Circle x Q B M) (lt : p < Q) :
    5*p < 2*Q :=
  w.least.1.ratio w.start g.prim lt fun _ _ => g.ban
lemma Circle.ratio (g : Circle x Q B M) (big : B ≤ p) (lt : p < Q)
    (cu : CuAt x t p) : 5*p < 2*Q := by
  obtain ⟨_,_,_,_,w⟩ := g.enclose cu big lt
  exact w.ratio g lt
lemma Departure.growth (w : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (lo : a+2*p ≤ i) (hi : i < a+3*p)
    (gt : p < r) (cu : CuAt x i r) :
    3*p-B ≤ 2*r ∧ (2*r < 3*p → i < K-p) := by
  have len := w.length
  have bound := w.bound
  have pos := w.pos
  let d := r-p
  let u := K-3*p
  have ed : d = r-p := rfl
  have eu : u = K-3*p := rfl
  suffices fail : 2*d < p → u+p+2*d < i → False by
    constructor
    · by_contra! bad
      exact fail (by omega) (by omega)
    · intro low
      by_contra! bad
      exact fail (by omega) (by omega)
  intro small early
  have copy (j : ℤ) (l : u-d ≤ j) (h : j ≤ u+d) : x j = x (j+d) := by
    rw [cu.2 j (by omega) (by omega),show j+r = j+d+p by omega,
      ← w.pat (j+d) (by omega) (by omega)]
  have low : x (u+2*d) = 2 := by
    rw [show u+2*d = u+d+d by omega,← copy (u+d) (by omega) (by omega),
      ← copy u (by omega) (by omega)]
    exact w.start
  exact g.ban (p:=d) (by omega) low ⟨by omega,fun j l h => copy j (by omega) (by omega)⟩
structure Lift (x : Line) (a K p i r Q B : ℤ) : Prop where
  lo : a+2*p ≤ i
  hi : i < a+3*p
  gt : p < r
  lt : r < Q
  mark : x i = 3
  cube : LeastCu x i r
  grow : 3*p-B ≤ 2*r
  early : 2*r < 3*p → i < K-p
  margin : i < a+2*r
lemma Departure.lift (w : Departure x a K p B) (g : Circle x Q B M)
    (big : B < p) (lt : p < Q) (pr : MinCyc y p) (same : Same x y a K) :
    Circle y p B M ∨ ∃ i r, Lift x a K p i r Q B := by
  have pos := w.pos
  have len := w.length
  by_cases grow : ∃ i r, Lift x a K p i r Q B
  · exact Or.inr grow
  left
  apply makeCircle (x:=x) (t:=a+3*p) g.bp big g.top pr (same.sub (by omega) len)
  intro i lo hi
  have early : a+2*p ≤ i := by omega
  have law := g.law i
  refine ⟨law.bounds,fun r d hr dp _ pow => law.force r d hr (by omega) pow,
    ?_,law.high,g.windows i⟩
  intro hit
  obtain ⟨r,rq,cu⟩ := g.least hit
  by_cases small : r < p
  · exact ⟨r,small,cu.1⟩
  have gt : p < r := by
    by_contra! le
    have : r = p := by omega
    subst r
    exact w.toRun.noEarlier early hi cu.1
  have growth := w.growth g lt early hi gt cu.1
  have margin : i < a+2*r := by
    by_contra! bad
    exact cu.forbid pos gt (w.pat.sub le_rfl (show i ≤ K by omega))
      (by omega) le_rfl (by omega)
  exact False.elim (grow ⟨i,r,early,hi,gt,rq,hit,cu,growth.1,growth.2,margin⟩)
end Runs
end OMA.CurlingProof

namespace OMA.CurlingProof
section Caps
variable {x y : Line} {Q P B M t a b c i j k K p q r h d : ℤ}
structure Cap (x : Line) (Q P : ℤ) : Prop where
  hit : ∃ i, x i = 3 ∧ P < Q ∧ LeastCu x i P
  upper : ∀ i p, x i = 3 → p < Q → LeastCu x i p → p ≤ P
lemma Circle.cap (g : Circle x Q B M) (top : 3 ≤ M) : ∃ P, Cap x Q P := by
  classical
  let Test := fun p => ∃ i, x i = 3 ∧ p < Q ∧ LeastCu x i p
  have ex : ∃ n : ℕ, Test (Q-n) := by
    obtain ⟨i,_,_,e⟩ := g.windows 0 3 (by omega) top
    obtain ⟨p,lt,cu⟩ := g.least e
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  refine ⟨_,Nat.find_spec ex,?_⟩
  intro i p e lt cu
  have test : Test (Q-(Q-p).toNat) := by
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨i,e,lt,cu⟩
  have := Nat.find_min' ex test
  omega
lemma Cap.ratio (cap : Cap x Q P) (g : Circle x Q B M) (big : B ≤ P) :
    5*P < 2*Q := by
  obtain ⟨_,_,lt,cu⟩ := cap.hit
  exact g.ratio big lt cu.1
lemma Departure.below (w : Departure x a K p B) (cap : Cap x Q P) (lt : p < Q) :
    p ≤ P := cap.upper _ _ w.three lt w.least
lemma Cap.root (cap : Cap x Q P) (g : Circle x Q B M) (big : B < P) :
    ∃ a K y, Departure x a K P B ∧ Circle y P B M ∧ Same x y a K := by
  obtain ⟨t,_,lt,cu⟩ := cap.hit
  obtain ⟨a,K,_,_,run⟩ := g.enclose cu.1 big.le lt
  obtain ⟨y,pr,same⟩ := run.root
  rcases run.lift g big lt pr same with good|⟨i,r,w⟩
  · exact ⟨a,K,y,run,good,same⟩
  · exact False.elim ((not_le_of_gt w.gt) (cap.upper _ _ w.mark w.lt w.cube))
lemma Cyc.translate (per : Cyc x Q) (i j : ℤ) (rel : Q ∣ j-i) :
    x i = x j := by
  obtain ⟨k,hk⟩ := rel
  suffices aux : ∀ n : ℕ, ∀ a, x a = x (a+Q*n) by
    by_cases pos : 0 ≤ k
    · have h := aux k.toNat i
      rw [Int.toNat_of_nonneg pos,← hk,show i+(j-i) = j by omega] at h
      exact h
    · have h := aux (-k).toNat j
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k),mul_neg,← hk,show j+ -(j-i) = i by omega] at h
      exact h.symm
  intro n a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,mul_add,mul_one,← add_assoc,← per _,← ih]
lemma Cyc.matchCut (per : Cyc x Q) (rel : Q ∣ j-i) (h : ℤ) : Tail x x i j h := by
  intro u _ _
  apply per.translate
  rwa [show j+u-(i+u) = j-i by omega]
lemma Cyc.moveLeast (per : Cyc x Q) (rel : Q ∣ j-i) (cu : LeastCu x i p) :
    LeastCu x j p := by
  refine ⟨(per.matchCut rel (3*p)).cube cu.1 le_rfl,?_⟩
  intro r rp w
  exact cu.2 _ rp ((per.matchCut rel (3*r)).flip.cube w le_rfl)
lemma Circle.shortMark (g : Circle x Q B M) (big : 5*B < 2*Q) (hit : x i = 3) :
    ∃ p, 5*p < 2*Q ∧ CuAt x i p := by
  obtain ⟨p,lt,cu⟩ := g.least hit
  by_cases le : B ≤ p
  · exact ⟨p,g.ratio le lt cu.1,cu.1⟩
  exact ⟨p,by omega,cu.1⟩
lemma Departure.space (w : Departure x a K p B) (good : Circle y p B M)
    (same : Same x y a K) (big : 5*B < 2*p)
    (hit : x i = 3) (cu : LeastCu x i r) (large : 2*p ≤ 5*r) (early : i < K) :
    9*p < 5*(K-i) := by
  have len := w.length
  have pos := w.pos
  by_contra! bad
  obtain ⟨d,small,sub⟩ := good.shortMark big ((same i (by omega) early).symm.trans hit)
  exact cu.2 d (by omega) ((same.flip.tail (h:=3*d) (by omega) early.le).cube sub le_rfl)
lemma Departure.apart {l v : ℤ} {z : Line}
    (g : Circle x Q B M) (w : Departure x a K p B) (v' : Departure x l v r B)
    (good : Circle y p B M) (same : Same x y a K)
    (good' : Circle z r B M) (same' : Same x z l v)
    (big : 5*B < 2*p) (pr : p < r) (near : r < 2*p) :
    9*(r+p) < 5*Q := by
  have qp := g.prim.1
  have pos := w.pos
  let h := (K-v)%Q
  have hn : 0 ≤ h := Int.emod_nonneg _ qp.ne'
  have hq : h < Q := Int.emod_lt_of_pos _ qp
  have rel : Q ∣ (K-h)-v := by
    rw [show K-h-v = K-v-h by omega]
    exact Int.dvd_self_sub_emod
  have hit := (g.prim.2.1.translate _ _ rel).symm.trans v'.three
  have cu := g.prim.2.1.moveLeast rel v'.least
  have ne : K-h ≠ K := by
    intro e
    rw [e] at cu
    exact cu.2 p pr w.least.1
  have b₁ := w.space good same big hit cu (by omega) (by omega)
  have rel' : Q ∣ (v+h-Q)-K := by
    rw [show v+h-Q-K= -((K-h)-v)-Q by omega]
    obtain ⟨m,hm⟩ := rel
    refine ⟨-m-1,?_⟩
    rw [mul_sub,mul_neg,mul_one,← hm]
  have hit' := (g.prim.2.1.translate _ _ rel').symm.trans w.three
  have cu' := g.prim.2.1.moveLeast rel' w.least
  have b₂ := v'.space good' same' (by omega) hit' cu' (by omega) (by omega)
  omega
lemma Circle.diverge (g : Circle x Q B M) (tail : Tail x x i j h)
    (big : B ≤ h) (ne : x i ≠ x j) :
    ∃ t p, ((t = i ∧ x j = 2) ∨ (t = j ∧ x i = 2)) ∧ x t = 3 ∧
      p < Q ∧ LeastCu x t p ∧ h < 3*p := by
  rcases (g.localRule i).mismatch (g.localRule j) (tail.sub big) ne with
    ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨p,lt,cu⟩ := g.least u
    exact ⟨i,p,Or.inl ⟨rfl,v⟩,u,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt v (tail.cube cu.1 fit))⟩
  · obtain ⟨p,lt,cu⟩ := g.least v
    exact ⟨j,p,Or.inr ⟨rfl,u⟩,v,lt,cu,lt_of_not_ge
      (fun fit => g.ban lt u (tail.flip.cube cu.1 fit))⟩

/-- At least one copy of the shared past lies inside the least cube
responsible for the first future disagreement. Keep its alignment. -/
theorem Cap.enclosing (c : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (pos : 0 < d) (lt : d < Q) (past : Tail x x i (i+d) h) :
    ∃ t p j, p ≤ P ∧ p < Q ∧ LeastCu x t p ∧ t-3*p < j-h ∧ j ≤ t ∧
      Tail x x i j h ∧ (j = i ∨ j = i+d) ∧ Pat x (j-h) t d := by
  obtain ⟨k,lo,ne,run⟩ := g.prim.firstMismatch pos lt i
  have eq : Tail x x (i+k) (i+k+d) (h+k) := by
    intro u l r
    rw [show i+k+d+u = i+k+u+d by omega]
    rcases lt_or_ge (k+u) 0 with neg|nn
    · simpa only [add_assoc,add_left_comm,add_comm] using past (k+u) (by omega) neg
    exact run _ (by omega) (by omega)
  obtain ⟨t,p,side,mark,small,cu,size⟩ := g.diverge eq (by omega) ne
  have block : Pat x (i-h) (i+k+d) d := by
    intro u l r
    have e := eq (u-(i+k)) (by omega) (by omega)
    rwa [show i+k+(u-(i+k)) = u by omega, show i+k+d+(u-(i+k)) = u+d by omega] at e
  refine ⟨t,p,t-k,c.upper _ _ mark small cu,small,cu,?_⟩
  rcases side with ⟨e,_⟩|⟨e,_⟩
  · rw [show t-k = i by omega]
    exact ⟨by omega,by omega,Tail.refl _ _ _,Or.inl rfl,block.sub le_rfl (by omega)⟩
  rw [show t-k = i+d by omega]
  exact ⟨by omega,by omega,past,Or.inr rfl,block.sub (by omega) (by omega)⟩

/-- A shared past is periodic at the scale of the first future
disagreement. The same bound applies to both copies of the past. -/
theorem Cap.memory (c : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (pos : 0 < d) (lt : d < Q) (past : Tail x x i (i+d) h) :
    ∃ p, 0 < p ∧ p ≤ P ∧ h < 3*p ∧ Pat x (i-h) i p := by
  obtain ⟨t,p,j,le,_,cu,l,r,eq,_⟩ := c.enclosing g big pos lt past
  exact ⟨p,cu.1.1,le,by omega,eq.flip.pat cu.1.1
    (cu.1.2.sub (by omega) r) le_rfl⟩

theorem Cap.square (c : Cap x Q P) (g : Circle x Q B M) (big : B ≤ 2*P)
    (pos : 0 < d) (lt : d < Q) (past : Tail x x i (i+d) (2*P)) :
    ∃ p, p ≤ P ∧ SqAt x (i+d) p := by
  obtain ⟨p,pp,le,_,pat⟩ := c.memory g big pos lt past
  exact ⟨p,le,past.sq ⟨pp,pat.sub (by omega) le_rfl⟩ (by omega)⟩

/-- The root of a long shortest square would share its last 2P
letters with the other half, exposing a shorter square. -/
theorem Cap.short (c : Cap x Q P) (g : Circle x Q B M) (big : B ≤ 2*P)
    (lt : q < Q) (sq : Short x i q) : q < 2*P := by
  by_contra! far
  obtain ⟨p,le,hit⟩ := c.square g big sq.1.1 lt
    (sq.1.2.tail (i := i-q) (by omega) (by omega))
  rw [sub_add_cancel] at hit
  exact sq.2 p (by have := g.bp; omega) hit

/-- A square crossing the left boundary would give a nonzero
rotation of the primitive root that fixes the whole root. -/
theorem LeastCu.contains (u : LeastCu x K P) (late : K ≤ i)
    (less : q < 2*P) (sq : SqAt x i q) : K-3*P ≤ i-2*q := by
  by_contra! crosses
  exact u.forbidAbove (by omega) less
    (sq.2.sub (c := K-3*P) (d := K) crosses.le late) (by omega) le_rfl (by omega)

lemma Cap.distinct (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) (pos : 0 < d) (lt : d < Q)
    (pat : Pat x a (a+h+d) d) : False := by
  obtain ⟨p,_,le,more,_⟩ := cap.memory g big pos lt
    (pat.tail (i := a+h) (by omega) le_rfl)
  omega
end Caps
end OMA.CurlingProof
