module

public import Curling.Periods

@[expose] public section

/-!
# From an observed word to a circle

Complete the local square tests across a seam. Tests whose period equals the circumference would be automatic and cannot serve this purpose.

Proof credit: @Qwert-ly.
-/

/- Completing a circle observed for two turns -/

namespace OMA.CurlingProof
namespace CurlingAudit
abbrev Line := ℤ → ℤ
def Shift (x : Line) (p a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = x (i + p)
def MatchOn (x y : Line) (a b : ℤ) : Prop :=
  ∀ i : ℤ, a ≤ i → i < b → x i = y i
structure Root (y : Line) (p : ℤ) : Prop where
  pos : 0 < p
  step : ∀ i, y i = y (i + p)
  prim : ∀ a u, 0 < u → u < p → ¬ Shift y u a (a + p)
def Hole (x : Line) (Q t : ℤ) : Prop :=
  ∀ p, 0 < p → p < Q → ¬ Shift x p (t - 2*p) (t - p)
def Gap (x : Line) (Q B : ℤ) : Prop :=
  ∀ u a b, 0 < u → u < Q → Shift x u a b → b - a ≤ 2*u + B
def Cross (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a + v ≤ b → Shift x v a b →
    ∃ r y, Root y r ∧ r ≤ P ∧ b - a < 3*r ∧ MatchOn x y a b
def Lag (x : Line) (Q t h w : ℤ) : Prop :=
  0 < w ∧ w < Q ∧ h < 2*w ∧ Shift x w (t-h) (t-h+w+1)
def Lags (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q - b → ∃ w, Lag x Q t h w
variable {x y : Line} {P Q B a b c d i j k l m n p q r t u v w z : ℤ}
theorem Shift.atEq (s : Shift x p a b) (hi : a ≤ i) (hi' : i < b)
    (hj : j = i + p) : x i = x j := by
  rw [hj]
  exact s i hi hi'
theorem Shift.restrict (s : Shift x p a b) (h : a ≤ c) (h' : d ≤ b) :
    Shift x p c d := by
  intro i hi hi'
  exact s i (by omega) (by omega)
theorem Root.eq (hy : Root y p) (h : j = i+p) : y i = y j := by
  rw [h]
  exact hy.step i
theorem MatchOn.periodEq (h : MatchOn x y a b) (hy : Root y p)
    (hi : a ≤ i) (hj : j < b) (he : j = i+p) : x i = x j := by
  have pos := hy.pos
  exact (h i hi (by omega)).trans ((hy.eq he).trans (h j (by omega) hj).symm)
theorem Root.noExtra (hy : Root y p) (h₁ : p < u) (h₂ : u < 2*p)
    (s : Shift y u a (a+p)) : False := by
  apply hy.prim a (u-p) (by omega) (by omega)
  intro i hi hi'
  exact (s i hi hi').trans (hy.eq (i := i+(u-p)) (j := i+u) (by omega)).symm
theorem Shift.compare (su : Shift x u a (a+u)) (sv : Shift x v a (a+v))
    (lt : u < v) : Shift x (v-u) (a+u) (a+2*u) := by
  intro i hi hi'
  have h₁ : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
  have h₂ : x (i-u) = x (i+(v-u)) := sv.atEq (by omega) (by omega) (by omega)
  exact h₁.symm.trans h₂
theorem Gap.two (g : Gap x Q B) (su : Shift x u a (a+u))
    (sv : Shift x v a (a+v)) (hu : 0 < u) (lt : u < v) (hv : v < Q) :
    3*u ≤ 2*v+B := by
  have h := g (v-u) (a+u) (a+2*u) (by omega) (by omega) (su.compare sv lt)
  omega
theorem Cross.short (cr : Cross x P Q) (pd : P < d) (dq : d < Q)
    (pp : 0 ≤ P) (s : Shift x d a (a+d+P)) : False := by
  obtain ⟨r, y, hy, rp, len, same⟩ := cr d a (a+d+P) pd dq (by omega) s
  apply hy.noExtra (a := a) (u := d) (by omega) (by omega)
  intro i hi hi'
  exact (same i hi (by omega)).symm.trans
    ((s i hi (by omega)).trans (same (i+d) (by omega) (by omega)))
theorem reduced_one (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-r) a (a+n) := by
  intro i hi hi'
  have h : x (i+(u-r)) = x (i+u) :=
    same.periodEq hy (by omega) (by omega) (by omega)
  exact (su i hi (by omega)).trans h.symm
theorem reduced_two (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (ru : 2*r < u) (n₁ : n ≤ u) (n₂ : n+u ≤ v) :
    Shift x (u-2*r) a (a+n) := by
  intro i hi hi'
  have h := reduced_one su same hy (by have := hy.pos; omega) n₁ n₂
  have h' : x (i+(u-2*r)) = x (i+(u-r)) :=
    same.periodEq hy (by omega) (by have := hy.pos; omega) (by omega)
  exact (h i hi hi').trans h'.symm
theorem four_turns (su : Shift x u a (a+u)) (same : MatchOn x y a (a+v))
    (hy : Root y r) (eq : u = 2*r) (uv : u < v) :
    Shift x r a (a+3*r) := by
  have pos := hy.pos
  intro i hi hi'
  by_cases h : i < a+r
  · exact same.periodEq hy hi (by omega) rfl
  by_cases h' : i < a+2*r
  · have f : x (i-r) = x i := same.periodEq hy (by omega) (by omega) (by omega)
    have e : x (i-r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans e
  · have f : x (i-u) = x i := su.atEq (by omega) (by omega) (by omega)
    have e : x (i-u) = x (i-u+r) :=
      same.periodEq hy (by omega) (by omega) rfl
    have h₃ : x (i-u+r) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact f.symm.trans (e.trans h₃)
theorem root_rectangle (hy : Root y r) (he : 0 < p) (pe : p < r)
    (_hl : 0 < l) (ld : 2*l ≤ r)
    (se : Shift y p a (a+r-l)) (sl : Shift y l (a-l) (a+p)) : False := by
  apply hy.prim (a-l) p he pe
  intro i hi hi'
  by_cases ai : a ≤ i
  · exact se i ai (by omega)
  · have h₁ := sl i hi (by omega)
    have h₂ := se (i+l) (by omega) (by omega)
    have h₃ : y (i+p) = y (i+l+p) := sl.atEq (by omega) (by omega) (by omega)
    exact h₁.trans (h₂.trans h₃.symm)
theorem two_squares (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (su : Shift x u a (a+u)) (sv : Shift x v a (a+v)) (uv : u < v)
    (vq : v < Q) (hy : Root y r) (ru : r < u) (vr : v < 3*r)
    (same : MatchOn x y a (a+v)) : False := by
  have rp := hy.pos
  have num := g.two su sv (by omega) uv vq
  let n := min u (v-u)
  have n₁ : n ≤ u := min_le_left _ _
  have n₂ : n ≤ v-u := min_le_right _ _
  have large : 3*B < n := lt_min (by omega) (by omega)
  have ur : u < 2*r := by
    by_contra! le
    rcases lt_or_eq_of_le le with h|h
    · have s := reduced_two su same hy h n₁ (by omega)
      have := g (u-2*r) a (a+n) (by omega) (by omega) s
      omega
    · have s := four_turns su same hy h.symm uv
      have := g r a (a+3*r) rp (by omega) s
      omega
  have se := reduced_one su same hy ru n₁ (by omega)
  have sep := g (u-r) a (a+n) (by omega) (by omega) se
  have small : v-u < r := by
    by_contra! h
    apply hy.noExtra (a := a) ru ur
    intro i hi hi'
    exact (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) (by omega)))
  let l := r-(v-u)
  have hl : 0 < l := by dsimp [l]; omega
  have ld : 2*l ≤ r := by dsimp [l]; omega
  apply root_rectangle (a := a) (p := u-r) hy (by omega) (by omega) hl ld
  · intro i hi hi'
    have h : i+u < a+v := by dsimp [l] at hi'; omega
    have h₁ := (same i hi (by omega)).symm.trans
      ((su i hi (by omega)).trans (same (i+u) (by omega) h))
    exact h₁.trans (hy.eq (i := i+(u-r)) (j := i+u) (by omega)).symm
  · intro i hi hi'
    dsimp [l] at hi ⊢
    let j := i+(r-(v-u))
    have hj : a ≤ j := by dsimp [j]; omega
    have hj' : j+(v-u) < a+u := by dsimp [j]; omega
    have h₁ : x j = x (j+v) := sv j hj (by omega)
    have h₂ : x (j+(v-u)) = x (j+v) :=
      su.atEq (by omega) hj' (by omega)
    have h₃ : y j = y (j+(v-u)) :=
      (same j hj (by omega)).symm.trans
        ((h₁.trans h₂.symm).trans (same _ (by omega) (by omega)))
    have h₄ : y i = y (j+(v-u)) := hy.eq (by dsimp [j]; omega)
    exact h₄.trans h₃.symm
theorem extend_left (sl : Shift x l (a-l) (a+p)) (se : Shift x p (a-d) a)
    (lp : 0 < l) (pp : 0 < p) : Shift x l (a-d) (a+p) := by
  have step (N : ℕ) : ∀ i : ℤ, a-d ≤ i → i < a+p → a-i ≤ (N : ℤ) →
      x i = x (i+l) := by
    induction N with
    | zero =>
      intro i hi hi' hN
      exact sl i (by omega) hi'
    | succ N ih =>
      intro i hi hi' hN
      by_cases h : a-l ≤ i
      · exact sl i h hi'
      have f := se i hi (by omega)
      have s : x (i+l) = x (i+p+l) := se.atEq (by omega) (by omega) (by omega)
      exact f.trans ((ih (i+p) (by omega) (by omega) (by omega)).trans s.symm)
  intro i hi hi'
  exact step (a-i).toNat i hi hi' (by omega)
theorem switch_up (g : Gap x Q B) (bp : 0 < B) (big : 20*B < u)
    (hy : Root y r) (same : MatchOn x y (a-d) (a+v))
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (ur : u < r) (rv : r < v) (vq : v < Q)
    (small : v < 2*u) (large : 2*(r-u) < d) : False := by
  have num := g.two su (sv.restrict (by omega) (by omega)) (by omega)
    (by omega : u < v) vq
  have se : Shift x (v-r) (a-d) a := by
    intro i hi hi'
    have s : x (i+(v-r)) = x (i+v) :=
      same.periodEq hy (by omega) (by omega) (by omega)
    exact (sv i hi (by omega)).trans s.symm
  have sl : Shift x (r-u) (a-(r-u)) (a+(v-r)) := by
    intro i hi hi'
    have e : x i = x (i+r) := same.periodEq hy (by omega) (by omega) rfl
    have s : x (i+(r-u)) = x (i+r) := su.atEq (by omega) (by omega) (by omega)
    exact e.trans s.symm
  have f := extend_left sl se (by omega) (by omega)
  have h₁ := g (r-u) (a-d) (a+(v-r)) (by omega) (by omega) f
  have h₂ := g (v-r) (a-d) a (by omega) (by omega) se
  omega
theorem switch_unique (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (pd : 0 < d) (ht : t = a+2*P-d) (short : d < P)
    (su : Shift x u a (a+u)) (sv : Shift x v (a-d) (a+v))
    (pv : P < v) (vq : v < Q) (uq : u < Q) (uh : 2*P-d < 2*u) :
    u = v := by
  have sub : Shift x v a (a+v) := sv.restrict (by omega) (by omega)
  rcases lt_trichotomy u v with uv|eq|vu
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr v (a-d) (a+v) pv vq (by omega) sv
    have pos := hy.pos
    have vh : v < 2*P-d := by
      by_contra! le
      apply hole r pos (by omega)
      intro i hi hi'
      exact same.periodEq hy (by omega) (by omega) rfl
    rcases lt_trichotomy r u with ru|ru|ur
    · have h : MatchOn x y a (a+v) :=
        fun i hi hi' => same i (by omega) hi'
      exact (two_squares g bp (by omega) su sub uv vq hy ru (by omega) h).elim
    · exfalso
      apply hole u (by omega) uq
      intro i hi hi'
      by_cases h : a ≤ i
      · exact su i h (by omega)
      · exact same.periodEq hy (by omega) (by omega) (by omega)
    · exact (switch_up g bp (by omega) hy same su sv ur (by omega)
        vq (by omega) (by omega)).elim
  · exact eq
  · obtain ⟨r,y,hy,rp,len,same⟩ :=
      cr u a (a+u) (by omega) uq (by omega) su
    exact (two_squares g bp (by omega) sub su vu uq hy (by omega)
      (by omega) same).elim
theorem big_center (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (hole : Hole x Q t)
    (lags : Lags x P Q t b) : Q-2*P < b := by
  by_contra! le
  obtain ⟨v, vp, vq, vh, s⟩ := lags (2*P) (by omega) (by omega)
  have pv : P < v := by omega
  let a := t-2*P
  have ha : a = t-2*P := rfl
  have all (N : ℕ) (hn : (N : ℤ) < P) :
      Shift x v a (a+v+1+(N : ℤ)) := by
    induction N with
    | zero =>
      exact s.restrict (by omega) (by omega)
    | succ N ih =>
      have prior := ih (by omega)
      let d : ℤ := (N : ℤ)+1
      have hd : d = (N : ℤ)+1 := rfl
      obtain ⟨u, _, uq, uh, su⟩ := lags (2*P-d) (by omega) (by omega)
      have su' : Shift x u (a+d) (a+d+u) := su.restrict (by omega) (by omega)
      have sv' : Shift x v (a+d-d) (a+d+v) :=
        prior.restrict (by omega) (by omega)
      have eq := switch_unique g cr bp big hole (by omega) (by omega)
        (by omega) su' sv' pv vq uq uh
      subst u
      intro i hi hi'
      by_cases h : i < a+d
      · exact prior i hi (by omega)
      · exact su i (by omega) (by omega)
  have result := all (P-1).toNat (by omega)
  exact cr.short (a := a) pv vq (by omega) (result.restrict (by omega) (by omega))
theorem long_at_start (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (kp : 0 < k) (km : 5*k ≤ 2*P)
    (wp : 2*P ≤ w) (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  obtain ⟨r,z,hz,rp,_,same⟩ :=
    cr w (a-k) (a-k+w+1) (by omega) wq (by omega) s
  have rpos := hz.pos
  have lt : r < P := by
    by_contra! le
    exact left (same.periodEq hz (by omega) (by omega) (by omega))
  let T := 2*P-k
  have et : T = 2*P-k := rfl
  by_cases h : r ≤ T-P
  · apply root.prim a r rpos lt
    intro i hi hi'
    have f : x i = x (i+r) := same.periodEq hz (by omega) (by omega) rfl
    exact (run i hi (by omega)).symm.trans
      (f.trans (run (i+r) (by omega) (by omega)))
  · have lag : Shift x (P-r) (a+r) (a+T) := by
      intro i hi hi'
      have f : x (i-r) = x i := same.periodEq hz (by omega) (by omega) (by omega)
      have e : x (i-r) = x (i+(P-r)) :=
        run.periodEq root (by omega) (by omega) (by omega)
      exact f.symm.trans e
    have := g (P-r) (a+r) (a+T) (by omega) (by omega) lag
    omega
theorem middle_at_start (g : Gap x Q B) (bp : 0 < B) (big : 100*B < P)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (pw : P < w) (wp : w < 2*P)
    (wq : w < Q) (s : Shift x w (a-k) (a-k+w+1)) : False := by
  have eq (i : ℤ) (hi : a ≤ i) (hi' : i < a-k+w+1) (fit : i+w < a+3*P) :
      x i = x (i+(w-P)) := by
    have e : x (i+(w-P)) = x (i+w) :=
      run.periodEq root (by omega) fit (by omega)
    exact (s i (by omega) hi').trans e.symm
  by_cases h : k-1 ≤ w-P
  · apply root.prim a (w-P) (by omega) (by omega)
    intro i hi hi'
    exact (run i hi (by omega)).symm.trans
      ((eq i hi (by omega) (by omega)).trans (run (i+(w-P)) (by omega) (by omega)))
  · have lag : Shift x (w-P) a (a-k+w+1) := by
      intro i hi hi'
      exact eq i hi hi' (by omega)
    have := g (w-P) a (a-k+w+1) (by omega) (by omega) lag
    omega
theorem lag_at_start (g : Gap x Q B) (cr : Cross x P Q)
    (bp : 0 < B) (big : 100*B < P) (pq : P < Q) (root : Root y P)
    (run : MatchOn x y a (a+3*P)) (left : x (a-1) ≠ x (a+P-1))
    (kp : 0 < k) (km : 5*k ≤ 2*P) (wp : 0 < w) (wq : w < Q)
    (s : Shift x w (a-k) (a-k+w+1)) : 3*w ≤ 2*P+k+B := by
  have lt : w < P := by
    by_contra! pw
    rcases lt_or_eq_of_le pw with h|h
    · by_cases wlarge : 2*P ≤ w
      · exact long_at_start g cr bp big root run left kp km wlarge wq s
      · exact middle_at_start g bp big root run kp km h (by omega) wq s
    · exact left (s.atEq (by omega) (by omega) (by omega))
  have lag : Shift x (P-w) (a+w) (a-k+2*w+1) := by
    intro i hi hi'
    have f : x (i-w) = x i := s.atEq (by omega) (by omega) (by omega)
    have e : x (i-w) = x (i+(P-w)) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact f.symm.trans e
  have := g (P-w) (a+w) (a-k+2*w+1) (by omega) (by omega) lag
  omega
theorem near_lags (g : Gap x Q B) (big : 100*B < P) (bp : 0 < B)
    (kp : 2 ≤ k) (up : 0 < u) (uq : u < Q) (vp : 0 < v) (vq : v < Q)
    (low₁ : P+k ≤ 2*u) (low₂ : P+k ≤ 2*v)
    (hi₁ : 3*u ≤ 2*P+k+B) (hi₂ : 3*v ≤ 2*P+k+B)
    (s : Shift x u a (a+u)) (s' : Shift x v a (a+v)) : u = v := by
  rcases lt_trichotomy u v with h|h|h
  · have := g.two s s' up h vq
    omega
  · exact h
  · have := g.two s' s vp h uq
    omega
theorem last_switch (g : Gap x Q B) (cr : Cross x P Q) (bp : 0 < B)
    (big : 100*B < P) (ratio : 5*P < 2*Q)
    (root : Root y P) (run : MatchOn x y a (a+3*P))
    (left : x (a-1) ≠ x (a+P-1)) (zp : 0 ≤ z) (zg : z < Q-2*P)
    (lags : Lags x P Q (a+P+z) P) : False := by
  have obtainLag (k : ℤ) (kp : 1 ≤ k) (km : 5*k ≤ 2*P) (kg : z+k ≤ Q-2*P) :
      ∃ w, 0 < w ∧ w < Q ∧ P+z+k < 2*w ∧ 3*w ≤ 2*P+k+B ∧
        Shift x w (a-k) (a-k+w+1) := by
    obtain ⟨w,wp,wq,low,s⟩ := lags (P+z+k) (by omega) (by omega)
    have s' : Shift x w (a-k) (a-k+w+1) := s.restrict (by omega) (by omega)
    exact ⟨w,wp,wq,low,lag_at_start g cr bp big (by omega) root run left kp km wp wq s',s'⟩
  obtain ⟨v,vp,vq,low,hi,sv⟩ := obtainLag 1 (by omega) (by omega) (by omega)
  have extend (N : ℕ) (hm : 5*((N : ℤ)+1) ≤ 2*P)
      (hg : z+((N : ℤ)+1) ≤ Q-2*P) :
      P+z+((N : ℤ)+1) < 2*v ∧
      Shift x v (a-((N : ℤ)+1)) (a-((N : ℤ)+1)+v+1) := by
    induction N with
    | zero =>
      exact ⟨by omega, sv.restrict (by omega) (by omega)⟩
    | succ N ih =>
      obtain ⟨old,prior⟩ := ih (by omega) (by omega)
      let k := (N : ℤ)+2
      have hk : k = (N : ℤ)+2 := rfl
      obtain ⟨u,up,uq,low',hi',su⟩ := obtainLag k (by omega) (by omega) (by omega)
      have s₁ : Shift x u (a-k+1) (a-k+1+u) := su.restrict (by omega) (by omega)
      have s₂ : Shift x v (a-k+1) (a-k+1+v) := prior.restrict (by omega) (by omega)
      have eq := near_lags g big bp (by omega : 2 ≤ k) up uq vp vq
        (by omega) (by omega) hi' (by omega) s₁ s₂
      subst u
      exact ⟨by omega,su.restrict (by omega) (by omega)⟩
  have h := extend (2*v-P-z-1).toNat (by omega) (by omega)
  have := h.1
  omega
structure Center (x : Line) (P Q t b : ℤ) : Prop where
  le : b ≤ P
  apart : P < 2*b → b < P → 9*(P+b) < 5*Q
  atMax : b = P → ∃ a z y, t = a+P+z ∧ 0 ≤ z ∧ z < P ∧ Root y P ∧
    MatchOn x y a (a+3*P) ∧ x (a-1) ≠ x (a+P-1)
theorem exclude_hole (g : Gap x Q B) (cr : Cross x P Q)
    (circle : Root x Q) (bp : 0 < B) (big : 100*B < P) (ratio : 5*P < 2*Q)
    (hole : Hole x Q t) (center : Center x P Q t b) (lags : Lags x P Q t b) :
    False := by
  have high := big_center g cr bp big hole lags
  have eq : b = P := by
    have le := center.le
    by_contra ne
    have := center.apart (by omega) (by omega)
    omega
  obtain ⟨a,z,y,et,zp,zz,root,run,left⟩ := center.atMax eq
  have zg : z < Q-2*P := by
    by_contra! bad
    apply hole (Q-P) (by omega) (by omega)
    intro i hi hi'
    have e : x (i+(Q-P)) = x (i+Q) :=
      run.periodEq root (by omega) (by omega) (by omega)
    exact (circle.step i).trans e.symm
  rw [eq,et] at lags
  exact last_switch g cr bp big ratio root run left zp zg lags
def Discrepancies (x : Line) (P Q : ℤ) : Prop :=
  ∀ v a b, P < v → v < Q → a+v ≤ b → Shift x v a b →
    x b ≠ x (b+v) → ∃ r y, Root y r ∧ r ≤ P ∧ b-a < 3*r ∧ MatchOn x y a b
theorem crossing (g : Gap x Q B) (mismatch : Discrepancies x P Q)
    (pp : 0 < P) : Cross x P Q := by
  intro v a b pv vq len s
  by_contra bad
  have all (N : ℕ) : Shift x v a (b+(N : ℤ)) := by
    induction N with
    | zero => exact s.restrict (by omega) (by omega)
    | succ N ih =>
      intro i hi hi'
      by_cases lt : i < b+(N : ℤ)
      · exact ih i hi lt
      have ei : i = b+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨r,y,hy,rp,num,same⟩ :=
        mismatch v a (b+(N : ℤ)) pv vq (by omega) ih ne
      exact bad ⟨r,y,hy,rp,by omega,fun j hj hj' => same j hj (by omega)⟩
  have := g v a _ (by omega) vq (all (2*v+B+1).toNat)
  omega
def First (w : Line) (t h : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → ¬ Shift w p (t-h-p) (t-p)
def SquareAt (w : Line) (t : ℤ) : Prop :=
  ∃ p : ℤ, 0 < p ∧ Shift w p (t-2*p) (t-p)
def CenterCap (x : Line) (Q t b : ℤ) : Prop :=
  ∀ p : ℤ, 0 < p → p < Q → Shift x p (t-p) t → p ≤ b
variable {W : Line} {h f : ℤ}
theorem First.short (first : First W t h) (pos : 0 < f)
    (s : Shift W f (t-2*f) (t-f)) : f < h := by
  by_contra! ge
  exact first f pos (s.restrict (by omega) (by omega))
theorem from_support (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (known : MatchOn W x (t-Q-m) t)
    (s : Shift W f (t-2*f) (t-f)) (fp : 0 < f) (fq : f < Q) (mp : 0 ≤ m) :
    m < Q-f ∧ Q-f ≤ b := by
  have far : Q+m < 2*f := by
    by_contra! le
    apply hole f fp fq
    intro i hi hi'
    exact (known i (by omega) (by omega)).symm.trans
      ((s i hi hi').trans (known (i+f) (by omega) (by omega)))
  have cen : Shift x (Q-f) (t-(Q-f)-m) t := by
    intro i hi hi'
    have h₁ : W (i-f) = W i := s.atEq (by omega) (by omega) (by omega)
    have h₂ : x (i-f) = x (i+(Q-f)) := circle.eq (by omega)
    exact (known i (by omega) hi').symm.trans
      (h₁.symm.trans ((known (i-f) (by omega) (by omega)).trans h₂))
  constructor
  · by_contra! ge
    exact hole (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))
  · exact cap (Q-f) (by omega) (by omega) (cen.restrict (by omega) (by omega))
theorem cannot_match (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (first : First W t h)
    (bh : b < h) (hq : h ≤ Q-b) (bn : 0 ≤ b) (sq : SquareAt W t)
    (sq' : SquareAt W (t+Q)) (full : MatchOn W x (t-h) (t-h+2*Q)) :
    False := by
  have qp := circle.pos
  obtain ⟨f,fp,s⟩ := sq'
  rcases lt_trichotomy f Q with lt|eq|gt
  · let V : Line := fun i => W (i+Q)
    have known : MatchOn V x (t-Q-h) t := by
      intro i hi hi'
      exact (full (i+Q) (by omega) (by omega)).trans (circle.step i).symm
    have s' : Shift V f (t-2*f) (t-f) := by
      intro i hi hi'
      show W (i+Q) = W (i+f+Q)
      exact s.atEq (by omega) (by omega) (by omega)
    have h₁ := from_support circle hole cap known s' fp lt (by omega)
    omega
  · subst f
    have known : MatchOn W x (t-Q-0) t := by
      intro i hi hi'
      exact (s i (by omega) (by omega)).trans
        ((full (i+Q) (by omega) (by omega)).trans (circle.step i).symm)
    obtain ⟨e,ep,se⟩ := sq
    have low := first.short ep se
    have h₁ := from_support circle hole cap known se ep (by omega) (by omega)
    omega
  · apply first (f-Q) (by omega)
    intro i hi hi'
    have h₁ := s i (by omega) (by omega)
    have h₂ : x (i+(f-Q)) = x (i+f) := circle.eq (by omega)
    exact h₁.trans ((full (i+f) (by omega) (by omega)).trans
      (h₂.symm.trans (full (i+(f-Q)) (by omega) (by omega)).symm))
def FirstMismatch (W x : Line) (Q t h : ℤ) : Prop :=
  ∀ j : ℤ, t ≤ j → j < t-h+2*Q → MatchOn W x (t-h) j → W j ≠ x j →
    ∃ p : ℤ, 0 < p ∧ j-(t-h) < 3*p ∧
      (Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p)))
theorem lag_of_mismatch (hole : Hole x Q t) (first : First W t h)
    (_p0 : 0 < h) (jt : t ≤ j) (jq : j < t-h+2*Q)
    (known : MatchOn W x (t-h) j) (pp : 0 < p) (size : j-(t-h) < 3*p)
    (choice : Shift W p (j-3*p) (j-p) ∨ (p < h ∧ p < Q ∧ Shift x p (j-3*p) (j-p))) :
    Lag x Q t h p := by
  have claim : 2*p < j-(t-h) ∧ Shift x p (t-h) (j-p) := by
    rcases choice with sw|⟨ph,pq,sx⟩
    · constructor
      · by_contra! le
        exact first p pp (sw.restrict (by omega) (by omega))
      · intro i hi hi'
        exact (known i hi (by omega)).symm.trans
          ((sw i (by omega) hi').trans (known (i+p) (by omega) (by omega)))
    · have late : p < j-t := by
        by_contra! le
        exact hole p pp pq (sx.restrict (by omega) (by omega))
      exact ⟨by omega,sx.restrict (by omega) (by omega)⟩
  obtain ⟨long,s⟩ := claim
  have pq : p < Q := by omega
  have hp : h < 2*p := by
    by_contra! le
    exact hole p pp pq (s.restrict (by omega) (by omega))
  exact ⟨pp,pq,hp,s.restrict (by omega) (by omega)⟩
def Observations (x : Line) (P Q t b : ℤ) : Prop :=
  ∀ h, P < h → h ≤ Q-b → ∃ W : Line, First W t h ∧ MatchOn W x (t-h) t ∧
    SquareAt W t ∧ SquareAt W (t+Q) ∧ FirstMismatch W x Q t h
theorem first_lags (circle : Root x Q) (hole : Hole x Q t)
    (cap : CenterCap x Q t b) (bn : 0 ≤ b) (bp : b ≤ P)
    (obs : Observations x P Q t b) : Lags x P Q t b := by
  intro h ph hq
  obtain ⟨W,first,initial,sq,sq',mm⟩ := obs h ph hq
  by_contra bad
  have all (N : ℕ) (bound : t+(N : ℤ) ≤ t-h+2*Q) :
      MatchOn W x (t-h) (t+(N : ℤ)) := by
    induction N with
    | zero =>
      intro i hi hi'
      exact initial i hi (by omega)
    | succ N ih =>
      have prev := ih (by omega)
      intro i hi hi'
      by_cases lt : i < t+(N : ℤ)
      · exact prev i hi lt
      have ei : i = t+(N : ℤ) := by omega
      subst i
      by_contra ne
      obtain ⟨p,pp,size,choice⟩ := mm (t+(N : ℤ)) (by omega) (by omega) prev ne
      exact bad ⟨p,lag_of_mismatch hole first (by omega) (by omega)
        (by omega : t+(N : ℤ) < t-h+2*Q) prev pp size choice⟩
  have full := all (2*Q-h).toNat (by omega)
  exact cannot_match circle hole cap first (by omega) hq bn sq sq'
    (fun i hi hi' => full i hi (by omega))
theorem observed_holeless (circle : Root x Q) (bp : 0 < B) (big : 100*B < P)
    (ratio : 5*P < 2*Q) (gap : Gap x Q B) (mm : Discrepancies x P Q)
    (input : ∀ t, Hole x Q t → ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧
      Center x P Q t b ∧ Observations x P Q t b) :
    ∀ t, ∃ p : ℤ, 0 < p ∧ p < Q ∧ Shift x p (t-2*p) (t-p) := by
  intro t
  by_contra bad
  have hole : Hole x Q t := fun p pp pq s => bad ⟨p,pp,pq,s⟩
  obtain ⟨b,bn,cap,center,obs⟩ := input t hole
  have lags := first_lags circle hole cap bn center.le obs
  exact exclude_hole gap (crossing gap mm (by omega)) circle bp big ratio
    hole center lags
end CurlingAudit
end OMA.CurlingProof

namespace OMA.CurlingProof
section Centers
open CurlingAudit
variable {x y : Line} {a b c d h j i l r p q t u K Q P B M : ℤ}
lemma MinCyc.audit (g : MinCyc x Q) : Root x Q := by
  refine ⟨g.1,g.2.1,?_⟩
  intro a d pos lt shift
  exact g.2.2 d pos lt (g.2.1.allShift g.1 shift)
lemma Circle.auditGap (g : Circle x Q B M) : Gap x Q B := by
  intro d a b pos lt w
  have pat : Pat x a (b+d) d := fun i lo hi => w i lo (by omega)
  have := g.gap pos lt pat
  omega
lemma Cap.discrepancies (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ P) : Discrepancies x P Q := by
  intro v a b pv vq len pat ne
  have tail : Tail x x b (b+v) (b-a) := by
    intro i lo hi
    rw [show b+v+i = b+i+v by omega]
    exact pat _ (by omega) (by omega)
  obtain ⟨t,p,side,hit,lt,cu,size⟩ := g.diverge tail (by omega) ne
  obtain ⟨y,pr,same⟩ := cu.root
  have le := cap.upper _ _ hit lt cu
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨p,y,pr.audit,le,size,same.sub (by omega) le_rfl⟩
  · refine ⟨p,offset y v,?_,le,size,?_⟩
    · refine ⟨pr.1,?_,?_⟩
      · intro i
        change y (v+i) = y (v+(i+p))
        rw [← add_assoc]
        exact pr.2.1 _
      · intro c d pos dp w
        have u : Pat (offset y v) c (c+p+d) d := fun i lo hi => w i lo (by omega)
        exact pr.forbid pos dp (offset_pat.mp u) (by omega)
    · intro i lo hi
      change x i = y (v+i)
      rw [pat i lo hi,add_comm v i]
      exact same _ (by omega) (by omega)
lemma auditNoSq (hole : Hole x Q t) (lt : p < Q) (w : SqAt x t p) : False :=
  hole p w.1 lt (fun i lo hi => w.2 i lo (by omega))
lemma auditFar (hole : Hole x Q t) (lt : p < Q) (w : CuAt x i p) (after : t ≤ i) :
    t+p < i := by
  by_contra! bad
  exact auditNoSq hole lt (w.square (by omega) after)
lemma LeastCu.overlap (cu : LeastCu x t p) (pos : 0 < d) (small : d < 2*p)
    (run : Pat x a b d) (length : a+d+p ≤ t) (stop : t ≤ b) : d = p := by
  have tile : Pat x (t-d-p) t d := run.sub (by omega) stop
  rcases lt_trichotomy d p with lt|eq|gt
  · exact False.elim (cu.forbid pos lt tile (by omega) le_rfl (by omega))
  · exact eq
  · exact False.elim (cu.forbidAbove gt small tile (by omega) le_rfl (by omega))
lemma Run.complete (run : Run x a K p) (g : Circle x Q B M)
    (hole : Hole x Q t) (big : B < p) (_lt : p < Q)
    (lo : a+p ≤ t) (hi : t+p ≤ K) : a+3*p ≤ K := by
  have pos := run.pos
  by_contra! bad
  have tail := run.pat.tail (i:=K-p) (h:=K-p-a) (by omega) (by omega)
  rw [show K-p+p = K by omega] at tail
  obtain ⟨i,r,side,_,rq,cu,size⟩ := g.diverge tail (by omega) run.right
  rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
  · have far := auditFar hole rq cu.1 (by omega)
    have eq := cu.overlap pos (by omega) run.pat (by omega) (by omega)
    omega
  · have far := auditFar hole rq cu.1 (by omega)
    have longer : p < 2*r := by
      by_contra! short
      have sq := cu.1.square (a:=t+p) (by omega) (by omega)
      exact auditNoSq hole rq ((run.pat.tail (i:=t) (h:=p) (by omega)
        (by omega)).flip.sq sq short)
    have eq := cu.overlap pos longer run.pat (by omega) le_rfl
    subst r
    exact run.noEarlier (by omega) bad cu.1
lemma centered_circle (g : Circle x Q B M) (hole : Hole x Q t)
    (big : B < p) (lt : p < Q) (sq : Shift x p (t-p) t) :
    ∃ a K y, Departure x a K p B ∧ Circle y p B M ∧ Same x y a K ∧
      a+p ≤ t ∧ t < a+2*p := by
  have bp := g.bp
  have w : Pat x (t-p) (t+p) p := fun i l u => sq _ l (by omega)
  obtain ⟨a,K,lo,hi,run⟩ := g.prim.maximal (by omega) lt w (by omega)
  have bound : t < a+2*p := by
    by_contra! bad
    exact auditNoSq hole lt ⟨by omega,run.pat.sub (by omega) (by omega)⟩
  have dep := g.departure run big.le lt (run.complete g hole big lt (by omega) hi)
  obtain ⟨y,pr,same⟩ := dep.root
  rcases dep.lift g big lt pr same with good|⟨i,r,h⟩
  · exact ⟨a,K,y,dep,good,same,by omega,bound⟩
  · have gt := h.gt
    have st := h.lo
    have ed := h.hi
    have far := auditFar hole h.lt h.cube.1 (by omega)
    have len := dep.length
    have eq := h.cube.overlap run.pos (by omega) run.pat (by omega) (by omega)
    omega
lemma Cap.center (cap : Cap x Q P) (g : Circle x Q B M) (big : 100*B < P)
    (hole : Hole x Q t) : ∃ b, 0 ≤ b ∧ CenterCap x Q t b ∧ Center x P Q t b := by
  classical
  have bp := g.bp
  by_cases ex : ∃ n : ℕ, B < Q-n ∧ Q-n < Q ∧ Shift x (Q-n) (t-(Q-n)) t
  · let b := Q-(Nat.find ex : ℤ)
    have spec : B < b ∧ b < Q ∧ Shift x b (t-b) t := Nat.find_spec ex
    obtain ⟨bb,bq,sq⟩ := spec
    obtain ⟨a,K,y,dep,good,same,lo,hi⟩ := centered_circle g hole bb bq sq
    have le := dep.below cap bq
    refine ⟨b,by omega,?_,le,?_,?_⟩
    · intro p pos lt w
      by_contra! high
      have test : B < Q-(Q-p).toNat ∧ Q-(Q-p).toNat < Q ∧
          Shift x (Q-(Q-p).toNat) (t-(Q-(Q-p).toNat)) t := by
        rw [show Q-((Q-p).toNat:ℤ) = p by omega]
        exact ⟨by omega,lt,w⟩
      have := Nat.find_min' ex test
      dsimp [b] at high
      omega
    · intro near lt
      obtain ⟨l,v,z,other,good',same'⟩ := cap.root g (by omega)
      exact dep.apart g other good same good' same' (by omega) lt near
    · intro eq
      have len := dep.length
      refine ⟨a,t-a-P,y,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [← eq]
        exact good.prim.audit
      · exact same.sub le_rfl (by omega)
      · rw [show a+P-1 = a-1+b by omega]
        exact dep.left
  · refine ⟨B,bp.le,?_,by omega,by omega,by omega⟩
    intro p pos lt w
    by_contra! high
    apply ex
    refine ⟨(Q-p).toNat,?_⟩
    rw [show Q-((Q-p).toNat:ℤ) = p by omega]
    exact ⟨high,lt,w⟩
end Centers
end OMA.CurlingProof

namespace OMA.CurlingProof
section ObservedWords
open CurlingAudit
variable {w x y z : Line} {Q P B M i j t p r h a b l m n d : ℤ}
structure History (w : Line) (B M : ℤ) : Prop where
  bp : 0 < B
  pad : ∀ i, i < 0 → w i = 0
  law : ∀ i, B ≤ i → LocalRule w i B M
  support : ∀ i, B ≤ i → ∃ d, SqAt w i d
  force : ∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i
  mark : ∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p
def Block (w x : Line) (a b n : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < n → w (a+i) = x (b+i)
def Observed (w x : Line) (Q : ℤ) : Prop :=
  ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q)
def HoleFree (x : Line) (Q : ℤ) : Prop :=
  ∀ i, ∃ p, p < Q ∧ SqAt x i p
lemma Block.rotate (bl : Block w x a b n) (nn : 0 ≤ a) (pr : MinCyc x Q)
    (bound : h+Q ≤ n) (t : ℤ) :
    ∃ u, 0 ≤ u ∧ Block w x u t h := by
  let z := (t-b)%Q
  have zp : 0 ≤ z := Int.emod_nonneg _ pr.1.ne'
  have zq : z < Q := Int.emod_lt_of_pos _ pr.1
  refine ⟨a+z,by omega,?_⟩
  intro i lo hi
  rw [add_assoc,bl _ (by omega) (by omega)]
  apply pr.2.1.translate
  rw [show t+i-(b+(z+i)) = t-b-z by omega]
  exact Int.dvd_self_sub_emod
lemma Observed.factor (obs : Observed w x Q) (pr : MinCyc x Q)
    (small : h ≤ Q) (t : ℤ) : ∃ u, 0 ≤ u ∧ Block w x u t h := by
  obtain ⟨a,b,nn,bl⟩ := obs
  exact bl.rotate nn pr (by omega) t
lemma Block.tail (bl : Block w x a b n) : Tail w x (a+n) (b+n) n := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  exact bl _ (by omega) (by omega)
lemma Block.agree (bl : Block w x a b n) :
    Same (offset w (a-b)) x b (b+n) := by
  intro i lo hi
  change w (a-b+i) = x i
  have e := bl (i-b) (by omega) (by omega)
  rwa [show a+(i-b) = a-b+i by omega,show b+(i-b) = i by omega] at e
lemma History.first (f : History w B M) (g : Circle x Q B M)
    (hp : 0 < h) (occ : ∃ u, 0 ≤ u ∧ Block w x u (t-h) h) :
    ∃ s, 0 ≤ s+(t-h) ∧ First (offset w s) t h ∧ Same (offset w s) x (t-h) t := by
  classical
  have ex : ∃ a : ℕ, Block w x a (t-h) h := by
    obtain ⟨u,nn,bl⟩ := occ
    exact ⟨u.toNat,by rwa [Int.toNat_of_nonneg nn]⟩
  let a := (Nat.find ex : ℤ)
  let s := a-(t-h)
  have eq : s+(t-h) = a := by dsimp [s]; omega
  have nn : 0 ≤ a := by dsimp [a]; omega
  have bl : Block w x a (t-h) h := Nat.find_spec ex
  have same : Same (offset w s) x (t-h) t := bl.agree.sub le_rfl (by omega)
  refine ⟨s,by omega,?_,same⟩
  intro p pp shift
  have earlier : Block w x (a-p) (t-h) h := by
    intro i lo hi
    have e := shift (t-h+i-p) (by omega) (by omega)
    rw [show t-h+i-p+p = t-h+i by omega,same (t-h+i) (by omega) (by omega)] at e
    change w (s+(t-h+i-p)) = _ at e
    rwa [show s+(t-h+i-p) = a-p+i by omega] at e
  have good : 0 ≤ a-p := by
    by_contra! bad
    have e := earlier 0 le_rfl hp
    rw [add_zero,add_zero,f.pad _ bad] at e
    have := (g.law (t-h)).bounds.1
    omega
  have v : Block w x ((a-p).toNat : ℤ) (t-h) h := by rwa [Int.toNat_of_nonneg good]
  have := Nat.find_min' ex v
  dsimp [a] at good
  dsimp [a] at *
  omega
lemma History.offsetLocal (f : History w B M) (hi : B ≤ a+t) :
    LocalRule (offset w a) t B M := by
  have u := f.law _ hi
  refine ⟨u.bounds,?_,?_⟩
  · intro high
    obtain ⟨p,pow,le⟩ := u.high high
    refine ⟨p,⟨pow.1,offset_pat.mpr ?_⟩,le⟩
    rw [show a+(t-offset w a t*p) = a+t-w (a+t)*p by change a+(t-w (a+t)*p) = _; omega]
    exact pow.2
  · intro r p hr le pow
    have v := offset_pat.mp pow.2
    rw [show a+(t-r*p) = a+t-r*p by omega] at v
    exact u.lower r p hr le ⟨pow.1,v⟩
lemma History.offsetSquare (f : History w B M) (hi : B ≤ a+t) :
    SquareAt (offset w a) t := by
  obtain ⟨d,sq⟩ := f.support _ hi
  have u : SqAt (offset w a) t d := offset_square.mpr sq
  exact ⟨d,u.1,fun i lo up => u.2 i lo (by omega)⟩
lemma History.differ (f : History w B M) (g : Circle x Q B M)
    (start : 0 ≤ a+b) (late : B ≤ j-b) (short : j-b < 3*Q)
    (same : Same (offset w a) x b j) (ne : offset w a j ≠ x j) :
    (∃ p, 3*p ≤ a+j ∧ CuAt (offset w a) j p ∧ j-b < 3*p) ∨
      (x j = 3 ∧ ∀ p, CuAt x j p → j-b < 3*p) := by
  have gen : B ≤ a+j := by omega
  have tail := same.tail (i:=j) (h:=j-b) (by omega) le_rfl
  rcases (f.offsetLocal gen).mismatch (g.localRule _) (tail.sub late) ne with
      ⟨hit,low⟩|⟨low,hit⟩
  · obtain ⟨p,fit,cu⟩ := f.mark _ gen hit
    have cube : CuAt (offset w a) j p := offset_cube.mpr cu
    left
    refine ⟨p,fit,cube,?_⟩
    by_contra! bad
    exact g.ban (by omega) low (tail.cube cube bad)
  · right
    refine ⟨hit,?_⟩
    intro p cu
    by_contra! bad
    have forced := f.force _ _ gen (by omega : 3*p ≤ a+j)
      (offset_cube.mp (tail.flip.cube cu bad))
    change w (a+j) = 2 at low
    omega
lemma History.observations (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : B ≤ P)
    (bn : 0 ≤ b) (t : ℤ) : Observations x P Q t b := by
  intro h ph hq
  have pos := g.bp
  have qp := g.prim.1
  obtain ⟨a,nn,first,same⟩ := f.first g (t:=t) (by omega : 0 < h)
    (obs.factor g.prim (by omega) _)
  refine ⟨offset w a,first,same,f.offsetSquare (by omega),
    f.offsetSquare (by omega),?_⟩
  intro j early late known ne
  rcases f.differ g nn (by omega) (by omega) known ne with ⟨p,_,cu,size⟩|⟨hit,no⟩
  · exact ⟨p,cu.1,size,Or.inl (fun i lo hi => cu.2 i lo (by omega))⟩
  · obtain ⟨p,lt,cu⟩ := g.least hit
    have le := cap.upper _ _ hit lt cu
    exact ⟨p,cu.1.1,no _ cu.1,Or.inr ⟨by omega,lt,
      fun i lo hi => cu.1.2 i lo (by omega)⟩⟩
theorem History.holeless (f : History w B M) (obs : Observed w x Q)
    (g : Circle x Q B M) (cap : Cap x Q P) (big : 100*B < P) :
    HoleFree x Q := by
  have bp := g.bp
  have free := observed_holeless g.prim.audit bp big (cap.ratio g (by omega))
    g.auditGap (cap.discrepancies g (by omega)) (by
      intro t hole
      obtain ⟨b,bn,cap',center⟩ := cap.center g big hole
      exact ⟨b,bn,cap',center,f.observations obs g cap (by omega) bn t⟩)
  intro i
  obtain ⟨p,pos,lt,shift⟩ := free i
  exact ⟨p,lt,pos,fun j lo hi => shift j lo (by omega)⟩
end ObservedWords
end OMA.CurlingProof

namespace OMA.CurlingProof
section Promotion
variable {w x y : Line} {Q R B M a b h n p : ℤ}
def Earliest (w x : Line) (a Q : ℤ) : Prop :=
  ∀ v u, 0 ≤ v → v < a → ¬ Block w x v u (2*Q)
lemma Observed.firstSquare (obs : Observed w x Q) :
    ∃ a b, 0 ≤ a ∧ Block w x a b (2*Q) ∧ Earliest w x a Q := by
  classical
  obtain ⟨u,v,nn,bl⟩ := obs
  have ex : ∃ n : ℕ, ∃ j, Block w x n j (2*Q) :=
    ⟨u.toNat,v,by rwa [Int.toNat_of_nonneg nn]⟩
  obtain ⟨b,e⟩ := Nat.find_spec ex
  refine ⟨_,b,by omega,e,?_⟩
  intro i j nn' lt w'
  exact Nat.find_min ex (show i.toNat < Nat.find ex by omega)
    ⟨j,by rwa [Int.toNat_of_nonneg nn']⟩
lemma Earliest.external (first : Earliest w x a Q)
    (pr : MinCyc x Q) (bl : Block w x a b n) (long : 2*Q ≤ n) (short : n < 3*Q)
    (fit : 3*p ≤ a+n) (cu : CuAt (offset w (a-b)) (b+n) p)
    (outside : n < 3*p) : False := by
  have pp := cu.1
  have qp := pr.1
  by_cases le : n ≤ 2*p
  · apply first (a-p) b (by omega) (by omega)
    intro i lo hi
    have eq := cu.2 (b+i-p) (by omega) (by omega)
    rw [show b+i-p+p = b+i by omega] at eq
    change w (a-b+(b+i-p)) = w (a-b+(b+i)) at eq
    rw [show a-b+(b+i-p) = a-p+i by omega,show a-b+(b+i) = a+i by omega] at eq
    exact eq.trans (bl i lo (by omega))
  have pat := bl.agree.move pp (cu.2.sub (by omega) le_rfl)
  have eq : p = Q := by
    rcases lt_trichotomy p Q with small|eq|large
    · exact False.elim (pr.forbid pp small pat (by omega))
    · exact eq
    · exact False.elim (pr.forbidAbove large (by omega) pat (by omega))
  subst p
  apply first (a-1) (b-1) (by omega) (by omega)
  intro i lo hi
  by_cases zero : i = 0
  · subst i
    have e := cu.2 (b-1) (by omega) (by omega)
    change w (a-b+(b-1)) = w (a-b+(b-1+Q)) at e
    rw [show a-b+(b-1) = a-1 by omega,show a-b+(b-1+Q) = a+(Q-1) by omega] at e
    rw [add_zero,add_zero,e,bl _ (by omega) (by omega),
      show b+(Q-1) = b-1+Q by omega,← pr.2.1 _]
  rw [show a-1+i = a+(i-1) by omega,show b-1+i = b+(i-1) by omega]
  exact bl _ (by omega) (by omega)
lemma Earliest.extend (first : Earliest w x a Q) (f : History w B M)
    (g : Circle x Q B M) (nn : 0 ≤ a) (bl : Block w x a b n)
    (long : 2*Q ≤ n) (short : n < 3*Q) : Block w x a b (n+1) := by
  intro i lo hi
  by_cases old : i < n
  · exact bl _ lo old
  have eq : i = n := by omega
  subst i
  by_contra ne
  have bq := g.bq
  have qp := g.prim.1
  have diff : offset w (a-b) (b+n) ≠ x (b+n) := by
    change w (a-b+(b+n)) ≠ _
    rwa [show a-b+(b+n) = a+n by omega]
  rcases f.differ g (by omega : 0 ≤ a-b+b) (by omega) (by omega) bl.agree diff with
      ⟨p,fit,cu,size⟩|⟨hit,forbid⟩
  · exact first.external g.prim bl long short (by omega) cu (by omega)
  · obtain ⟨p,lt,cu⟩ := (g.law _).mark hit
    have := g.cubeSmall lt cu
    have := forbid _ cu
    omega
theorem Observed.promote (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) : ∃ a b, 0 ≤ a ∧ Block w x a b (3*Q) := by
  obtain ⟨a,b,nn,bl,first⟩ := obs.firstSquare
  have qp := g.prim.1
  have all (k : ℕ) (le : k ≤ Q) : Block w x a b (2*Q+k) := by
    induction k with
    | zero => simpa using bl
    | succ k ih =>
      rw [Int.natCast_succ,← add_assoc]
      exact first.extend f g nn (ih (by omega)) (by omega) (by omega)
  refine ⟨a,b,nn,?_⟩
  have h := all Q.toNat (by omega)
  rwa [show 2*Q+(Q.toNat:ℤ) = 3*Q by omega] at h
def Inside (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+2*R)
def Cubed (x y : Line) (R : ℤ) : Prop := ∃ a, Same x y a (a+3*R)
lemma Cubed.inside (h : Cubed x y R) (pos : 0 < R) : Inside x y R := by
  obtain ⟨a,e⟩ := h
  exact ⟨a,e.sub le_rfl (by omega)⟩
lemma Observed.subsquare (obs : Observed w x Q) (f : History w B M)
    (g : Circle x Q B M) (small : R < Q) (sub : Inside x y R) :
    Observed w y R := by
  obtain ⟨a,b,nn,bl⟩ := obs.promote f g
  obtain ⟨t,e⟩ := sub
  obtain ⟨u,un,part⟩ := bl.rotate nn g.prim (by omega : 2*R+Q ≤ 3*Q) t
  exact ⟨u,t,un,fun i lo hi => (part i lo hi).trans (e _ (by omega) (by omega))⟩
end Promotion
end OMA.CurlingProof

namespace OMA.CurlingProof
section Closure
variable {w x y : Line} {Q P B M R h t p : ℤ}
lemma Cap.count (cap : Cap x Q P) (g : Circle x Q B M)
    (big : B ≤ h) (len : 3*P ≤ h) :
    Q.toNat ≤ (M-1).toNat ^ h.toNat := by
  let code : Fin Q.toNat → Fin h.toNat → Fin (M-1).toNat :=
    fun i j => ⟨(x (i.val+j.val : ℤ) - 2).toNat,by
      have := (g.law (i.val+j.val : ℤ)).bounds
      omega⟩
  have distinct (i j : Fin Q.toNat) (lt : i.val < j.val) (same : code i = code j) : False := by
    have jq := j.isLt
    apply cap.distinct g big len (d:=(j.val:ℤ)-i.val) (a:=i.val) (by omega) (by omega)
    intro u lo hi
    let v : Fin h.toNat := ⟨(u-i.val).toNat,by omega⟩
    have e := congrArg Fin.val (congrFun same v)
    change (x (i.val+v.val : ℤ)-2).toNat = (x (j.val+v.val : ℤ)-2).toNat at e
    have eq : (v.val:ℤ) = u-i.val := by dsimp [v]; omega
    rw [show (i.val+v.val : ℤ) = u by omega,
      show (j.val+v.val : ℤ) = u+(j.val-i.val) by omega] at e
    have := (g.law u).bounds
    have := (g.law (u+((j.val:ℤ)-i.val))).bounds
    omega
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (distinct _ _ lt e)
    · exact Fin.ext eq
    · exact False.elim (distinct _ _ gt e.symm)
  have count := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_pi_const,Fintype.card_fin,Fintype.card_fin] at count
def cutoff (B M : ℤ) : ℤ :=
  max (100*B) (((M-1).toNat ^ (300*B).toNat : ℕ) : ℤ)
lemma cutoff_ge (B M : ℤ) : 100*B ≤ cutoff B M := le_max_left _ _
lemma Cap.large (cap : Cap x Q P) (g : Circle x Q B M) (late : cutoff B M < Q) :
    100*B < P := by
  by_contra! bad
  have bp := g.bp
  have count := cap.count g (h:=300*B) (by omega) (by omega)
  unfold cutoff at late
  omega
theorem History.closed (f : History w B M) (top : 3 ≤ M)
    (obs : Observed w x Q) (g : Circle x Q B M) (late : cutoff B M < Q) :
    HoleFree x Q := by
  obtain ⟨P,cap⟩ := g.cap top
  exact f.holeless obs g cap (cap.large g late)
lemma leastSquare (w : SqAt x t p) : ∃ d, d ≤ p ∧ Short x t d := by
  classical
  have e : ∃ n : ℕ, SqAt x t n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : SqAt x t r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
end Closure
end OMA.CurlingProof

namespace OMA.CurlingProof
section Transport
variable {x y z : Line} {Q B M a K t c p m l r i b k : ℤ}
def Inherited (x : Line) (Q B M t l m : ℤ) : Prop :=
  ∃ y R j, m ≤ R ∧ R < Q ∧ 5*R < 2*Q ∧ (∀ P, Cap x Q P → R ≤ P) ∧
    Circle y R B M ∧ Cubed x y R ∧ Tail x y t j l
lemma Inherited.weaken (h : Inherited x Q B M t l m) (le : b ≤ m) (sz : k ≤ l) :
    Inherited x Q B M t k b := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail⟩ := h
  exact ⟨y,R,j,le.trans lo,lt,ratio,cap,g,cu,tail.sub sz⟩
lemma Inherited.ofTail (h : Inherited x Q B M c l m) (tail : Tail x x t c l) :
    Inherited x Q B M t l m := by
  obtain ⟨y,R,j,lo,lt,ratio,cap,g,cu,u⟩ := h
  exact ⟨y,R,j,lo,lt,ratio,cap,g,cu,tail.trans u⟩
lemma Departure.send (dep : Departure x a K p B) (g : Circle x Q B M)
    (lt : p < Q) (good : Circle y p B M) (same : Same x y a K)
    (lo : a+l ≤ c) (hi : c ≤ K) : Inherited x Q B M c l p :=
  ⟨y,p,c,le_rfl,lt,dep.ratio g lt,fun _ cap => dep.below cap lt,
    good,⟨a,same.sub le_rfl dep.length⟩,same.tail lo hi⟩
lemma Departure.rotate (dep : Departure x a K p B) (pr : MinCyc y p)
    (same : Same x y a K) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    ∃ v, a+l ≤ v ∧ v ≤ a+2*p ∧ Tail x x c v l := by
  let v := a+l+(c-(a+l))%p
  have nn := Int.emod_nonneg (c-(a+l)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (c-(a+l)) pr.1
  have len := dep.length
  have pos := pr.1
  have rel : p ∣ c-v := by
    rw [show c-v = c-(a+l)-(c-(a+l))%p by dsimp [v]; omega]
    exact Int.dvd_self_sub_emod
  have vl : a+l ≤ v := by dsimp [v]; omega
  have vh : v ≤ a+2*p := by dsimp [v]; omega
  exact ⟨v,vl,vh,(same.tail lo hi).trans
    ((pr.2.1.matchCut rel l).flip.trans (same.flip.tail vl (by omega)))⟩
lemma Departure.carry (g : Circle x Q B M) (dep : Departure x a K p B)
    (big : B < p) (lt : p < Q) (lo : a+l ≤ c) (hi : c ≤ K) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  suffices aux : ∀ n : ℕ, ∀ p a K c, Q-p ≤ n → Departure x a K p B →
      B < p → p < Q → a+l ≤ c → c ≤ K → l ≤ p → Inherited x Q B M c l p from
    aux (Q-p).toNat p a K c (by omega) dep big lt lo hi sz
  intro n
  induction n with
  | zero => intro p a K c bound _ _ lt; omega
  | succ n ih =>
    intro p a K c bound w bp pq lc ck lp
    obtain ⟨y,pr,same⟩ := w.root
    rcases w.lift g bp pq pr same with good|⟨i,r,v⟩
    · exact w.send g pq good same lc ck
    obtain ⟨j,jl,jh,tail⟩ := w.rotate pr same lc ck lp
    have gt := v.gt
    have st := v.lo
    have ed := v.hi
    obtain ⟨a',K',le,ge,dep'⟩ := g.enclose v.cube.1 (by omega) v.lt
    have h := ih r a' K' j (by omega) dep' (by omega) v.lt (by omega) (by omega) (by omega)
    exact (h.weaken gt.le le_rfl).ofTail tail
lemma CuAt.carry (cu : CuAt x i p) (g : Circle x Q B M)
    (bp : B < p) (pq : p < Q) (lo : i-3*p+l ≤ c) (hi : c ≤ i) (sz : l ≤ p) :
    Inherited x Q B M c l p := by
  obtain ⟨a,K,u,v,dep⟩ := g.enclose cu bp.le pq
  exact dep.carry g bp pq (by omega) (by omega) sz
lemma Cubed.realize (cu : Cubed x y r) (pr : MinCyc y r) (sz : l ≤ 2*r) (i : ℤ) :
    ∃ j, Tail y x i j l := by
  obtain ⟨a,same⟩ := cu
  let j := a+2*r+(i-(a+2*r))%r
  have nn := Int.emod_nonneg (i-(a+2*r)) pr.1.ne'
  have sm := Int.emod_lt_of_pos (i-(a+2*r)) pr.1
  have rel : r ∣ i-j := by
    rw [show i-j = i-(a+2*r)-(i-(a+2*r))%r by dsimp [j]; omega]
    exact Int.dvd_self_sub_emod
  exact ⟨j,(pr.2.1.matchCut rel l).flip.trans
    (same.flip.tail (by dsimp [j]; omega) (by dsimp [j]; omega))⟩
end Transport
end OMA.CurlingProof

namespace OMA.CurlingProof
section LastGapBase
variable {x y : Line} {d Q B M p v a b t l k K r m u : ℤ}
def NoTwo (x : Line) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → x i ≠ 2
lemma NoTwo.sub (v : NoTwo x a b) (lo : a ≤ l) (hi : u ≤ b) : NoTwo x l u :=
  fun i left right => v i (lo.trans left) (lt_of_lt_of_le right hi)
lemma NoTwo.extend (v : NoTwo x (t-p) b) (pos : 0 < p)
    (pat : Pat x a t p) (endLe : t ≤ b) : NoTwo x a b := by
  suffices aux : ∀ n : ℕ, ∀ i, a ≤ i → i < b → t-p-i ≤ n → x i ≠ 2 from
    fun i lo hi => aux (t-p-i).toNat i lo hi (by omega)
  intro n
  induction n with
  | zero => intro i lo hi le; exact v i (by omega) hi
  | succ n ih =>
    intro i lo hi le
    by_cases late : t-p ≤ i
    · exact v i late hi
    rw [pat i lo (by omega)]
    exact ih _ (by omega) (by omega) (by omega)
end LastGapBase
end OMA.CurlingProof

namespace OMA.CurlingProof
section TerminalBase
variable {x y : Line} {Q B M d t s c m a b K l k i j p r u v : ℤ}
lemma Tail.back (tail : Tail x y i j d) (kn : 0 ≤ k) :
    Tail x y (i-k) (j-k) (d-k) := by
  intro z lo hi
  rw [show i-k+z = i+(z-k) by omega,show j-k+z = j+(z-k) by omega]
  exact tail _ (by omega) (by omega)
lemma Tail.letter (tail : Tail x y i j d) (kp : 0 < k) (kd : k ≤ d) :
    x (i-k) = y (j-k) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact tail _ (by omega) (by omega)
end TerminalBase
section Terminal
variable {x y : Line} {Q B M d p a K b t i r s : ℤ}
lemma offset_power : Power (offset x a) i r p ↔ Power x (a+i) r p := by
  unfold Power
  rw [offset_pat,show a+(i-r*p) = a+i-r*p by omega]
end Terminal
end OMA.CurlingProof
