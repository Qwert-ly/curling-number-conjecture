module

public import Curling.Markers

@[expose] public section

/-!
# A symbolic obstruction for two return streams

The letters of x are the two stations. D counts intervening letters of the
opposite colour. No original word, lengths of physical returns, or fixed
offsets enter this theorem. Each late zero must carry 0 Y 1 Y 1 Y 0.
-/

namespace OMA.SymbolicStays

open OMA.F1.EventWidth

structure Ticket (D : ℕ → ℕ) (u q : ℕ) : Prop where
  pos : 0 < q
  start : D u = 0
  mid : D (u+q) = 1
  trail : ∀ i, u < i → i+q < u+3*q → D i = D (i+q)
  stop : D (u+3*q) = 0

variable {D : ℕ → ℕ} {u q r n m k a b : ℕ}

/-- Starting at the same zero, two different periods would force a cube.
For close periods subtract them, otherwise copy the short word one long
period forward. -/
lemma Ticket.unique_lt (ban : NoCube D 0) (s : Ticket D u q)
    (t : Ticket D u r) (lt : q < r) : False := by
  have pos := s.pos
  by_cases far : 3*q ≤ 2*r
  · apply ban (u+r) (by omega) q pos
    intro i hi
    have right := t.trail (u+i+q) (by omega) (by omega)
    rw [show u+r+i+q = u+i+q+r by omega, ← right]
    rcases Nat.eq_zero_or_pos i with rfl|lo
    · simpa using t.mid.trans s.mid.symm
    rw [show u+r+i = u+i+r by omega, ← t.trail (u+i) (by omega) (by omega)]
    exact s.trail (u+i) (by omega) (by omega)
  apply ban (u+1) (by omega) (r-q) (by omega)
  intro i hi
  have small := s.trail (u+1+i+(r-q)) (by omega) (by omega)
  rw [show u+1+i+(r-q)+q = u+1+i+r by omega] at small
  exact (t.trail (u+1+i) (by omega) (by omega)).trans small.symm

lemma Ticket.unique (ban : NoCube D 0) (s : Ticket D u q)
    (t : Ticket D u r) : q = r := by
  rcases lt_trichotomy q r with lt|eq|gt
  · exact (s.unique_lt ban t lt).elim
  · exact eq
  exact (t.unique_lt ban s gt).elim

/-- The only local separation needed: after the same two counts as a
late zero, the only possible different count is one. -/
def Separate (D : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ i j, N ≤ i → N ≤ j → D (i-2) = D (j-2) → D (i-1) = D (j-1) →
    D i = 0 → D j ≤ 1

lemma Ticket.force {N : ℕ} (ban : NoCube D 0) (s : Ticket D u q)
    (sep : Separate D N) (late : N ≤ u+3*q) (late' : N ≤ m+3*q)
    (copy : ∀ i < 3*q, D (u+i) = D (m+i)) : D (m+3*q) = 0 := by
  have pos := s.pos
  have same (i : ℕ) (hi : 0 < i) (le : i ≤ 2) :
      D (u+3*q-i) = D (m+3*q-i) := by
    rw [show u+3*q-i = u+(3*q-i) by omega, show m+3*q-i = m+(3*q-i) by omega]
    exact copy _ (by omega)
  have lim := sep _ _ late late' (same 2 (by decide) le_rfl)
    (same 1 (by decide) (by decide)) s.stop
  by_contra bad
  have last : D (m+3*q) = 1 := by omega
  apply ban (m+1) (by omega) q pos
  intro i hi
  rw [show m+1+i = m+(1+i) by omega, ← copy (1+i) (by omega)]
  by_cases edge : 1+i = 2*q
  · rw [show m+(1+i)+q = m+3*q by omega,last,show u+(1+i) = u+q+q by omega]
    exact (s.trail (u+q) (by omega) (by omega)).symm.trans s.mid
  rw [show m+(1+i)+q = m+(1+i+q) by omega, ← copy (1+i+q) (by omega)]
  rw [← Nat.add_assoc u (1+i) q]
  exact s.trail (u+(1+i)) (by omega) (by omega)

/-- Occurrence indices for one of the two colours. A finite prefix may
be skipped. -/
structure Read (x : ℕ → Bool) (v : Bool) where
  I : ℕ → ℕ
  D : ℕ → ℕ
  hit : ∀ n, x (I n) = v
  step : ∀ n, I (n+1) = I n+D n+1
  inner : ∀ n i, 0 < i → i ≤ D n → x (I n+i) ≠ v

namespace Read
variable {x : ℕ → Bool} {v : Bool} (s : Read x v)

lemma strict : StrictMono s.I :=
  strictMono_nat_of_lt_succ (fun i => by rw [s.step]; omega)

lemma locate (lo : s.I 0 ≤ a) (hit : x a = v) : ∃ n, s.I n = a := by
  have ex : ∃ n, a ≤ s.I n := ⟨a,s.strict.id_le _⟩
  have h := Nat.find_spec ex
  refine ⟨Nat.find ex,?_⟩
  by_contra ne
  have p : 0 < Nat.find ex := by
    by_contra! f
    rw [show Nat.find ex = 0 by omega] at h ne
    omega
  have prev := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
  have next := s.step (Nat.find ex-1)
  rw [Nat.sub_add_cancel p] at next
  apply s.inner (Nat.find ex-1) (a-s.I (Nat.find ex-1)) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (by omega)]

lemma zero : s.D n = 0 ↔ x (s.I n+1) = v := by
  constructor
  · intro z
    rw [← show s.I (n+1) = s.I n+1 by rw [s.step,z,Nat.add_zero]]
    exact s.hit _
  intro eq
  by_contra ne
  exact s.inner n 1 (by decide) (by omega) eq

/-- Translating an entire interval of x translates every complete return. -/
lemma translate (copy : ∀ i ≤ s.I (n+k) - s.I n, x (s.I n+i) = x (s.I m+i)) :
    s.I (n+k)+s.I m = s.I (m+k)+s.I n ∧ ∀ i < k, s.D (n+i) = s.D (m+i) := by
  induction k with
  | zero => exact ⟨by simp [Nat.add_comm],by intros; omega⟩
  | succ k ih =>
    simp only [← Nat.add_assoc] at copy ⊢
    have le := s.strict.monotone (show n ≤ n+k by omega)
    have l := s.step (n+k)
    have r := s.step (m+k)
    obtain ⟨prev,old⟩ := ih (fun i hi => copy i (by omega))
    have part (i : ℕ) (hi : i ≤ s.D (n+k)+1) :
        x (s.I (n+k)+i) = x (s.I (m+k)+i) := by
      have e := copy (s.I (n+k)+i-s.I n) (by omega)
      rwa [show s.I n+(s.I (n+k)+i-s.I n) = s.I (n+k)+i by omega,
        show s.I m+(s.I (n+k)+i-s.I n) = s.I (m+k)+i by omega] at e
    have eq : s.D (n+k) = s.D (m+k) := by
      rcases lt_trichotomy (s.D (n+k)) (s.D (m+k)) with lt|eq|gt
      · apply False.elim
        apply s.inner (m+k) (s.D (n+k)+1) (by omega) (by omega)
        rw [← part _ le_rfl,← Nat.add_assoc,← l,s.hit]
      · exact eq
      apply False.elim
      apply s.inner (n+k) (s.D (m+k)+1) (by omega) (by omega)
      rw [part _ (by omega),← Nat.add_assoc,← r,s.hit]
    refine ⟨by omega,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|lt
    · exact eq
    exact old _ lt

end Read

def pair (x : ℕ → Bool) (i : ℕ) := (x i, x (i+1))

structure Good (D : ℕ → ℕ) (N : ℕ) : Prop where
  ban : NoCube D 0
  sep : Separate D N
  issue : ∀ n ≥ N, D n = 0 → ∃ u q, n = u+3*q ∧ Ticket D u q

variable {x : ℕ → Bool} {v : Bool} {N : ℕ}

/-- It suffices to forbid cubes of complete returns. A cube of adjacent
pairs in x starts and ends at the same colour. -/
lemma Read.noPair (s : Read x v) (ban : NoCube s.D 0) (lo : s.I 0 ≤ a)
    (hit : x a = v) (pos : 0 < q)
    (same : ∀ i < 2*q, pair x (a+i) = pair x (a+i+q)) : False := by
  have shift (i : ℕ) (hi : i ≤ 2*q) : x (a+i) = x (a+q+i) := by
    rcases eq_or_lt_of_le hi with eq|lt
    · have t : x (a+(i-1)+1) = x (a+(i-1)+q+1) :=
        congrArg Prod.snd (same (i-1) (by omega))
      rwa [show a+(i-1)+1 = a+i by omega,show a+(i-1)+q+1 = a+q+i by omega] at t
    rw [show a+q+i = a+i+q by omega]
    exact congrArg Prod.fst (same _ lt)
  obtain ⟨n,atN⟩ := s.locate lo hit
  obtain ⟨m,atM⟩ := s.locate (a := a+q) (by omega) (by
    have h := shift 0 (by omega)
    simpa using h.symm.trans hit)
  have lt : n < m := s.strict.lt_iff_lt.mp (by omega)
  have align : s.I (n+(m-n)) = a+q := by rwa [Nat.add_sub_of_le lt.le]
  have twice := (s.translate (n := n) (m := m) (k := m-n) (by
    rw [align,atN,atM]
    exact fun i hi => shift i (by omega))).1
  have fin : s.I (n+2*(m-n)) = a+2*q := by
    rw [show n+2*(m-n) = m+(m-n) by omega]
    omega
  have copy := (s.translate (n := n) (m := m) (k := 2*(m-n)) (by
    rw [fin,atN,atM]
    exact fun i hi => shift i (by omega))).2
  apply ban n (by omega) (m-n) (by omega)
  intro i hi
  rw [show n+i+(m-n) = m+i by omega]
  exact copy _ hi

/-- If the entire ticket fits inside the shared past, it forces the
same next colour. -/
lemma Read.agree (s : Read x v) (good : Good s.D N)
    (late : s.I N+k ≤ a) (late' : s.I N+k ≤ b)
    (supply : s.I (u+3*q) = a) (near : a ≤ s.I u+k)
    (t : Ticket s.D u q) (pos : 0 < k) (past : PastEq (pair x) a b k) :
    x (b+1) = v := by
  have start := s.strict.monotone (show u ≤ u+3*q by omega)
  have base := s.strict.monotone (Nat.zero_le N)
  have shared (i : ℕ) (hi : i ≤ k) : x (a-i) = x (b-i) := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · have h : x (a-(0+1)+1) = x (b-(0+1)+1) := congrArg Prod.snd (past 0 pos)
      rwa [show a-(0+1)+1 = a-0 by omega,show b-(0+1)+1 = b-0 by omega] at h
    have h := congrArg Prod.fst (past (i-1) (by omega))
    rw [Nat.sub_add_cancel p] at h
    exact h
  have old := shared (a-s.I u) (by omega)
  rw [show a-(a-s.I u) = s.I u by omega,s.hit] at old
  obtain ⟨j,atJ⟩ := s.locate (by omega) old.symm
  obtain ⟨fin,copy⟩ := s.translate (n := u) (m := j) (k := 3*q) (by
    intro i hi
    have e := shared (a-(s.I u+i)) (by omega)
    rwa [show a-(a-(s.I u+i)) = s.I u+i by omega,
      show b-(a-(s.I u+i)) = s.I j+i by omega] at e)
  have target : s.I (j+3*q) = b := by omega
  rw [← target,← s.zero]
  exact t.force good.ban good.sep (s.strict.le_iff_le.mp (by omega))
    (s.strict.le_iff_le.mp (by omega)) copy

variable (s : ∀ v, Read x v)

def Link (a j : ℕ) : Prop :=
  ∃ v u q, (s v).I (u+3*q) = a ∧ (s v).I u = j ∧ Ticket (s v).D u q

/-- No pair of readings of a single one-sided binary tape can satisfy
the symbolic rules, even with different starting thresholds. -/
theorem impossible (L : Bool → ℕ) (ok : ∀ v, Good (s v).D (L v)) : False := by
  let T := max ((s false).I (L false)) ((s true).I (L true))
  have bound (v : Bool) : (s v).I (L v) ≤ T := by cases v <;> unfold T <;> omega
  have base (v : Bool) := ((s v).strict.monotone (Nat.zero_le (L v))).trans (bound v)
  let pay (a : ℕ) := x a = x (a+1)
  have sources : Sources pay (Link s) T := by
    constructor
    · intro a ha stay
      obtain ⟨n,atN⟩ := (s (x a)).locate ((base _).trans ha) rfl
      have lt := (s (x a)).strict.le_iff_le.mp ((bound _).trans (ha.trans atN.ge))
      obtain ⟨u,q,rfl,t⟩ := (ok _).issue n lt ((s _).zero.mpr (by rw [atN]; exact stay.symm))
      exact ⟨_,_,u,q,atN,rfl,t⟩
    · rintro _ _ _ _ ⟨v,u,q,rfl,rfl,t⟩
      exact ⟨(s v).strict.monotone (by omega),((s v).hit _).trans
        ((s v).zero.mp t.start).symm⟩
    rintro _ _ _ _ _ _ _ ⟨v,u,q,rfl,rfl,t⟩ ⟨w,j,r,rfl,eq,t'⟩
    have vw : w = v := by rw [← (s w).hit j,eq,(s v).hit]
    subst w
    have ju := (s v).strict.injective eq
    subst j
    rw [t.unique (ok v).ban t']
  apply sources.impossible (x := pair x)
  · intro a ha q pos
    exact (s (x a)).noPair (ok _).ban ((base _).trans ha) rfl pos
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  have start : x (a-(0+1)+1) = x (b-(0+1)+1) :=
    congrArg Prod.snd (past 0 (by omega))
  rw [show a-(0+1)+1 = a by omega,show b-(0+1)+1 = b by omega] at start
  have goes (i j : ℕ) (hi : T+(d+1) ≤ i) (hj : T+(d+1) ≤ j)
      (short : pay i → ∀ t, Link s i t → i ≤ t+d)
      (shared : PastEq (pair x) i j (d+1)) (stay : pay i) : x (i+1) = x (j+1) := by
    obtain ⟨t,v,u,q,atI,atT,ticket⟩ := sources.issue i (by omega) stay
    have span := short stay t ⟨v,u,q,atI,atT,ticket⟩
    have := bound v
    have next := (s v).agree (ok v) (by omega) (by omega) atI (by omega)
      ticket (by omega) shared
    rw [next,← show x i = v by rw [← atI,(s v).hit]]
    exact stay.symm
  refine Prod.ext start ?_
  change x (a+1) = x (b+1)
  by_cases pa : pay a
  · exact goes a b ha hb sa past pa
  by_cases pb : pay b
  · exact (goes b a hb ha sb past.symm pb).symm
  unfold pay at pa pb
  rw [start] at pa
  exact (show ∀ y i j : Bool, y ≠ i → y ≠ j → i = j by decide) _ _ _ pa pb

end OMA.SymbolicStays
