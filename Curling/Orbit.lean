module

public import Curling.Binary

@[expose] public section

/-!
# From integer lists to the recurrent tail

The list orbit and a line indexed by integers use different coordinates. This file proves the correspondence and supplies the hypotheses for the recurrent argument.

Proof credit: @Qwert-ly.
-/

/- From a hypothetical infinite orbit to the recurrence on a tail -/

namespace OMA.CurlingProof
open Arxiv.«0912.2382»
namespace Orbit
section Helpers
theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp [S, ih]
noncomputable def seq (L : List ℤ) (i : ℕ) : ℤ :=
  if h : i < L.length then L[i] else (k (S L (i - L.length)) : ℤ)
theorem out (L : List ℤ) (n : ℕ) :
    seq L (L.length + n) = (k (S L n) : ℤ) := by
  rw [seq, dite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem seq_eq_getElem (L : List ℤ) (n i : ℕ) (hi : i < (S L n).length) :
    (S L n)[i] = seq L i := by
  induction n with
  | zero =>
    change i < L.length at hi
    change L[i] = _
    rw [seq, dite_eq_left hi]
  | succ n ih =>
    have e := S_length L n
    have d := S_length L (n+1)
    change i < ((S L n) ++ [Int.ofNat (k (S L n))]).length at hi
    change ((S L n) ++ [Int.ofNat (k (S L n))])[i]'hi = _
    by_cases h : i < (S L n).length
    · rw [List.getElem_append_left h, ih h]
    · have eq : i = L.length + n := by simp [List.length_append] at hi; omega
      subst i
      rw [List.getElem_append_right (by omega), out]
      simp [S_length]
def Per (f : ℕ → ℤ) (N s p : ℕ) : Prop :=
  s ≤ N ∧ ∀ i, N ≤ i + s → i + p < N → f i = f (i+p)
def SuffixPow (L : List ℤ) (n r p : ℕ) : Prop :=
  Per (seq L) (L.length+n) (r*p) p
theorem repLen (r : ℕ) (Y : List ℤ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat]
theorem readAt {W X Y Z : List ℤ} (e : W = X ++ Y ++ Z)
    (j : ℕ) (hj : j < Y.length) : seq W (X.length+j) = Y[j] := by
  subst W
  rw [seq, dite_eq_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  simp
theorem block {W X Y : List ℤ} {r : ℕ}
    (e : W = X ++ (List.replicate r Y).flatten) (hr : 1 ≤ r) :
    Per (seq W) W.length (r*Y.length) Y.length := by
  cases r with
  | zero => omega
  | succ r =>
    let R := (List.replicate r Y).flatten
    have a : W = X ++ R ++ Y := by
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]
    have b : W = X ++ Y ++ R := by
      rw [e, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have d : W.length = X.length + R.length + Y.length := by
      rw [a, List.length_append, List.length_append]
    have l : R.length = r * Y.length := repLen _ _
    rw [Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro i hi hj
    have h : i-X.length < R.length := by omega
    have u := readAt a _ h
    have v := readAt (W := W) (X := X ++ Y) (Y := R) (Z := [])
      (by rw [List.append_nil, b]) _ h
    rw [List.length_append, show X.length + Y.length + (i-X.length) = i+Y.length by omega] at v
    rw [show X.length + (i-X.length) = i by omega] at u
    exact u.trans v.symm
theorem realize (W : List ℤ) (r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r)
    (h : Per (seq W) W.length (r*p) p) :
    ∃ X Y : List ℤ, Y.length = p ∧ W = X ++ (List.replicate r Y).flatten := by
  have hs := h.1
  have ht : p ≤ r*p := by simpa using Nat.mul_le_mul_right p hr
  let X := W.take (W.length-r*p)
  let Y := W.drop (W.length-p)
  let V := X ++ (List.replicate r Y).flatten
  have lx : X.length = W.length-r*p := by
    unfold X
    rw [List.length_take, min_eq_left (by omega)]
  have ly : Y.length = p := by
    unfold Y
    rw [List.length_drop]
    omega
  have lv : V.length = W.length := by
    dsimp [V]
    rw [List.length_append, lx, repLen, ly]
    omega
  have hv := block (W := V) (X := X) (Y := Y) (r := r) rfl hr
  rw [lv, ly] at hv
  have eq (i : ℕ) (hi : i < W.length) : seq W i = seq V i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases a : i < X.length
      · have b : i < V.length := by omega
        rw [seq, dite_eq_left hi, seq, dite_eq_left b]
        unfold V
        rw [List.getElem_append_left a]
        simp only [X, List.getElem_take]
      by_cases b : i < X.length + p
      · have c : i-X.length < Y.length := by omega
        have u := readAt (W := V) (X := X) (Y := Y)
          (Z := (List.replicate (r-1) Y).flatten) (by
            have head : List.replicate r Y = Y :: List.replicate (r-1) Y := by
              cases r with
              | zero => omega
              | succ r => rfl
            unfold V
            rw [head, List.flatten_cons, List.append_assoc]) _ c
        rw [show X.length + (i-X.length) = i by omega] at u
        rw [u]
        have step (m : ℕ) (hm : i + m*p < W.length) :
            seq W i = seq W (i+m*p) := by
          induction m with
          | zero => simp
          | succ m ih' =>
            rw [Nat.succ_mul, ← Nat.add_assoc] at hm ⊢
            exact (ih' (by omega)).trans (h.2 _ (by omega) hm)
        have d : i+(r-1)*p = W.length-p+(i-X.length) := by
          rw [Nat.sub_mul, one_mul]
          omega
        have u' := step (r-1) (by omega)
        rw [d] at u'
        rw [u', seq, dite_eq_left (by omega)]
        simp only [Y, List.getElem_drop]
      have u := h.2 (i-p) (by omega) (by omega)
      have v := hv.2 (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at u v
      exact u.symm.trans ((ih (i-p) (by omega) (by omega)).trans v)
  refine ⟨X, Y, ly, List.ext_getElem lv.symm ?_⟩
  intro i hi hj
  change W[i]'hi = V[i]'hj
  simpa only [seq, dite_eq_left hi, dite_eq_left (show i < V.length from hj)] using eq i hi
theorem agree (L : List ℤ) (n i : ℕ) (hi : i < L.length+n) :
    seq (S L n) i = seq L i := by
  have h : i < (S L n).length := by rwa [S_length]
  rw [seq, dite_eq_left h, seq_eq_getElem]
theorem hasPower_iff_periodic (L : List ℤ) (n r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    (∃ X Y : List ℤ, Y.length = p ∧ S L n = X ++ (List.replicate r Y).flatten) ↔
      SuffixPow L n r p := by
  constructor
  · rintro ⟨X,Y,rfl,e⟩
    have b := block e hr
    rw [S_length] at b
    refine ⟨b.1, fun i a c => ?_⟩
    rw [← agree L n i (by omega), ← agree L n (i+Y.length) c]
    exact b.2 i a c
  · intro h
    apply realize _ _ _ hp hr
    rw [S_length]
    refine ⟨h.1, fun i a c => ?_⟩
    rw [agree L n i (by omega), agree L n _ c]
    exact h.2 i a c
variable {L : List ℤ} {n r p q M : ℕ}
theorem lower (hp : 0 < p) (hr : 1 ≤ r) (h : SuffixPow L n r p) :
    r ≤ k (S L n) := by
  obtain ⟨X,Y,l,e⟩ := (hasPower_iff_periodic L n r p hp hr).mpr h
  exact le_csSup (bddAbove_exponents (S L n)) ⟨X,Y,List.length_pos_iff.mp (by omega),e⟩
theorem witness (hL : L ≠ []) (_hr : 1 ≤ r) (h : r ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n r p := by
  obtain ⟨X,Y,y,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp ⟨X,Y,rfl,e⟩
  have d := Nat.mul_le_mul_right Y.length h
  exact ⟨_,hp,le_trans d b.1,fun i a c => b.2 i (by omega) c⟩
theorem descent (a : SuffixPow L n 3 p) (pn : p ≤ n)
    (b : SuffixPow L (n-p) 3 q) (lt : q < p) : SuffixPow L n 3 q := by
  have s := a.1
  refine ⟨by omega, ?_⟩
  intro i hi hj
  by_cases c : i+q < L.length+(n-p)
  · exact b.2 i (by omega) c
  have u := a.2 (i-p) (by omega) (by omega)
  have v := a.2 (i-p+q) (by omega) (by omega)
  have w := b.2 (i-p) (by omega) (by omega)
  rw [show i-p+p = i by omega] at u
  rw [show i-p+q+p = i+q by omega] at v
  exact u.symm.trans (w.trans v)
def Often (f : ℕ → ℕ) (a : ℕ) : Prop := ∀ N, ∃ i ≥ N, f i = a
theorem peak (f : ℕ → ℕ) (B : ℕ) (bound : ∀ i, f i ≤ B) :
    ∃ d N, Often f d ∧ ∀ i ≥ N, Often f (f i) ∧ f i ≤ d := by
  classical
  have cut (b : ℕ) : ∃ N, ∀ i ≥ N, f i ≤ b → Often f (f i) := by
    induction b with
    | zero =>
      by_cases h : Often f 0
      · exact ⟨0, fun i _ hi => by rwa [show f i = 0 by omega]⟩
      unfold Often at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N, fun i hi h' => False.elim (hN i hi (by omega))⟩
    | succ b ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases h : Often f (b+1)
      · refine ⟨N, fun i hi h' => ?_⟩
        by_cases e : f i = b+1
        · rwa [e]
        exact hN i hi (by omega)
      unfold Often at h
      push Not at h
      obtain ⟨K,hK⟩ := h
      refine ⟨N+K, fun i hi h' => hN i (by omega) ?_⟩
      have := hK i (by omega)
      omega
  obtain ⟨N,hN⟩ := cut B
  let A := (Finset.range (B+1)).filter (Often f)
  have mem (i : ℕ) (hi : N ≤ i) : f i ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i)), hN i hi (bound i)⟩
  have ne : A.Nonempty := ⟨_,mem N le_rfl⟩
  exact ⟨A.max' ne,N,(Finset.mem_filter.mp (A.max'_mem ne)).2,
    fun i hi => ⟨hN i hi (bound i), A.le_max' _ (mem i hi)⟩⟩
noncomputable def val (T : List ℤ) (i : ℕ) := k (S T i)
theorem two (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M) :
    Often (val L) 2 := by
  classical
  by_contra bad
  unfold Often at bad
  push Not at bad
  obtain ⟨K,hK⟩ := bad
  have ex (i : ℕ) : ∃ p, 0 < p ∧ SuffixPow L (K+i) 3 p := by
    apply witness (n := K+i) (r := 3) hL (by decide)
    change 3 ≤ val L (K+i)
    have miss := hK (K+i) (by omega)
    have low := (bounds (K+i)).1
    omega
  let f := fun i => Nat.find (ex i)
  have spec (i : ℕ) : 0 < f i ∧ SuffixPow L (K+i) 3 (f i) := Nat.find_spec (ex i)
  have back (i : ℕ) (hi : f i ≤ i) : f i ≤ f (i-f i) := by
    by_contra! lt
    have b := (spec (i-f i)).2
    rw [show K+(i-f i) = K+i-f i by omega] at b
    exact Nat.find_min (ex i) lt ⟨(spec _).1, descent (spec i).2 (by omega) b lt⟩
  have small (i : ℕ) : f i ≤ L.length+K := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have pos := (spec i).1
      have len := (spec i).2.1
      by_cases le : f i ≤ i
      · exact (back i le).trans (ih _ (by omega : i-f i < i))
      omega
  obtain ⟨d,N,hd,hN⟩ := peak f _ small
  have grow (m i : ℕ) (hi : N+m*d ≤ i) (e : f i = d) :
      SuffixPow L (K+i) (m+3) d := by
    induction m generalizing i with
    | zero =>
      rw [← e]
      exact (spec i).2
    | succ m ih =>
      rw [Nat.succ_mul] at hi
      have b := back i (by omega)
      rw [e] at b
      have u := (hN (i-d) (by omega)).2
      have a := ih (i-d) (by omega) (by omega)
      have c := (spec i).2
      rw [e] at c
      have s := a.1
      unfold SuffixPow
      rw [show m.succ+3 = (m+3).succ by omega, Nat.succ_mul]
      refine ⟨by omega, ?_⟩
      intro j hj hk
      by_cases t : j+d < L.length+(K+(i-d))
      · exact a.2 j (by omega) t
      exact c.2 j (by omega) hk
  obtain ⟨i,hi,e⟩ := hd (N+M*d)
  have pos : 0 < d := by rw [← e]; exact (spec i).1
  have lo := lower pos (by omega : 1 ≤ M+3) (grow M i hi e)
  have up := (bounds (K+i)).2
  unfold val at up
  omega
theorem gap (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i)
    (i g : ℕ) (hg : g ≤ i)
    (free : ∀ t, i ≤ t+g → t < i → seq L t ≠ seq L i) : g < L.length := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i < L.length
    · omega
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    have gp : g < p := by
      by_contra! h
      exact free (i-p) (by omega) (by omega) e
    apply ih (i-p) (by omega) (by omega)
    intro t ht hu eq
    have u := b.2 t (by omega) (by omega)
    exact free (t+p) (by omega) (by omega) (u.symm.trans (eq.trans e))
theorem support (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) (i : ℕ) :
    seq L i ∈ L := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i < L.length
    · rw [seq, dite_eq_left a]
      exact List.getElem_mem _
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    rw [← e]
    exact ih _ (by omega)
def Windows (T : List ℤ) (m : ℕ) : Prop :=
  ∀ n a : ℕ, 2 ≤ a → a ≤ m →
    ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a
theorem rise (i : ℕ) : val L (i+1) ≤ val L i + 1 := by
  by_contra! bad
  have ne : S L (i+1) ≠ [] := by
    have := S_length L (i+1)
    exact List.length_pos_iff.mp (by omega)
  obtain ⟨X,Y,y,e⟩ := k_attained ne
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L (i+1) _ _ hp (one_le_k ne)).mp ⟨X,Y,rfl,e⟩
  have d := b.1
  unfold val at bad
  have u := Nat.mul_le_mul_right Y.length
    (show (k (S L i)+1).succ ≤ k (S L (i+1)) from bad)
  rw [Nat.succ_mul] at u
  have a : SuffixPow L i (k (S L i)+1) Y.length :=
    ⟨by omega, fun j hj hk => b.2 j (by omega) (by omega)⟩
  exact Nat.not_succ_le_self _ (lower hp (by omega) a)
/-- The alphabet bound used to find 2 need not be the recurrent maximum M.
This distinction lets us keep the entire seed, including transient letters. -/
theorem windows {B : ℕ} (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ B)
    (high : Often (val L) M) : Windows L M := by
  classical
  intro n a ha am
  obtain ⟨i,hi,ei⟩ := two hL bounds n
  obtain ⟨m,hm,em⟩ := high i
  have reach (t : ℕ) (ht : i ≤ t) (hu : a ≤ val L t) : ∃ j ≥ n, val L j = a := by
    induction t with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact ⟨0,hi,by omega⟩
    | succ t ih =>
      by_cases e : val L (t+1) = a
      · exact ⟨t+1,by omega,e⟩
      have := rise (L := L) t
      apply ih
      · by_contra! h
        rw [show i = t+1 by omega] at ei
        omega
      omega
  have ex := reach m hm (by omega)
  let j := Nat.find ex
  have hj : n ≤ j ∧ val L j = a := Nat.find_spec ex
  have g := gap hL (fun t => (bounds t).1) (L.length+j) (j-n) (by omega)
  have small : j-n < L.length := by
    apply g
    intro t ht hu e
    rw [show t = L.length+(t-L.length) by omega, out, out] at e
    apply Nat.find_min ex (show t-L.length < j by omega)
    refine ⟨by omega, ?_⟩
    have u := hj.2
    unfold val at u ⊢
    omega
  exact ⟨j,hj.1,by omega,hj.2⟩
def Short (T : List ℤ) : Prop :=
  ∀ n, 4 ≤ k (S T n) → ∀ X Y : List ℤ, Y ≠ [] →
    S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
    k (S T n) * Y.length < T.length
theorem barrier {j : ℕ} (hj : j < n) (ej : k (S L j) = 2)
    (last : ∀ i, j < i → i < n → k (S L i) ≠ 2)
    (hr : 4 ≤ r) (hp : 0 < p) (h : SuffixPow L n r p) : r*p < n-j := by
  have d := h.1
  by_cases a : j+p < n
  · by_contra! bad
    have e := h.2 (L.length+j) (by omega) (by omega)
    rw [Nat.add_assoc, out, out, ej] at e
    exact last (j+p) (by omega) a (by omega)
  have u := Nat.mul_le_mul_right p hr
  have b : SuffixPow L j 3 p := ⟨by omega, fun i hi hu => h.2 i (by omega) (by omega)⟩
  have := lower hp (by decide : 1 ≤ 3) b
  omega
theorem shortAfter (win : Windows L M) (hm : 2 ≤ M)
    (z : ℕ) (ez : k (S L z) = 2) : Short (S L (z+1)) := by
  intro n hn X Y y e
  rw [shift] at hn e ⊢
  have last (t : ℕ) : ∃ j, z ≤ j ∧ j < z+1+t ∧ k (S L j) = 2 ∧
      ∀ i, j < i → i < z+1+t → k (S L i) ≠ 2 := by
    induction t with
    | zero => exact ⟨z,le_rfl,by omega,ez,fun i a b => by omega⟩
    | succ t ih =>
      by_cases c : k (S L (z+1+t)) = 2
      · exact ⟨z+1+t,by omega,by omega,c,fun i a b => by omega⟩
      obtain ⟨j,a,b,d,f⟩ := ih
      refine ⟨j,a,by omega,d,fun i hi hu => ?_⟩
      by_cases u : i = z+1+t
      · rwa [u]
      exact f i hi (by omega)
  obtain ⟨j,a,b,d,f⟩ := last n
  have hp := List.length_pos_iff.mpr y
  have h := (hasPower_iff_periodic L (z+1+n) _ _ hp (by omega : 1 ≤ k (S L (z+1+n)))).mp
    ⟨X,Y,rfl,e⟩
  have s := barrier b d f hn hp h
  rw [S_length]
  by_cases u : z+1+n-j ≤ L.length
  · omega
  obtain ⟨i,hi,hu,ei⟩ := win (j+1) 2 le_rfl (by omega)
  exact False.elim (f i (by omega) (by omega) ei)
theorem highCube (hL : L ≠ []) (sh : Short L) (hn : 4 ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n (k (S L n)) p ∧ k (S L n)*p < L.length := by
  obtain ⟨X,Y,hy,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr hy
  exact ⟨_,hp,(hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp
    ⟨X,Y,rfl,e⟩, sh n hn X Y hy e⟩
theorem boundSeed (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) :
    ∃ B, ∀ i, val L i ≤ B := by
  let A := (L.map Int.toNat).toFinset
  have mem (i : ℕ) : val L i ∈ A := by
    have h := support hL lo (L.length+i)
    rw [out] at h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,by simp [val]⟩)
  have ne : A.Nonempty := ⟨_,mem 0⟩
  exact ⟨A.max' ne, fun i => A.le_max' _ (mem i)⟩
theorem transfer {T : List ℤ} {j : ℕ}
    (same : ∀ m, k (S T m) = k (S L (j+m))) (h : Often (val L) M) :
    Often (val T) M := by
  intro N
  obtain ⟨i,hi,e⟩ := h (j+N)
  refine ⟨i-j,by omega,?_⟩
  unfold val
  rw [same,show j+(i-j) = i by omega]
  exact e
end Helpers
end Orbit
open Arxiv.«0912.2382»
namespace Orbit
variable {T L : List ℤ} {M : ℕ} {t p r : ℤ}
structure Prepared (T : List ℤ) (M : ℕ) : Prop where
  ne : T ≠ []
  top : 3 ≤ M
  bounds : ∀ n, 2 ≤ val T n ∧ val T n ≤ M
  win : Windows T M
  sh : Short T
noncomputable def tape (T : List ℤ) : Line := fun i =>
  if i < 0 then 0 else seq T i.toNat
lemma tape_out (T : List ℤ) (n : ℕ) :
    tape T (T.length+n : ℤ) = (k (S T n) : ℤ) := by
  simp only [tape,ite_eq_right (by omega : ¬ (T.length+n : ℤ) < 0)]
  rw [show (T.length+n : ℤ).toNat = T.length+n by omega,out]
lemma pos_time (ht : T.length ≤ t) : ∃ n : ℕ, t = (T.length+n : ℤ) :=
  ⟨(t-T.length).toNat,by omega⟩
lemma as_int {n r p : ℕ} (pos : 0 < p) (v : SuffixPow T n r p) :
    (r:ℤ)*p ≤ (T.length+n:ℤ) ∧ Power (tape T) (T.length+n : ℤ) r p := by
  have cast : (r:ℤ)*p = (↑(r*p:ℕ) : ℤ) := (Int.natCast_mul r p).symm
  have len := v.1
  refine ⟨by omega,by omega,?_⟩
  intro i lo hi
  have nn : 0 ≤ i := by omega
  have e := v.2 i.toNat (by omega) (by omega)
  simp only [tape,ite_eq_right (by omega : ¬ i < 0),ite_eq_right (by omega : ¬ i+(p:ℤ) < 0)]
  rwa [show (i+(p:ℤ)).toNat = i.toNat+p by omega]
lemma as_nat {n : ℕ} (pos : 0 < r) (len : r*p ≤ (T.length+n:ℤ))
    (w : Power (tape T) (T.length+n : ℤ) r p) : SuffixPow T n r.toNat p.toNat := by
  have pp := w.1
  have cast : (↑(r.toNat*p.toNat:ℕ) : ℤ) = r*p := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg pos.le,Int.toNat_of_nonneg pp.le]
  refine ⟨by omega,?_⟩
  intro i lo hi
  have e := w.2 i (by omega) (by omega)
  simp only [tape,ite_eq_right (by omega : ¬ (i:ℤ) < 0),
    ite_eq_right (by omega : ¬ (i:ℤ)+p < 0),Int.toNat_natCast] at e
  rwa [show ((i:ℤ)+p).toNat = i+p.toNat by omega] at e
lemma Prepared.force (_g : Prepared T M) (ht : T.length ≤ t) (pos : 0 < r)
    (fit : r*p ≤ t) (pow : Power (tape T) t r p) : r ≤ tape T t := by
  obtain ⟨n,rfl⟩ := pos_time ht
  have pp := pow.1
  have le := lower (by omega) (by omega) (as_nat pos fit pow)
  rw [tape_out]
  omega
lemma Prepared.localRule (g : Prepared T M) (ht : T.length ≤ t) :
    LocalRule (tape T) t T.length M := by
  refine ⟨?_,?_,fun r p hr le pow => g.force ht (by omega) (le.trans ht) pow⟩
  · obtain ⟨n,rfl⟩ := pos_time ht
    have b := g.bounds n
    unfold val at b
    rw [tape_out]
    omega
  · obtain ⟨n,rfl⟩ := pos_time ht
    rw [tape_out]
    intro hi
    obtain ⟨p,pos,w,len⟩ := highCube (n:=n) g.ne g.sh (by omega)
    refine ⟨p,(as_int pos w).2,?_⟩
    rw [← Int.natCast_mul]
    omega
lemma Prepared.history (g : Prepared T M) : History (tape T) T.length M := by
  have len := List.length_pos_iff.mpr g.ne
  refine ⟨by omega,fun i neg => by simp [tape,neg],fun _ ht => g.localRule ht,
    ?_,fun i p ht fit cu => g.force ht (by omega) fit cu,?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := pos_time hi
    obtain ⟨p,pos,w⟩ := witness g.ne (by decide : 1 ≤ 2) (g.bounds n).1
    exact ⟨p,(as_int pos w).2⟩
  · intro i hi hit
    obtain ⟨n,rfl⟩ := pos_time hi
    rw [tape_out] at hit
    obtain ⟨p,pos,w⟩ := witness (n:=n) g.ne (by decide : 1 ≤ 3) (by omega)
    exact ⟨p,as_int pos w⟩
lemma Prepared.window (g : Prepared T M) (late : 2*(T.length:ℤ) ≤ t) :
    Window (tape T) t T.length M := by
  intro z lo hi
  obtain ⟨j,l,u,e⟩ := g.win (t-2*T.length).toNat z.toNat (by omega) (by omega)
  refine ⟨T.length+j,by omega,by omega,?_⟩
  rw [tape_out,e]
  omega
end Orbit
section PreparedOrbits
variable {T : List ℤ} {M : ℕ}
theorem Orbit.Prepared.actual (g : Orbit.Prepared T M) :
    Actual (Orbit.tape T) T.length M := by
  have top := g.top
  exact ⟨g.history,by omega,fun _ _ _ late hr len pow =>
    g.force late (by omega) len pow,fun _ late => g.window late⟩
end PreparedOrbits
namespace Orbit
/-- Every escaping orbit has a tail with a recurrent maximum at least 3.
We restart just after a late 2 and keep *all* the old entries. Only the
outputs from the new origin onwards have to lie between 2 and M. -/
theorem prepare (L : List ℤ) (ne : L ≠ []) (never : ∀ i, k (S L i) ≠ 1) :
    ∃ T M, Prepared T M := by
  have lo (i : ℕ) : 2 ≤ val L i := by
    have := one_le_k (S_ne_nil ne i)
    have := never i
    unfold val
    omega
  obtain ⟨B,hB⟩ := boundSeed ne lo
  have allBounds (i : ℕ) := And.intro (lo i) (hB i)
  obtain ⟨M,N,high,tail⟩ := peak (val L) B hB
  obtain ⟨z,hz,ez⟩ := two ne allBounds N
  let T := S L (z+1)
  have ht : T ≠ [] := S_ne_nil ne _
  have same (i : ℕ) : k (S T i) = k (S L (z+1+i)) := congrArg k (shift L _ _)
  have bounds (i : ℕ) : 2 ≤ val T i ∧ val T i ≤ M := by
    unfold val
    rw [same]
    exact ⟨lo _,(tail _ (by omega : N ≤ z+1+i)).2⟩
  have big : 3 ≤ M := by
    by_contra! small
    have twos (i : ℕ) (hi : T.length ≤ i) : seq T i = 2 := by
      have b := bounds (i-T.length)
      unfold val at b
      rw [show i = T.length+(i-T.length) by omega, out]
      omega
    have cube : SuffixPow T 3 3 1 := by
      refine ⟨by omega,fun i a _ => ?_⟩
      rw [twos i (by omega),twos (i+1) (by omega)]
    have := lower (by decide) (by decide) cube
    have b := bounds 3
    unfold val at b
    omega
  exact ⟨T,M,ht,big,bounds,windows ht bounds (transfer same high),
    shortAfter (windows ne allBounds high) (by omega) z ez⟩
end Orbit
end OMA.CurlingProof
