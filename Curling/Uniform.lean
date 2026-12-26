module

public import Curling.Termination

public section

/-!
# One bound for a fixed seed length

A relabelling using entries from 2 through n+1 preserves all outputs up to the first one. The final uniform bound also needs termination for each representative.

Proof credit: @Qwert-ly.
-/

namespace Arxiv.«0912.2382»
namespace UniformSeeds

open OMA.CurlingProof.Orbit

/- At a cut before the first 1, every earlier output was a seed letter.
The last symbol of a square also occurs one period earlier. -/

private lemma previous {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i ≤ t, k (S L i) ≠ 1) (j : ℕ) (bound : j < L.length+t) :
    seq L j ∈ L := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases front : j < L.length
    · rw [seq, dite_eq_left front]
      exact List.getElem_mem front
    let i := j+1-L.length
    have endp : L.length+i = j+1 := by dsimp [i]; omega
    have ge := one_le_k (S_ne_nil ne i)
    have nz := alive i (by omega)
    obtain ⟨p, pp, fit, eq⟩ := witness (n := i) (r := 2) ne (by omega) (by omega)
    have same := eq (j-p) (by omega) (by omega)
    rw [show j-p+p = j by omega] at same
    rw [← same]
    exact ih _ (by omega) (by omega)

/- Count the places occupied by a fixed symbol, and all the distinct symbols.
Only one place needs to be counted twice. -/

private lemma count_card (x : ℤ) (L : List ℤ) :
    L.count x + L.toFinset.card ≤ L.length + 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.count_cons, List.toFinset_cons, List.length_cons]
    by_cases eq : a = x
    · subst a
      by_cases mem : x ∈ L
      · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr mem)]
        split <;> omega
      have z : L.count x = 0 := List.count_eq_zero.mpr mem
      have short := List.toFinset_card_le L
      have single := Finset.card_insert_le x L.toFinset
      split <;> omega
    rw [ite_eq_right (by simpa only [beq_iff_eq] using eq)]
    have := Finset.card_insert_le a L.toFinset
    omega

private lemma at_start (L : List ℤ) (i : ℕ) : L <+: S L i := by
  induction i with
  | zero => exact ⟨[], List.append_nil _⟩
  | succ i ih => exact ih.trans (List.prefix_append _ _)

/- If all r copies start in the seed, their first letters give r positions
of a single symbol in that seed. -/

private lemma seed_copies {L : List ℤ} {i r p : ℕ}
    (pos : 0 < p) (many : 1 ≤ r) (early : i < p) (pow : SuffixPow L i r p) :
    r + L.toFinset.card ≤ L.length + 1 := by
  obtain ⟨X,Y,len,e⟩ := (hasPower_iff_periodic L i r p pos many).mpr pow
  cases Y with
  | nil => simp at len; omega
  | cons x Y =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    let U := X ++ (List.replicate m (x::Y)).flatten ++ [x]
    have dec : S L i = U ++ Y := by
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton]
      simp only [U, List.append_assoc, List.singleton_append]
    have size := S_length L i
    rw [dec, List.length_append] at size
    rw [List.length_cons] at len
    have sub : U <+: L :=
      List.prefix_of_prefix_length_le (show U <+: S L i from ⟨Y, dec.symm⟩)
        (at_start L i) (by omega)
    have c := List.Sublist.count_le x sub.sublist
    have d : m ≤ m * (x::Y).count x :=
      Nat.le_mul_of_pos_right m (List.count_pos_iff.mpr (by simp))
    unfold U at c
    rw [List.count_append, List.count_append, List.count_flatten, List.map_replicate,
      List.sum_replicate_nat, show List.count x [x] = 1 by simp] at c
    have := count_card x L
    omega

/-- The distinct seed symbols outside the interval from 2 to r-1. -/
private def extra (L : List ℤ) (r : ℕ) : Finset ℤ :=
  L.toFinset.filter fun x => x < 2 ∨ (r : ℤ) ≤ x

private def cost (L : List ℤ) (r : ℕ) := r + (extra L r).card

private lemma cost_up (L : List ℤ) (r : ℕ) : cost L r ≤ cost L (r+1) := by
  have sub : extra L r ⊆ insert (r : ℤ) (extra L (r+1)) := by
    intro x m
    simp only [extra, Finset.mem_insert, Finset.mem_filter] at *
    by_cases e : x = (r : ℤ)
    · exact Or.inl e
    exact Or.inr ⟨m.1, by omega⟩
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  unfold cost
  omega

private lemma monotone_cost (L : List ℤ) {s r : ℕ} (h : s ≤ r) : cost L s ≤ cost L r := by
  induction r, h using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih => exact ih.trans (cost_up L r)

private lemma named {L : List ℤ} {s : ℕ} (big : 2 ≤ s) (mem : (s : ℤ) ∈ L) :
    cost L (s+1) ≤ cost L s := by
  have sub : insert (s : ℤ) (extra L (s+1)) ⊆ extra L s := by
    intro x m
    simp only [extra, Finset.mem_filter, List.mem_toFinset, Finset.mem_insert] at m ⊢
    rcases m with rfl|⟨m,e⟩
    · exact ⟨mem, Or.inr le_rfl⟩
    exact ⟨m, by omega⟩
  have miss : (s : ℤ) ∉ extra L (s+1) := by
    intro m
    have := (Finset.mem_filter.mp m).2
    omega
  have d := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem miss] at d
  unfold cost
  omega

/- If the last copy starts in the generated part, then that earlier cut
already had at least r-1 copies. Its output s was in the seed. Therefore
increasing the count from s to s+1 does not increase the cost. -/

private lemma budget {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i ≤ t, k (S L i) ≠ 1) : cost L (k (S L t)) ≤ L.length+1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let r := k (S L t)
    have r1 : 1 ≤ r := one_le_k (S_ne_nil ne t)
    have not1 : r ≠ 1 := alive _ le_rfl
    obtain ⟨p, pp, pow⟩ := witness (n := t) ne r1 le_rfl
    by_cases early : t < p
    · have a := seed_copies pp r1 early pow
      have le : (extra L r).card ≤ L.toFinset.card := Finset.card_filter_le _ _
      change r + (extra L r).card ≤ L.length+1
      omega
    let i := t-p
    have ti : i+p = t := by dsimp [i]; omega
    have hi : i < t := by omega
    have pow' : SuffixPow L i (r-1) p := by
      have fit := pow.1
      rw [SuffixPow, Nat.sub_mul, one_mul]
      exact ⟨by omega, fun j lo up => pow.2 j (by omega) (by omega)⟩
    have value : r-1 ≤ k (S L i) := lower pp (by omega) pow'
    have hit := previous ne t alive (L.length+i) (by omega)
    rw [out] at hit
    have nz := alive i hi.le
    have pos := one_le_k (S_ne_nil ne i)
    exact (monotone_cost L (show r ≤ k (S L i)+1 by omega)).trans
      ((named (by omega) hit).trans (ih i hi (fun j le => alive j (le.trans hi.le))))

/-- The bound n+1 on outputs through the first one holds for arbitrary integer letters. -/
theorem output_bound {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i < t, k (S L i) ≠ 1) : k (S L t) ≤ L.length+1 := by
  by_cases fin : k (S L t) = 1
  · omega
  have b := budget ne t (fun i hi => by
    rcases hi.eq_or_lt with rfl|lt
    · exact fin
    exact alive i lt)
  unfold cost at b
  omega

private lemma constant_count (n : ℕ) (x : ℤ) : k (List.replicate n x) = n := by
  apply le_antisymm
  · simpa only [List.length_replicate] using k_le_length (List.replicate n x)
  apply le_csSup (bddAbove_exponents _)
  refine ⟨[], [x], by simp, ?_⟩
  simp only [List.nil_append]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]; rfl

/-- For n at least two the seed consisting of n copies of n attains the bound. -/
theorem bound_sharp (n : ℕ) (hn : 2 ≤ n) :
    let L := List.replicate n (n : ℤ)
    k L = n ∧ k (S L 1) = n+1 ∧ k (S L 2) = 1 := by
  intro L
  have first : k L = n := constant_count _ _
  have second : k (S L 1) = n+1 := by
    change k (L ++ [(k L : ℤ)]) = n+1
    rw [first]
    unfold L
    rw [← List.replicate_succ', constant_count]
  refine ⟨first, second, ?_⟩
  by_contra last
  have ne : L ≠ [] := List.length_pos_iff.mp (by simp only [L,List.length_replicate]; omega)
  have avoid (i : ℕ) (le : i ≤ 2) : k (S L i) ≠ 1 := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
    · change k L ≠ 1
      omega
    · omega
    exact last
  have h := previous ne 2 avoid (L.length+1) (by omega)
  rw [out, second] at h
  have := (List.mem_replicate.mp h).2
  omega

private lemma choose_peak {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i < t, k (S L i) ≠ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ cost L r ≤ L.length+1 ∧ ∀ i < t, k (S L i) ≤ r := by
  induction t with
  | zero =>
    refine ⟨1, le_rfl, ?_, by simp⟩
    have b : (extra L 1).card ≤ L.toFinset.card := Finset.card_filter_le _ _
    have := List.toFinset_card_le L
    unfold cost
    omega
  | succ t ih =>
    obtain ⟨r, pos, fit, prev⟩ := ih (fun i lt => alive i (by omega))
    by_cases hit : k (S L t) ≤ r
    · refine ⟨r, pos, fit, ?_⟩
      intro i lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|less
      · exact hit
      exact prev i less
    refine ⟨k (S L t), by omega, budget ne t (fun i le => alive i (by omega)), ?_⟩
    intro i lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|less
    · exact le_rfl
    exact (prev i less).trans (by omega)

private lemma mapped_nonempty {L : List ℤ} (h : L ≠ []) (f : ℤ → ℤ) : L.map f ≠ [] :=
  fun e => h (List.map_eq_nil_iff.mp e)

private lemma mapped_lower {L : List ℤ} (h : L ≠ []) (f : ℤ → ℤ) : k L ≤ k (L.map f) := by
  obtain ⟨X, Y, hy, eq⟩ := k_attained h
  apply le_csSup (bddAbove_exponents (L.map f))
  refine ⟨X.map f, Y.map f, mapped_nonempty hy f, ?_⟩
  simpa only [List.map_append, List.map_flatten, List.map_replicate] using
    congrArg (List.map f) eq

private lemma mapped_equal {L : List ℤ} (h : L ≠ []) (f g : ℤ → ℤ)
    (inv : ∀ x ∈ L, g (f x) = x) : k (L.map f) = k L := by
  have e : (L.map f).map g = L := by
    rw [List.map_map]
    have m : L.map (g ∘ f) = L.map id := List.map_congr_left inv
    simpa only [List.map_id_fun, id_eq] using m
  have u := mapped_lower (mapped_nonempty h f) g
  rw [e] at u
  exact le_antisymm u (mapped_lower h f)

private lemma same_prefix {L : List ℤ} (h : L ≠ []) (f g : ℤ → ℤ)
    (inv : ∀ x ∈ L, g (f x) = x) (t : ℕ)
    (small : ∀ j < t, f (k (S L j)) = k (S L j) ∧ g (k (S L j)) = k (S L j)) (i : ℕ) (le : i ≤ t) :
    k (S (L.map f) i) = k (S L i) := by
  have aux (r : ℕ) (lr : r ≤ t) : S (L.map f) r = (S L r).map f ∧
      ∀ x ∈ S L r, g (f x) = x := by
    induction r with
    | zero => exact ⟨rfl, inv⟩
    | succ r ih =>
      obtain ⟨e, hi⟩ := ih (by omega)
      have c : k (S (L.map f) r) = k (S L r) := by
        rw [e, mapped_equal (S_ne_nil h r) f g hi]
      obtain ⟨a, b⟩ := small r (by omega)
      constructor
      · change S (L.map f) r ++ [(k (S (L.map f) r) : ℤ)] =
          (S L r ++ [(k (S L r) : ℤ)]).map f
        rw [c, e, List.map_append, List.map_cons, List.map_nil, a]
      · intro x hx
        simp only [S, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hi _ hx
        exact (congrArg g a).trans b
  obtain ⟨e, u⟩ := aux i le
  rw [e, mapped_equal (S_ne_nil h i) f g u]

/- The representatives of letters outside the output range occupy the
remaining places above r. The inverse need only work on the image. -/

private def encode (r : ℕ) (A : List ℤ) (x : ℤ) : ℤ :=
  if x ∈ A then (r : ℤ) + 1 + A.idxOf x else x

private def decode (r : ℕ) (A : List ℤ) (y : ℤ) : ℤ :=
  if (r : ℤ) < y then A[(y-r-1).toNat]?.getD 0 else y

private lemma inverse (r : ℕ) (A : List ℤ) (x : ℤ) (e : x ∈ A ∨ x ≤ (r : ℤ)) :
    decode r A (encode r A x) = x := by
  unfold encode decode
  split
  next hx =>
    rw [ite_eq_left (by omega), show ((r : ℤ)+1+A.idxOf x-r-1).toNat = A.idxOf x by omega,
      List.getElem?_idxOf hx]
    rfl
  next hx => exact ite_eq_right (not_lt.mpr (e.resolve_left hx))

/-- The length alone bounds the alphabet needed for any initial trajectory up to
and including its first output of one. No termination result is used here. -/
theorem finite_trace {L : List ℤ} (ne : L ≠ []) (t : ℕ)
    (alive : ∀ i < t, k (S L i) ≠ 1) :
    ∃ R : List ℤ, R.length = L.length ∧ (∀ x ∈ R, 2 ≤ x ∧ x ≤ (L.length : ℤ)+1) ∧
      ∀ i ≤ t, k (S R i) = k (S L i) := by
  obtain ⟨r, pos, good, bound⟩ := choose_peak ne t alive
  let A := (extra L (r+1)).toList
  have mem (x : ℤ) : x ∈ A ↔ x ∈ L ∧ (x < 2 ∨ ((r+1 : ℕ) : ℤ) ≤ x) := by
    simp only [A, Finset.mem_toList, extra, Finset.mem_filter, List.mem_toFinset]
  have size : r + A.length ≤ L.length+1 := by
    rw [show A.length = (extra L (r+1)).card from Finset.length_toList _]
    have le := Finset.card_le_card (show extra L (r+1) ⊆ extra L r by
      intro x m
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1, by
        have := (Finset.mem_filter.mp m).2
        omega⟩)
    unfold cost at good
    omega
  refine ⟨L.map (encode r A), by simp, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    unfold encode
    split
    next h =>
      have le := List.idxOf_lt_length_iff.mpr h
      omega
    next h =>
      have h' : ¬ (x < 2 ∨ ((r+1 : ℕ) : ℤ) ≤ x) := fun a => h ((mem x).mpr ⟨hx,a⟩)
      omega
  have inv (x : ℤ) (hx : x ∈ L) : decode r A (encode r A x) = x := by
    apply inverse
    by_cases v : x ≤ r
    · exact Or.inr v
    exact Or.inl ((mem x).mpr ⟨hx, Or.inr (by omega)⟩)
  apply same_prefix ne (encode r A) (decode r A) inv t
  intro j lt
  have big := one_le_k (S_ne_nil ne j)
  have a := alive j lt
  have b := bound j lt
  have miss : (k (S L j) : ℤ) ∉ A := by
    intro h
    have := ((mem _).mp h).2
    omega
  exact ⟨ite_eq_right miss, ite_eq_right (by omega)⟩

/-- For every horizon, testing all length-n integer seeds is equivalent to
testing the n-letter alphabet from 2 to n+1. -/
theorem finite_test (n t : ℕ) :
    (∀ L : List ℤ, L.length = n → L ≠ [] → ∃ i ≤ t, k (S L i) = 1) ↔
    (∀ L : List ℤ, L.length = n → L ≠ [] →
      (∀ x ∈ L, 2 ≤ x ∧ x ≤ (n : ℤ)+1) → ∃ i ≤ t, k (S L i) = 1) := by
  refine ⟨fun h L l e _ => h L l e, ?_⟩
  intro h L len ne
  by_contra! miss
  obtain ⟨R, eq, range, same⟩ := finite_trace ne t (fun i lt => miss i lt.le)
  have rne : R ≠ [] := List.length_pos_iff.mp (by rw [eq]; exact List.length_pos_iff.mpr ne)
  rw [len] at range
  obtain ⟨i, hi, hit⟩ := h R (eq.trans len) rne range
  exact miss i hi ((same i hi).symm.trans hit)

private def alphabet (n : ℕ) : Finset ℤ :=
  (Finset.range n).image fun j : ℕ => (j : ℤ) + 2

private def words (A : Finset ℤ) : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | n+1 => A.biUnion fun a => (words A n).image (List.cons a)

private lemma in_words (A : Finset ℤ) (L : List ℤ) (mem : ∀ a ∈ L, a ∈ A) :
    L ∈ words A L.length := by
  induction L with
  | nil => simp [words]
  | cons a L ih =>
    rw [List.length_cons, words]
    exact Finset.mem_biUnion.mpr ⟨a, mem _ (by simp),
      Finset.mem_image.mpr ⟨L, ih (fun x hx => mem x (List.mem_cons_of_mem _ hx)), rfl⟩⟩

private def Hit (L : List ℤ) (u : ℕ) : Prop := ∃ j ≤ u, k (S L j) = 1

private lemma Hit.extend {L : List ℤ} {u v : ℕ} (h : Hit L u) (le : u ≤ v) : Hit L v := by
  obtain ⟨j, a, b⟩ := h
  exact ⟨j, a.trans le, b⟩

private lemma finite_bound (F : Finset (List ℤ)) : ∃ u, ∀ L ∈ F, L ≠ [] → Hit L u := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert L F _ ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases e : L = []
    · refine ⟨u, ?_⟩
      intro X mem ne
      rcases Finset.mem_insert.mp mem with eq | h
      · exact (ne (eq.trans e)).elim
      exact hu X h ne
    obtain ⟨j, m⟩ := curling_number_conjecture L e
    refine ⟨max j u, ?_⟩
    intro X mem ne
    rcases Finset.mem_insert.mp mem with rfl | h
    · exact ⟨j, le_max_left _ _, m⟩
    exact (hu X h ne).extend (le_max_right _ _)

/-- There is a single stopping bound for a fixed seed length, with no bound on its entries. -/
theorem uniform_by_length (n : ℕ) :
    ∃ u, ∀ L : List ℤ, L.length = n → L ≠ [] → ∃ i ≤ u, k (S L i) = 1 := by
  obtain ⟨u, hu⟩ := finite_bound (words (alphabet n) n)
  refine ⟨u, (finite_test n u).mpr ?_⟩
  intro L len ne box
  apply hu L _ ne
  rw [← len] at box ⊢
  apply in_words
  intro x hx
  obtain ⟨lo,hi⟩ := box x hx
  unfold alphabet
  exact Finset.mem_image.mpr ⟨(x-2).toNat, Finset.mem_range.mpr (by omega), by omega⟩

/-- For every cutoff there is a finite window that works simultaneously for all seeds of length n. -/
theorem uniform_return (n N : ℕ) :
    ∃ b, ∀ L : List ℤ, L.length = n → L ≠ [] →
      ∃ i, N ≤ i ∧ i ≤ b ∧ k (S L i) = 1 := by
  obtain ⟨u, hu⟩ := uniform_by_length (n+N)
  refine ⟨N+u, ?_⟩
  intro L len ne
  obtain ⟨j, le, hit⟩ := hu (S L N) (by rw [S_length, len]) (S_ne_nil ne N)
  rw [OMA.CurlingProof.Orbit.shift] at hit
  exact ⟨N+j, by omega, by omega, hit⟩

end UniformSeeds
end Arxiv.«0912.2382»
