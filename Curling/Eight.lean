/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Curling.Orbit

public section

/-!
# The sharp eight-entry bound

A finite calculation on equality classes covers all integer inputs, not just binary seeds. It uses the common orbit API but does not assume the general termination theorem.

Proof credit: @Qwert-ly.
-/

/-
# A certified finite search for the largest waiting time

A word is stored as a list of equality classes packed in a natural number.
It uses one base-sixteen digit per position, with the most recent at the
low end. An initial letter either joins a class or starts the next one.
We remember how the classes assigned to earlier outputs correspond to
their actual values. A new output needs to be tried only in compatible
classes. If it starts a new class, the next output is necessarily one.
-/

namespace Arxiv.«0912.2382».Search

open OMA.CurlingProof.Orbit

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allBelow f n

private def anyBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => f n || anyBelow f n

private def code (m s i : ℕ) := s / 16^(m-1-i) % 16

private def copies (m s r p : ℕ) : Bool :=
  allBelow (fun j => code m s (m-r*p+j) == code m s (m-r*p+j+p)) ((r-1)*p)

private def found (m s r : ℕ) : Bool :=
  anyBelow (fun i => copies m s r (i+1)) (m/r)

private def largest (m s : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | f+1, r => if found m s (r+1) then largest m s f (r+1) else r

private def compatible (v z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (a,b) :: h => ((a == v) == (b == z)) && compatible v z h

private def survivesTest (m s c : ℕ) (h : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => !(found m s 2)
  | f+1 =>
    let v := largest m s m 1
    v == 1 || allBelow (fun z => !(compatible v z h) ||
      survivesTest (m+1) (16*s+z) c ((v,z)::h) f) c

/-- Evaluate the complete search, first filling the seed with d unassigned places,
then allowing t extensions. The remaining parameters store the prefix length,
its packed digits and its number of classes. -/
def checkTree (t m s c : ℕ) : ℕ → Bool
  | 0 => survivesTest m s c [] t
  | d+1 => allBelow (fun z => checkTree t (m+1) (16*s+z) (max c (z+1)) d) (c+1)

private lemma all_iff (f : ℕ → Bool) (n : ℕ) :
    allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun ⟨a,b⟩ i h => ?_, fun h => ⟨h n (by omega), fun i lt => h i (by omega)⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · rwa [eq]
    exact b i lt

private lemma any_iff (f : ℕ → Bool) (n : ℕ) :
    anyBelow f n = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    rw [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (e|⟨i,hi,hit⟩)
      · exact ⟨n,by omega,e⟩
      exact ⟨i,by omega,hit⟩
    rintro ⟨i,hi,hit⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · exact Or.inl (eq ▸ hit)
    exact Or.inr ⟨i,lt,hit⟩

private structure Rep (L : List ℤ) (m s c : ℕ) : Prop where
  bound : ∀ i < m, code m s i < c
  eq : ∀ i < m, ∀ j < m, code m s i = code m s j ↔ seq L i = seq L j

variable {L : List ℤ} {m s c z t d r p : ℕ}

private lemma past (z16 : z < 16) (i : ℕ) (lt : i < m) :
    code (m+1) (16*s+z) i = code m s i := by
  unfold code
  rw [show m+1-1-i = m-1-i+1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
    show (16*s+z)/16 = s by omega]

private lemma newest (z16 : z < 16) : code (m+1) (16*s+z) m = z := by
  unfold code
  rw [show m+1-1-m = 0 by omega, pow_zero, Nat.div_one]
  omega

private lemma Rep.extend (rep : Rep L m s c) (z16 : z < 16)
    (fit : z < d) (le : c ≤ d)
    (link : ∀ i < m, code m s i = z ↔ seq L i = seq L m) :
    Rep L (m+1) (16*s+z) d := by
  constructor
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
    · rwa [e,newest z16]
    rw [past z16 i lt]
    exact (rep.bound i lt).trans_le le
  intro i hi j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
  · rw [e,newest z16]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|l
    · rw [h,newest z16]
      simp
    rw [past z16 j l, eq_comm, link j l, eq_comm]
  rw [past z16 i lt]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|l
  · rw [h,newest z16]
    exact link i lt
  rw [past z16 j l]
  exact rep.eq i lt j l

private lemma copies_iff (rep : Rep L (L.length+t) s c) (hr : 1 ≤ r)
    (fit : r*p ≤ L.length+t) :
    copies (L.length+t) s r p = true ↔ SuffixPow L t r p := by
  have le : p ≤ r*p := Nat.le_mul_of_pos_left p hr
  unfold copies SuffixPow Per
  rw [all_iff, Nat.sub_mul, one_mul]
  constructor
  · intro h
    refine ⟨fit,?_⟩
    intro i lo hi
    have e := h (i-(L.length+t-r*p)) (by omega)
    rw [beq_iff_eq,show L.length+t-r*p+(i-(L.length+t-r*p)) = i by omega] at e
    exact (rep.eq i (by omega) (i+p) hi).mp e
  rintro ⟨_,h⟩ j hj
  rw [beq_iff_eq]
  exact (rep.eq _ (by omega) _ (by omega)).mpr (h _ (by omega) (by omega))

private lemma found_iff (ne : L ≠ []) (rep : Rep L (L.length+t) s c)
    (hr : 1 ≤ r) : found (L.length+t) s r = true ↔ r ≤ k (S L t) := by
  rw [found, any_iff]
  constructor
  · rintro ⟨i, lt, h⟩
    have fit : r*(i+1) ≤ L.length+t := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hr).mp lt
    exact lower (Nat.succ_pos _) hr ((copies_iff rep hr fit).mp h)
  intro h
  obtain ⟨p, pp, a⟩ := witness ne hr h
  refine ⟨p-1, ?_, ?_⟩
  · change p-1+1 ≤ _
    rw [Nat.sub_add_cancel pp, Nat.le_div_iff_mul_le hr, Nat.mul_comm]
    exact a.1
  rw [Nat.sub_add_cancel pp]
  exact (copies_iff rep hr a.1).mpr a

private lemma exact_largest (ne : L ≠ []) (rep : Rep L (L.length+t) s c)
    (f : ℕ) (hr : 1 ≤ r) (lo : r ≤ k (S L t)) (hi : k (S L t) ≤ r+f) :
    largest (L.length+t) s f r = k (S L t) := by
  induction f generalizing r with
  | zero => rw [largest]; omega
  | succ f ih =>
    rw [largest]
    split
    next h =>
      have := (found_iff ne rep (Nat.succ_pos r)).mp h
      exact ih (by omega) this (by omega)
    next h =>
      have : ¬ r+1 ≤ k (S L t) := mt (found_iff ne rep (Nat.succ_pos r)).mpr h
      omega

private def Matches (L : List ℤ) (m s : ℕ) (h : List (ℕ × ℕ)) :=
  ∀ a b, (a,b) ∈ h → ∃ i < m, seq L i = (a : ℤ) ∧ code m s i = b

private lemma matches_next {h : List (ℕ × ℕ)} (prior : Matches L m s h)
    (letter : seq L m = (r : ℤ)) (z16 : z < 16) :
    Matches L (m+1) (16*s+z) ((r,z)::h) := by
  intro a b mem
  rcases List.mem_cons.mp mem with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨m,by omega, letter, newest z16⟩
  obtain ⟨i,lt,v,w⟩ := prior a b e
  exact ⟨i,by omega,v,by rw [past z16 i lt,w]⟩

private lemma valid_choice {h : List (ℕ × ℕ)} (prior : Matches L m s h)
    (letter : seq L m = (r : ℤ))
    (link : ∀ i < m, code m s i = z ↔ seq L i = seq L m) :
    compatible r z h = true := by
  induction h with
  | nil => rfl
  | cons ab h ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨i,lt,v,w⟩ := prior a b (by simp)
    have same := link i lt
    rw [w,v,letter, Int.ofNat_inj] at same
    rw [compatible, Bool.and_eq_true]
    refine ⟨?_, ih (fun u y e => prior u y (List.mem_cons_of_mem _ e))⟩
    by_cases e : b = z
    · simp [e,same.mp e]
    have f : a ≠ r := mt same.mpr e
    simp [e,f]

/- If the next cut still has a square, its last letter occurred earlier.
This lets us restrict the search to the seed classes. -/

private lemma seen_again (ne : L ≠ [])
    (avoid : k (S L (t+1)) ≠ 1) :
    ∃ j < L.length+t, seq L j = seq L (L.length+t) := by
  have pos := one_le_k (S_ne_nil ne (t+1))
  obtain ⟨p, pp, fit, eq⟩ := witness (n := t+1) (r := 2) ne (by omega) (by omega)
  have e := eq (L.length+t-p) (by omega) (by omega)
  rw [show L.length+t-p+p = L.length+t by omega] at e
  exact ⟨_,by omega,e⟩

private lemma impossible (ne : L ≠ []) (c16 : c ≤ 16) (f : ℕ)
    (rep : Rep L (L.length+t) s c) {h : List (ℕ × ℕ)} (prior : Matches L (L.length+t) s h)
    (clear : survivesTest (L.length+t) s c h f = true)
    (avoid : ∀ i ≤ t+f, k (S L i) ≠ 1) : False := by
  induction f generalizing t s h with
  | zero =>
    have a := one_le_k (S_ne_nil ne t)
    have nz := avoid t (by omega)
    have yes := (found_iff ne rep (by omega : 1 ≤ 2)).mpr (by omega)
    rw [survivesTest,yes] at clear
    contradiction
  | succ f ih =>
    have pos := one_le_k (S_ne_nil ne t)
    have nz := avoid t (by omega)
    have lim := k_le_length (S L t)
    rw [S_length] at lim
    have best := exact_largest ne rep (L.length+t) le_rfl pos (by omega)
    obtain ⟨j,lt,e⟩ := seen_again (t := t) ne (avoid _ (by omega))
    let z := code (L.length+t) s j
    have zc : z < c := rep.bound j lt
    have z16 : z < 16 := by omega
    have link (i : ℕ) (hi : i < L.length+t) :
        code (L.length+t) s i = z ↔ seq L i = seq L (L.length+t) := by
      unfold z
      rw [rep.eq i hi j lt,e]
    have use := valid_choice prior (out L t) link
    simp only [survivesTest,best,Bool.or_eq_true,beq_iff_eq,all_iff] at clear
    have pass := clear.resolve_left nz z zc
    rw [use] at pass
    have nextRep := rep.extend z16 zc le_rfl link
    have nextH := matches_next prior (out L t) z16
    rw [Nat.add_assoc] at nextRep nextH
    have good : survivesTest (L.length+t+1) (16*s+z) c ((k (S L t),z)::h) f = true := by
      simpa using pass
    rw [Nat.add_assoc] at good
    exact ih nextRep nextH good (fun i le => avoid i (by omega))

private lemma fill (ne : L ≠ []) (len : L.length ≤ 16) (count : c ≤ m)
    (rep : Rep L m s c) (size : m+d = L.length) (clear : checkTree t m s c d = true) :
    ∃ i ≤ t, k (S L i) = 1 := by
  induction d generalizing m s c with
  | zero =>
    rw [Nat.add_zero] at size
    subst m
    rw [checkTree] at clear
    by_contra! bad
    exact impossible (s := s) (t := 0) (c := c) ne (by omega) t rep
      (h := []) (by intro a b h; simp at h) clear (fun i hi => bad i (by omega))
  | succ d ih =>
    have choose : ∃ z ≤ c, ∀ i < m, code m s i = z ↔ seq L i = seq L m := by
      by_cases hit : ∃ j < m, seq L j = seq L m
      · obtain ⟨j,lt,e⟩ := hit
        refine ⟨_,(rep.bound j lt).le, ?_⟩
        intro i hi
        rw [rep.eq i hi j lt,e]
      refine ⟨c,le_rfl,?_⟩
      intro i hi
      exact ⟨fun e => ((rep.bound i hi).ne e).elim,fun e => (hit ⟨i,hi,e⟩).elim⟩
    obtain ⟨z,zc,link⟩ := choose
    have ext := rep.extend (z := z) (d := max c (z+1)) (by omega) (by omega) (by omega) link
    rw [checkTree, all_iff] at clear
    exact ih (by omega) ext (by omega) (clear z (by omega))

/-- A positive certificate gives a uniform upper bound for all integer seeds. -/
theorem certified {n t : ℕ} (len : n ≤ 16) (yes : checkTree t 0 0 0 n = true)
    (L : List ℤ) (le : L.length = n) (ne : L ≠ []) : ∃ i ≤ t, k (S L i) = 1 := by
  exact fill (d := n) (m := 0) (c := 0) (s := 0) ne (by omega) le_rfl
    ⟨by intro i hi; omega, by intro i hi; omega⟩ (by omega) yes

/- The lower bound uses literal small digits in a supplied witness. -/

private def spelled (L : List ℤ) (s : ℕ) : Bool :=
  allBelow (fun i => some (code L.length s i : ℤ) == L[i]?) L.length

private def lasts (m s : ℕ) : ℕ → Bool
  | 0 => true
  | f+1 =>
    let v := largest m s m 1
    decide (v ≠ 1 ∧ v < 16) && lasts (m+1) (16*s+v) f

private lemma lower_time (ne : L ≠ []) (d : ℕ)
    (literal : ∀ i < L.length+t, (code (L.length+t) s i : ℤ) = seq L i)
    (keep : lasts (L.length+t) s d = true) :
    ∀ j < d, k (S L (t+j)) ≠ 1 := by
  induction d generalizing s t with
  | zero => simp
  | succ d ih =>
    have rep : Rep L (L.length+t) s 16 := by
      constructor
      · intro i _
        exact Nat.mod_lt _ (by decide)
      intro i hi j hj
      rw [← literal i hi, ← literal j hj, Int.ofNat_inj]
    have lim := k_le_length (S L t)
    rw [S_length] at lim
    have pos := one_le_k (S_ne_nil ne t)
    have best := exact_largest ne rep (L.length+t) le_rfl pos (by omega)
    simp only [lasts, best, Bool.and_eq_true, decide_eq_true_eq] at keep
    obtain ⟨⟨nz,lo⟩, nextStep⟩ := keep
    rintro (_|j) hj
    · exact nz
    have exactNext (i : ℕ) (hi : i < L.length+t+1) :
        (code (L.length+t+1) (16*s+k (S L t)) i : ℤ) = seq L i := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
      · rw [e,newest lo,out]
      rw [past lo i lt,literal i lt]
    rw [Nat.add_assoc] at exactNext nextStep
    rw [show t+j.succ = t+1+j by omega]
    exact ih exactNext nextStep j (by omega)

/-- Every length-n integer seed takes at most d extensions to reach 1.
A seed using only 2 and 3 needs all d extensions. -/
def Sharp (n d : ℕ) : Prop :=
  (∀ L : List ℤ, L.length = n → ∃ i ≤ d, k (S L i) = 1) ∧
    ∃ L : List ℤ, L.length = n ∧ (∀ x ∈ L, x = 2 ∨ x = 3) ∧
      k (S L d) = 1 ∧ ∀ j < d, k (S L j) ≠ 1

/-- Pair the finite upper-bound calculation with a checkable example. -/
private theorem exact_of_checks {n d : ℕ} (hn : 0 < n) (small : n ≤ 16)
    (upper : checkTree d 0 0 0 n = true) (L : List ℤ) (len : L.length = n)
    (binary : ∀ x ∈ L, x = 2 ∨ x = 3) (s : ℕ)
    (start : spelled L s = true) (time : lasts L.length s d = true) :
    Sharp n d := by
  have cap (R : List ℤ) (h : R.length = n) : ∃ i ≤ d, k (S R i) = 1 :=
    certified small upper R h (List.length_pos_iff.mp (by omega))
  have ne : L ≠ [] := List.length_pos_iff.mp (by omega)
  have lit (i : ℕ) (hi : i < L.length) : (code L.length s i : ℤ) = seq L i := by
    rw [spelled,all_iff] at start
    have h := start i hi
    rw [beq_iff_eq,List.getElem?_eq_getElem hi,Option.some.injEq] at h
    rw [seq,dite_eq_left hi,h]
  have low (j : ℕ) (hj : j < d) : k (S L j) ≠ 1 := by
    have h := lower_time (s := s) (t := 0) ne d lit time j hj
    rwa [Nat.zero_add] at h
  refine ⟨cap,L,len,binary,?_,low⟩
  obtain ⟨i,le,hit⟩ := cap L len
  have : i = d := le.eq_or_lt.resolve_right (fun lt => low i lt hit)
  rwa [← this]

end Arxiv.«0912.2382».Search

namespace Arxiv.«0912.2382».Search

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The maximum wait at length 1 is 0, witnessed by 2. -/
theorem length1 : Sharp 1 0 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2] rfl (by simp) 0x2 (by decide +kernel) (by decide +kernel)

/-- The maximum wait at length 2 is 2, witnessed by 22. -/
theorem length2 : Sharp 2 2 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,2] rfl (by simp) 0x22 (by decide +kernel) (by decide +kernel)

/-- The maximum wait at length 3 is 2, witnessed by 322. -/
theorem length3 : Sharp 3 2 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [3,2,2] rfl (by simp) 0x322 (by decide +kernel) (by decide +kernel)

/-- The maximum wait at length 4 is 4, witnessed by 2323. -/
theorem length4 : Sharp 4 4 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,3,2,3] rfl (by simp) 0x2323 (by decide +kernel) (by decide +kernel)

/-- The maximum wait at length 5 is 4, witnessed by 22323. -/
theorem length5 : Sharp 5 4 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,2,3,2,3] rfl (by simp) 0x22323 (by decide +kernel) (by decide +kernel)

/-- The maximum wait at length 6 is 8, witnessed by 222322. -/
theorem length6 : Sharp 6 8 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,2,2,3,2,2] rfl (by simp) 0x222322 (by decide +kernel) (by decide +kernel)

end Arxiv.«0912.2382».Search

namespace Arxiv.«0912.2382».Search

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The maximum wait at length 7 is 8, witnessed by 2222322. -/
theorem length7 : Sharp 7 8 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,2,2,2,3,2,2] rfl (by simp) 0x2222322 (by decide +kernel) (by decide +kernel)

end Arxiv.«0912.2382».Search

namespace Arxiv.«0912.2382».Search

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The maximum wait at length 8 is 58, witnessed by 23222323. -/
theorem length8 : Sharp 8 58 :=
  exact_of_checks (by decide) (by decide) (by decide +kernel)
    [2,3,2,2,2,3,2,3] rfl (by simp) 0x23222323 (by decide +kernel) (by decide +kernel)

end Arxiv.«0912.2382».Search

namespace Arxiv.«0912.2382».ExampleEight

open OMA.CurlingProof.Orbit

private def start : List ℤ := [2,3,2,2,2,3,2,3]

/-- In increasing index order, 2322232322232223223222322232322232223223222322232322232223223223321 -/
private def digit (i : ℕ) : ℕ := 9500899488525853610386397562800838471342 / 4^i % 4

/-- Successive periods are packed into groups of five bits, low group first. -/
private def period (n : ℕ) : ℕ :=
  2058567110246563024775311404623585762872747696922109274543653048682650455162021692343362 / 32^n % 32

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

private lemma every_iff (f : ℕ → Bool) (n : ℕ) :
    every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    refine ⟨fun ⟨a,b⟩ i h => ?_, fun h => ⟨h n (by omega), fun i lt => h i (by omega)⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with eq|lt
    · rwa [eq]
    exact b i lt

private def test (N r p : ℕ) : Bool :=
  decide (r*p ≤ N) && every (fun j => digit (N-1-j-p) == digit (N-1-j)) ((r-1)*p)

private def stage (n : ℕ) : Bool :=
  let N := 8+n
  let r := digit N
  decide (0 < r) && decide (0 < period n) && test N r (period n) &&
    every (fun i => !(test N (r+1) (i+1))) N && decide (r = 1 ↔ n = 58)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem verified : every stage 59 = true := by decide +kernel

private theorem agree_start (i : ℕ) (hi : i < 8) : seq start i = (digit i : ℤ) := by
  have d : ∀ j : Fin 8, start[j.val]? = some (digit j.val : ℤ) := by decide +kernel
  have e : start[i]? = some (digit i : ℤ) := d ⟨i,hi⟩
  have le : i < start.length := hi
  rw [List.getElem?_eq_getElem le, Option.some.injEq] at e
  rw [seq, dite_eq_left le, e]

private lemma test_iff {n r p : ℕ} (hr : 0 < r)
    (before : ∀ j < 8+n, seq start j = (digit j : ℤ)) :
    test (8+n) r p = true ↔ SuffixPow start n r p := by
  have len : start.length = 8 := rfl
  unfold SuffixPow Per test
  rw [len, Bool.and_eq_true, decide_eq_true_eq, every_iff, Nat.sub_mul, one_mul]
  have pos : p ≤ r*p := Nat.le_mul_of_pos_left p hr
  constructor
  · rintro ⟨fit, ok⟩
    refine ⟨fit, ?_⟩
    intro i lo hi
    have e := ok (8+n-1-(i+p)) (by omega)
    have a : 8+n-1-(8+n-1-(i+p))-p = i := by omega
    have b : 8+n-1-(8+n-1-(i+p)) = i+p := by omega
    rw [beq_iff_eq, a, b] at e
    rw [before i (by omega), before (i+p) hi, e]
  · rintro ⟨fit, ok⟩
    refine ⟨fit, ?_⟩
    intro j hj
    let i := 8+n-1-j-p
    have e : i = 8+n-1-j-p := rfl
    have d := ok i (by omega) (by omega)
    rw [before i (by omega), before (i+p) (by omega)] at d
    rw [beq_iff_eq]
    have f : i+p = 8+n-1-j := by omega
    rw [f] at d
    change digit i = digit (8+n-1-j)
    exact Int.ofNat_inj.mp d

private theorem exact_digit (n : ℕ) (endp : n ≤ 58) :
    k (S start n) = digit (8+n) ∧ (digit (8+n) = 1 ↔ n = 58) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have before (j : ℕ) (hj : j < 8+n) : seq start j = (digit j : ℤ) := by
      by_cases small : j < 8
      · exact agree_start j small
      have eq : j = start.length + (j-8) := by change j = 8 + (j-8); omega
      have a := (ih (j-8) (by omega) (by omega)).1
      have b := out start (j-8)
      rw [← eq, a, show 8+(j-8)=j by omega] at b
      exact b
    have d := (every_iff stage 59).mp verified n (by omega)
    simp only [stage, Bool.and_eq_true, decide_eq_true_eq, every_iff] at d
    obtain ⟨⟨⟨⟨pos, pp⟩, yes⟩, no⟩, last⟩ := d
    have lower_bound := lower pp pos ((test_iff pos before).mp yes)
    refine ⟨le_antisymm ?_ lower_bound, last⟩
    by_contra! bad
    have ne : start ≠ [] := by decide
    obtain ⟨q, qp, power⟩ := witness (n := n) (r := digit (8+n)+1) ne (by omega) bad
    have len : (digit (8+n)+1)*q ≤ 8+n := power.1
    rw [Nat.succ_mul] at len
    have fail := no (q-1) (by omega)
    have actual := (test_iff (Nat.succ_pos _) before).mpr power
    rw [show q-1+1=q by omega, actual] at fail
    contradiction

/-- The first 58 outputs exceed one and the next one is one. -/
theorem first_at_58 :
    k (S [2,3,2,2,2,3,2,3] 58) = 1 ∧
    ∀ i < 58, k (S [2,3,2,2,2,3,2,3] i) ≠ 1 := by
  constructor
  · obtain ⟨exactK, last⟩ := exact_digit 58 le_rfl
    exact exactK.trans (last.mpr rfl)
  intro i lt hit
  obtain ⟨exactK, last⟩ := exact_digit i lt.le
  exact lt.ne (last.mp (exactK.symm.trans hit))

end Arxiv.«0912.2382».ExampleEight

namespace Arxiv.«0912.2382»

/-- The sharp bound for arbitrary eight-integer seeds, with an explicit witness. -/
theorem eight_integer_wait :
    (∀ L : List ℤ, L.length = 8 → ∃ i ≤ 58, k (S L i) = 1) ∧
    k (S [2,3,2,2,2,3,2,3] 58) = 1 ∧
    ∀ i < 58, k (S [2,3,2,2,2,3,2,3] i) ≠ 1 := by
  refine ⟨Search.length8.1, ?_⟩
  exact ExampleEight.first_at_58

end Arxiv.«0912.2382»
