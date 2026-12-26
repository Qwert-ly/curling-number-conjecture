module

public import Curling.Markers

@[expose] public section

/-!
# Finding the first pair over two letters

The short binary cases supply a pair before the maximality argument can start. The local decisions in this module are checked by the kernel.

Proof credit: @Qwert-ly.
-/

/- Finding a pair of markers over the binary alphabet -/

namespace OMA.CurlingProof
namespace Duo
abbrev Past := ℕ → ℤ
def Tile (x : Past) (a p : ℕ) : Prop :=
  0 < p ∧ ∀ i < 2*p, x (a+i) = x (a+i+p)
def digit : List ℤ → ℕ → ℤ
  | [], _ => 0
  | z :: _, 0 => z
  | _ :: zs, i+1 => digit zs i
lemma dig_left (A B : List ℤ) (i : ℕ) (hi : i < A.length) :
    digit (A ++ B) i = digit A i := by
  induction A generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih i (by omega)
lemma dig_right (A B : List ℤ) (i : ℕ) :
    digit (A ++ B) (i + A.length) = digit B i := by
  induction A with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ih
lemma shift_right {x : Past} {a p : ℕ} (h : Tile x a p)
    (eq : x a = x (a+3*p)) : Tile x (a+1) p := by
  have pos := h.1
  refine ⟨pos,?_⟩
  intro i hi
  by_cases e : i+1 < 2*p
  · rw [show a+1+i = a+(i+1) by omega]
    exact h.2 _ e
  · have u := h.2 0 (by omega)
    have v := h.2 p (by omega)
    rw [show a+1+i = a+p+p by omega,show a+p+p+p = a+3*p by omega]
    exact (u.trans v).symm.trans eq
def End332 (x : Past) (t : ℕ) : Prop :=
  3 ≤ t ∧ x (t-2) = 3 ∧ x (t-1) = 3 ∧ x t = 2
def Occurs (x : Past) (i : ℕ) (V : List ℤ) : Prop :=
  ∀ u < V.length, x (i+u) = digit V u
structure Data where
  x : Past
  length : ℕ
abbrev letter (L : Data) := L.x
def Bits (L : Data) := ∀ t, 0 < t → letter L t = 2 ∨ letter L t = 3
def Witness (L : Data) := ∀ t, L.length < t → letter L t = 3 →
  ∃ a p, t = a+3*p+1 ∧ Tile (letter L) (a+1) p
structure outputs (L : Data) : Prop where
  force : ∀ a p, L.length ≤ a+3*p → Tile (letter L) (a+1) p → letter L (a+3*p+1) = 3
  ban : ∀ t, L.length < t → letter L t = 3 → letter L (t+1) = 3 → letter L (t+2) = 3 → False
lemma letter_binary {L : Data} (h : Bits L) : Bits L := h
lemma forward_witness {L : Data} (h : Witness L) : Witness L := h
abbrev forward_force {L : Data} (h : outputs L) := h.force
abbrev no_three_letters {L : Data} (h : outputs L) := h.ban
lemma square332 {L : Data} {t r : ℕ}
    (pos : 0 < r) (fit : 2*r ≤ t)
    (sq : ∀ z, t < z+r → z ≤ t → letter L z = letter L (z-r))
    (h : End332 (letter L) t) :
    3 ≤ r ∧ End332 (letter L) (t-r) := by
  obtain ⟨_,a,b,c⟩ := h
  have bound : 3 ≤ r := by
    have e := sq t (by omega) le_rfl
    by_contra! small
    rcases show t-r = t-1 ∨ t-r = t-2 by omega with q|q <;>
      rw [q] at e <;> omega
  refine ⟨bound,by omega,?_,?_,(sq t (by omega) le_rfl).symm.trans c⟩
  · rw [show t-r-2 = t-2-r by omega,← sq (t-2) (by omega) (by omega),a]
  · rw [show t-r-1 = t-1-r by omega,← sq (t-1) (by omega) (by omega),b]
section RecurrentPrefixes
def RecurrentFactor (x : Past) (V : List ℤ) : Prop :=
  ∀ N, ∃ i ≥ N, ∀ j < V.length, x (i+j) = digit V j
lemma occ_snoc {x : Past} {i : ℕ} {V : List ℤ} {c : ℤ}
    (h : Occurs x i V) (e : x (i+V.length) = c) : Occurs x i (V++[c]) := by
  intro j hj
  by_cases w : j < V.length
  · rw [dig_left _ _ _ w]
    exact h j w
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    rw [show j = V.length by omega,e]
    have d := dig_right V [c] 0
    rw [Nat.zero_add] at d
    exact d.symm
def NoPartial (V : List ℤ) : Prop :=
  ∀ p : Fin V.length, 0 < p.val → 2*p.val < V.length →
    ∃ i : Fin V.length, V.length ≤ i.val+3*p.val ∧ i.val+p.val < V.length ∧
      digit V i.val ≠ digit V (i.val+p.val)
instance (V : List ℤ) : Decidable (NoPartial V) := by
  unfold NoPartial
  infer_instance
lemma partial_bound {x : Past} {V : List ℤ} {i a p : ℕ}
    (none : NoPartial V) (occ : Occurs x i V)
    (line : i+V.length = a+3*p+1) (h : Tile x (a+1) p) :
    V.length ≤ 2*p := by
  by_contra! small
  obtain ⟨j,ge,lt,ne⟩ := none ⟨p,by omega⟩ h.1 small
  dsimp only at ge lt ne
  apply ne
  rw [← occ j.val j.isLt,← occ (j.val+p) lt,← Nat.add_assoc]
  have u := h.2 (i+j.val-(a+1)) (by omega)
  rwa [show a+1+(i+j.val-(a+1)) = i+j.val by omega] at u
lemma two_copies {x : Past} {a p : ℕ}
    (h : Tile x a p) : x a = x (a+p+p) := by
  have pos := h.1
  exact (h.2 0 (by omega)).trans (h.2 p (by omega))
lemma earlier_alternative {L : Data} (hn : Witness L)
    (out : outputs L) {V : List ℤ} (none : NoPartial V)
    {N : ℕ} (late : L.length < N) (size : V.length ≤ N)
    (always : ∀ i ≥ N, Occurs (letter L) i V → letter L (i+V.length) = 3)
    (i : ℕ) (big : 2*N ≤ i) (occ : Occurs (letter L) i V) :
    letter L (i+V.length+1) = 3 ∧
    ∃ j, 3*j+N ≥ 2*i ∧ N ≤ j ∧ Occurs (letter L) j V ∧
      letter L (j+V.length+1) ≠ 3 := by
  have three := always i (by omega) occ
  obtain ⟨a,p,line,h⟩ := forward_witness hn (i+V.length) (by omega) three
  have lim := partial_bound none occ line h
  let j := i-p
  have ge : N ≤ j := by omega
  have prev : Occurs (letter L) j V := by
    intro b hb
    have u := h.2 (j+b-(a+1)) (by omega)
    rw [show a+1+(j+b-(a+1)) = j+b by omega,
        show j+b+p = i+b by omega] at u
    exact u.trans (occ b hb)
  have eq := two_copies h
  rw [show a+1+p+p = j+V.length by omega,always j ge prev] at eq
  have h' := shift_right h (by rw [show a+1+3*p = i+V.length by omega,eq,three])
  have next3 := forward_force out (a+1) p (by omega) h'
  rw [show a+1+3*p+1 = i+V.length+1 by omega] at next3
  refine ⟨next3,j,by omega,ge,prev,?_⟩
  intro nextPrev
  have e := two_copies h'
  rw [show a+1+1+p+p = j+V.length+1 by omega,nextPrev] at e
  have h'' := shift_right h' (by rw [show a+1+1+3*p = i+V.length+1 by omega,e,next3])
  have bad := forward_force out (a+1+1) p (by omega) h''
  rw [show a+1+1+3*p+1 = i+V.length+2 by omega] at bad
  exact no_three_letters out (i+V.length) (by omega) three next3 bad
lemma recurring_two {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) (none : NoPartial V) :
    RecurrentFactor (letter L) (V++[2]) := by
  intro b
  by_contra h
  let N := b+L.length+V.length+1
  have always (i : ℕ) (hi : N ≤ i) (o : Occurs (letter L) i V) :
      letter L (i+V.length) = 3 := by
    rcases letter_binary inv (i+V.length) (by omega) with two|three
    · exact (h ⟨i,by omega,occ_snoc o two⟩).elim
    · exact three
  have move := earlier_alternative hn out none (N := N) (by omega) (by omega) always
  obtain ⟨i,big,occ⟩ := recV (4*N)
  obtain ⟨_,j,ge,_,prev,not3⟩ := move i (by omega) occ
  exact not3 (move j (by omega) prev).1
end RecurrentPrefixes
section DoubleReturn
def FullTriple (V : List ℤ) (p : ℕ) : Prop :=
  0 < p ∧ 3*p ≤ V.length ∧ ∀ j : Fin (2*p),
    digit V (V.length-3*p+j.val) = digit V (V.length-3*p+j.val+p)
instance (V : List ℤ) (p : ℕ) : Decidable (FullTriple V p) := by
  unfold FullTriple
  infer_instance
lemma recurring_three {L : Data} (out : outputs L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) {p : ℕ}
    (test : FullTriple V p) : RecurrentFactor (letter L) (V++[3]) := by
  intro b
  obtain ⟨i,hi,occ⟩ := recV (b+L.length+1)
  obtain ⟨pos,lim,ag⟩ := test
  let a := i+V.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro j hj
    have e := ag ⟨j,hj⟩
    change digit V (V.length-3*p+j) = digit V (V.length-3*p+j+p) at e
    rw [show a+1+j = i+(V.length-3*p+j) by omega, Nat.add_assoc i,
      occ _ (by omega),occ _ (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rw [show a+3*p+1 = i+V.length by omega] at val
  exact ⟨i,by omega,occ_snoc occ val⟩
def transitionCheck (V : List ℤ) : ℕ → Bool
  | 0 => decide (NoPartial V)
  | p+1 => decide (FullTriple V (p+1))
def emits : ℕ → ℤ
  | 0 => 2
  | _+1 => 3
def checkedSteps : List ℤ → List ℕ → Bool
  | _, [] => true
  | V, p::ps => transitionCheck V p && checkedSteps (V++[emits p]) ps
lemma follow_checked {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V)
    (ps : List ℕ) (ok : checkedSteps V ps = true) :
    RecurrentFactor (letter L) (V++ps.map emits) := by
  induction ps generalizing V with
  | nil => simpa using recV
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true] at ok
    have stepV : RecurrentFactor (letter L) (V++[emits p]) := by
      cases p with
      | zero =>
        exact recurring_two hn out inv recV (of_decide_eq_true ok.1)
      | succ p =>
        exact recurring_three out recV (p := p+1) (of_decide_eq_true ok.1)
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih stepV ok.2
def gapSteps : List ℕ := [0,0,0,1,0,0,0,1,0,0,0,1,4]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma two_steps_checked :
    checkedSteps [3,3] (gapSteps++gapSteps) = true := by
  decide +kernel
def BasicGap : List ℤ := [2,2,2,3,2,2,2,3,2,2,2,3,3]
end DoubleReturn
end Duo
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace Duo
namespace BinaryPair
variable {X : Past} {W U V : List ℤ} {i j n g : ℕ}
def EndSquare (X : Past) (t r : ℕ) : Prop :=
  0 < r ∧ 2*r ≤ t ∧ ∀ z, t < z+r → z ≤ t → X z = X (z-r)
def Stiff (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W → ∀ r, EndSquare X (i+W.length-1) r → W.length ≤ r
def Apart (X : Past) (U V : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j ≥ N, Occurs X i U → Occurs X j V →
    i+U.length ≤ j ∨ j+V.length ≤ i
def Marker (X : Past) (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  RecurrentFactor X W ∧ Stiff X W
def Pair (X : Past) : Prop :=
  ∃ U V, Marker X U ∧ Marker X V ∧ Apart X U V
def Inside (U V : List ℤ) (n : ℕ) : Prop :=
  n+V.length ≤ U.length ∧ ∀ j : Fin V.length, digit U (n+j.val) = digit V j.val
instance (U V : List ℤ) (n : ℕ) : Decidable (Inside U V n) := by
  unfold Inside
  infer_instance
lemma from_inside (h : Occurs X i U) (part : Inside U V n) :
    Occurs X (i+n) V := by
  intro k hk
  have lim := part.1
  rw [Nat.add_assoc,h _ (by omega)]
  exact part.2 ⟨k,hk⟩
lemma again (h : RecurrentFactor X U) (part : Inside U V n) :
    RecurrentFactor X V := by
  intro N
  obtain ⟨a,ha,occ⟩ := h N
  exact ⟨a+n,by omega,from_inside occ part⟩
def Anchor (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  ∀ d : Fin W.length, 0 < d.val →
    ∃ u : Fin W.length, u.val+d.val < W.length ∧ W.length ≤ u.val+2*d.val ∧
      digit W u.val ≠ digit W (u.val+d.val)
def Incompatible (U V : List ℤ) : Prop :=
  ∀ a : Fin U.length, ∃ b : Fin V.length,
    a.val+b.val < U.length ∧ digit U (a.val+b.val) ≠ digit V b.val
instance (W : List ℤ) : Decidable (Anchor W) := by
  unfold Anchor
  infer_instance
instance (U V : List ℤ) : Decidable (Incompatible U V) := by
  unfold Incompatible
  infer_instance
theorem anchor_mark (recW : RecurrentFactor X W) (test : Anchor W) :
    Marker X W := by
  obtain ⟨pos,lim,last,ex⟩ := test
  refine ⟨pos,lim,last,recW,1,?_⟩
  intro a ha occ d sq
  obtain ⟨dp,_,same⟩ := sq
  by_contra! dh
  obtain ⟨u,lo,hi,ne⟩ := ex ⟨d,dh⟩ dp
  change u.val+d < W.length at lo
  change W.length ≤ u.val+2*d at hi
  change digit W u.val ≠ digit W (u.val+d) at ne
  have h := same (a+(u.val+d)) (by omega) (by omega)
  rw [show a+(u.val+d)-d = a+u.val by omega,occ _ lo,occ _ u.isLt] at h
  exact ne h.symm
theorem no_meet (test : Incompatible U V) (hu : Occurs X i U)
    (hv : Occurs X j V) (low : i ≤ j) : i+U.length ≤ j := by
  by_contra! bad
  obtain ⟨v,lt,ne⟩ := test ⟨j-i,by omega⟩
  change j-i+v.val < U.length at lt
  change digit U (j-i+v.val) ≠ digit V v.val at ne
  apply ne
  rw [← hu _ lt,show i+(j-i+v.val) = j+v.val by omega,hv _ v.isLt]
theorem by_anchors (ru : RecurrentFactor X U) (rv : RecurrentFactor X V)
    (tests : Anchor U ∧ Anchor V ∧ Incompatible U V ∧ Incompatible V U) :
    Pair X := by
  obtain ⟨au,av,uv,vu⟩ := tests
  refine ⟨U,V,anchor_mark ru au,anchor_mark rv av,0,?_⟩
  intro a _ b _ o u
  rcases le_total a b with ab | ba
  · exact Or.inl (no_meet uv o u ab)
  · exact Or.inr (no_meet vu u o ba)
def Guard (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, X i = 3 → X (i+1) = 3 → Occurs X i W
def Sealed (W : List ℤ) : Prop :=
  3 ≤ W.length ∧ W.length ≤ 12 ∧ digit W (W.length-3) = 3 ∧
    digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 2 ∧
    ∀ j : Fin W.length, j.val+3 < W.length →
      (2 ≤ j.val → digit W (j.val-2) = 3) →
      (1 ≤ j.val → digit W (j.val-1) = 3) →
      digit W j.val = 2 → digit W (j.val+1) = 2 → digit W (j.val+2) = 2 → False
instance (W : List ℤ) : Decidable (Sealed W) := by
  unfold Sealed
  infer_instance
def Different (U V : List ℤ) : Prop :=
  ∃ j : Fin U.length, j.val < V.length ∧
    digit U (U.length-1-j.val) ≠ digit V (V.length-1-j.val)
instance (U V : List ℤ) : Decidable (Different U V) := by
  unfold Different
  infer_instance
def Alone (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W →
    End332 X (i+W.length-1) ∧ ∀ s, i ≤ s → s < i+W.length-1 → ¬ End332 X s
theorem only_last (guard : Guard X [3,3,2,2,2]) (test : Sealed W) :
    Alone X W := by
  obtain ⟨N,force⟩ := guard
  obtain ⟨size,_,u,v,w,miss⟩ := test
  refine ⟨N+3,?_⟩
  intro a ha h
  refine ⟨⟨by omega,?_,?_,?_⟩,?_⟩
  · rw [show a+W.length-1-2 = a+(W.length-3) by omega,h _ (by omega),u]
  · rw [show a+W.length-1-1 = a+(W.length-2) by omega,h _ (by omega),v]
  · rw [show a+W.length-1 = a+(W.length-1) by omega,h _ (by omega),w]
  intro s lo hi e
  obtain ⟨_,s₁,s₂,s₃⟩ := e
  have gap : s+3 ≤ a+W.length-1 := by
    by_contra! short
    rcases show s = a+(W.length-3) ∨ s = a+(W.length-2) by omega with hs | hs
    · rw [hs,h _ (by omega),u] at s₃
      omega
    · rw [hs,h _ (by omega),v] at s₃
      omega
  have more := force (s-2) (by omega) s₁ (by rwa [show s-2+1 = s-1 by omega])
  have l₁ := more 3 (by decide)
  have l₂ := more 4 (by decide)
  change X (s-2+3) = 2 at l₁
  change X (s-2+4) = 2 at l₂
  apply miss ⟨s-a,by omega⟩ (by change s-a+3 < W.length; omega)
  · change 2 ≤ s-a → digit W (s-a-2) = 3
    intro le
    rw [← h (s-a-2) (by omega),show a+(s-a-2) = s-2 by omega,s₁]
  · change 1 ≤ s-a → digit W (s-a-1) = 3
    intro le
    rw [← h (s-a-1) (by omega),show a+(s-a-1) = s-1 by omega,s₂]
  · change digit W (s-a) = 2
    rw [← h (s-a) (by omega),show a+(s-a) = s by omega,s₃]
  · change digit W (s-a+1) = 2
    rw [← h (s-a+1) (by omega),show a+(s-a+1) = s-2+3 by omega,l₁]
  · change digit W (s-a+2) = 2
    rw [← h (s-a+2) (by omega),show a+(s-a+2) = s-2+4 by omega,l₂]
theorem alone_stiff {L : Data} (only : Alone (letter L) W) :
    Stiff (letter L) W := by
  obtain ⟨N,rule⟩ := only
  refine ⟨N+1,?_⟩
  intro a ha h d sq
  obtain ⟨e,absent⟩ := rule a (by omega) h
  have back := (square332 sq.1 sq.2.1 sq.2.2 e).2
  have dp := sq.1
  by_contra! lt
  exact absent _ (by omega) (by omega) back
theorem both_alone (one : Alone X U) (other : Alone X V)
    (diff : Different U V) : Apart X U V := by
  obtain ⟨N,fst⟩ := one
  obtain ⟨M,snd⟩ := other
  refine ⟨N+M+1,?_⟩
  intro a ha b hb u v
  obtain ⟨x₁,x₂⟩ := fst a (by omega) u
  obtain ⟨y₁,y₂⟩ := snd b (by omega) v
  by_contra! meet
  rcases lt_trichotomy (a+U.length-1) (b+V.length-1) with lt | eq | gt
  · exact y₂ _ (by omega) lt x₁
  · obtain ⟨s,lo,ne⟩ := diff
    have su := s.isLt
    apply ne
    rw [← u (U.length-1-s.val) (by omega),← v (V.length-1-s.val) (by omega),
        show a+(U.length-1-s.val) = b+(V.length-1-s.val) by omega]
  · exact x₂ _ (by omega) gt y₁
theorem by_seals {L : Data} (guard : Guard (letter L) [3,3,2,2,2])
    (ru : RecurrentFactor (letter L) U) (rv : RecurrentFactor (letter L) V)
    (tests : Sealed U ∧ Sealed V ∧ Different U V) :
    Pair (letter L) := by
  obtain ⟨au,av,ne⟩ := tests
  have su := only_last guard au
  have sv := only_last guard av
  obtain ⟨ul,uh,_,_,ue,_⟩ := au
  obtain ⟨vl,vh,_,_,ve,_⟩ := av
  exact ⟨U,V,⟨by omega,uh,ue,ru,alone_stiff su⟩,
    ⟨by omega,vh,ve,rv,alone_stiff sv⟩,both_alone su sv ne⟩
def missing (W : List ℤ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => decide (W.length ≤ k+3*p ∧ digit W k ≠ digit W (k+p)) || missing W p k
def blockedBelow (W : List ℤ) : ℕ → Bool
  | 0 => true
  | p+1 => missing W (p+1) (W.length-(p+1)) && blockedBelow W p
def certify : List ℤ → List ℕ → Bool
  | _, [] => true
  | W, 0::ps => blockedBelow W ((W.length-1)/2) && certify (W++[2]) ps
  | W, (p+1)::ps => decide (FullTriple W (p+1)) && certify (W++[3]) ps
lemma missing_ok {p k : ℕ} (h : missing W p k = true) :
    ∃ j < k, W.length ≤ j+3*p ∧ digit W j ≠ digit W (j+p) := by
  induction k with
  | zero => simp [missing] at h
  | succ k ih =>
    rw [missing,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k,by omega,of_decide_eq_true h⟩
    · obtain ⟨j,lt,bad⟩ := ih h
      exact ⟨j,by omega,bad⟩
lemma blocked_ok {p k : ℕ} (h : blockedBelow W k = true)
    (pos : 0 < p) (lim : p ≤ k) :
    missing W p (W.length-p) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blockedBelow,Bool.and_eq_true] at h
    by_cases eq : p = k+1
    · rw [eq]
      exact h.1
    · exact ih h.2 (by omega)
lemma small_ok (h : blockedBelow W ((W.length-1)/2) = true) :
    NoPartial W := by
  intro p pos low
  obtain ⟨j,lt,ge,bad⟩ := missing_ok (blocked_ok h pos (by omega))
  exact ⟨⟨j,by omega⟩,ge,by change j+p.val < W.length; omega,bad⟩
lemma certify_ok {ps : List ℕ} (test : certify W ps = true) :
    checkedSteps W ps = true := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true]
    cases p with
    | zero =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨decide_eq_true (small_ok test.1),ih test.2⟩
    | succ p =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨test.1,ih test.2⟩
variable {L : Data}
theorem force_suffix (hn : Witness L) (out : outputs L)
    (inv : Bits L) (h : RecurrentFactor (letter L) W)
    (ps : List ℕ) (pos : ℕ)
    (ok : certify W ps = true) (part : Inside (W++ps.map emits) V pos) :
    RecurrentFactor (letter L) V :=
  again (follow_checked hn out inv h ps (certify_ok ok)) part
def Excluded (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ¬ Occurs X i W
lemma eventually_omit (h : ¬ RecurrentFactor X W) : Excluded X W := by
  by_contra bad
  apply h
  intro N
  by_contra no
  exact bad ⟨N,fun i hi occ => no ⟨i,hi,occ⟩⟩
lemma force_two (inv : Bits L)
    (h : Guard (letter L) W) (bad : Excluded (letter L) (W++[3])) :
    Guard (letter L) (W++[2]) := by
  obtain ⟨N,f⟩ := h
  obtain ⟨M,g⟩ := bad
  refine ⟨N+M+1,?_⟩
  intro a ha u v
  have occ := f a (by omega) u v
  rcases letter_binary inv (a+W.length) (by omega) with two | three
  · exact occ_snoc occ two
  · exact (g a (by omega) (occ_snoc occ three)).elim
lemma start_guard (out : outputs L) (inv : Bits L) :
    Guard (letter L) [3,3,2] := by
  refine ⟨L.length+1,?_⟩
  intro a ha u v
  have two : letter L (a+2) = 2 := by
    rcases letter_binary inv (a+2) (by omega) with two | three
    · exact two
    · exact (no_three_letters out a (by omega) u v three).elim
  intro k hk
  change k < 3 at hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · exact u
  · exact v
  · exact two
end BinaryPair
end Duo
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace Duo.BinaryPair
variable {L : Data} {X : Past} {W U V : List ℤ} {i j n g : ℕ}
def firstMark : List ℤ := [3,3,2,2,2,3,2]
def lastMark : List ℤ := [2,3,2,2,2,3,2,2,2,3,3,2]
def alt1 : List ℤ := [3,3,2,3]
def target1 : List ℤ := [3,3,2,3,2,2,2,3,2]
def cert1 : List ℕ := [0,0,0,1,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified1 : certify alt1 cert1 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut1 : Inside (alt1++cert1.map emits) target1 0 := by
  decide +kernel
theorem omit1 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt1 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert1 0 verified1 cut1
  exact np (by_anchors ru tr (by decide +kernel))
def alt2 : List ℤ := [3,3,2,2,3]
def target2 : List ℤ := [3,3,2,2,3,2]
def cert2 : List ℕ := [0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified2 : certify alt2 cert2 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut2 : Inside (alt2++cert2.map emits) target2 0 := by
  decide +kernel
theorem omit2 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt2 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert2 0 verified2 cut2
  exact np (by_anchors ru tr (by decide +kernel))
def alt5 : List ℤ := [3,3,2,2,2,3,2,3]
def target5 : List ℤ := [3,2,2,3,2,2,2,3,3,2]
def cert5 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified5 : certify alt5 cert5 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut5 : Inside (alt5++cert5.map emits) target5 57 := by
  decide +kernel
theorem omit5 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt5 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert5 57 verified5 cut5
  exact np (by_seals guard ru tr (by decide +kernel))
def alt6 : List ℤ := [3,3,2,2,2,3,2,2,3]
def target6 : List ℤ := [3,2,3,2,2,2,3,3,2]
def cert6 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified6 : certify alt6 cert6 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut6 : Inside (alt6++cert6.map emits) target6 58 := by
  decide +kernel
theorem omit6 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt6 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert6 58 verified6 cut6
  exact np (by_seals guard ru tr (by decide +kernel))
def alt9 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,3]
def target9 : List ℤ := [3,2,2,3,3,2]
def cert9 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified9 : certify alt9 cert9 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut9 : Inside (alt9++cert9.map emits) target9 61 := by
  decide +kernel
theorem omit9 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt9 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert9 61 verified9 cut9
  exact np (by_seals guard ru tr (by decide +kernel))
def alt10 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,2,3]
def target10 : List ℤ := [3,2,3,3,2]
def cert10 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified10 : certify alt10 cert10 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut10 : Inside (alt10++cert10.map emits) target10 62 := by
  decide +kernel
theorem omit10 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt10 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert10 62 verified10 cut10
  exact np (by_seals guard ru tr (by decide +kernel))
def shortGap : List ℤ := [2,2,2,3,3]
def midGap : List ℤ := [2,2,2,3,2,2,2,3,3]
def headGap : List ℤ := [2,2,2,3]
def initial : List ℤ := [3,3]++BasicGap++BasicGap
lemma visible (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (p : ℕ) (hit : FullTriple W p) :
    Occurs (letter L) i (W++[3]) := by
  apply occ_snoc h
  obtain ⟨pos,lim,ag⟩ := hit
  let a := i+W.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    have e := ag ⟨k,hk⟩
    change digit W (W.length-3*p+k) = digit W (W.length-3*p+k+p) at e
    rw [show a+1+k = i+(W.length-3*p+k) by omega,Nat.add_assoc i,
      h (W.length-3*p+k) (by omega),h (W.length-3*p+k+p) (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rwa [show a+3*p+1 = i+W.length by omega] at val
lemma avoid (inv : Bits L) (hi : 0 < i)
    (h : Occurs (letter L) i W) (no : ¬ Occurs (letter L) i (W++[3])) :
    Occurs (letter L) i (W++[2]) := by
  rcases letter_binary inv (i+W.length) (by omega) with bit | bit
  · exact occ_snoc h bit
  · exact (no (occ_snoc h bit)).elim
def Choices (X : Past) (N : ℕ) : Prop :=
  ∀ i ≥ N, X i = 3 → X (i+1) = 3 →
    Occurs X (i+2) shortGap ∨ Occurs X (i+2) midGap ∨ Occurs X (i+2) BasicGap
theorem choices (out : outputs L) (inv : Bits L)
    (guard : Guard (letter L) [3,3,2,2,2])
    (not5 : Excluded (letter L) alt5) (not6 : Excluded (letter L) alt6)
    (not9 : Excluded (letter L) alt9) (not10 : Excluded (letter L) alt10) :
    ∃ N, Choices (letter L) N := by
  obtain ⟨a,f⟩ := guard
  obtain ⟨b,f5⟩ := not5
  obtain ⟨c,f6⟩ := not6
  obtain ⟨d,f9⟩ := not9
  obtain ⟨e,f10⟩ := not10
  refine ⟨a+b+c+d+e+L.length+1,?_⟩
  intro t ht u v
  have late : L.length < t := by omega
  have pos : 0 < t := by omega
  have s := visible out late (f t (by omega) u v) 1 (by decide +kernel)
  rcases letter_binary inv (t+6) (by omega) with z | z
  · have s₁ := occ_snoc s (c := 2) z
    have s₂ := avoid inv pos s₁ (f5 t (by omega))
    have s₃ := avoid inv pos s₂ (f6 t (by omega))
    have r := visible out late s₃ 1 (by decide +kernel)
    rcases letter_binary inv (t+10) (by omega) with y | y
    · have r₁ := occ_snoc r (c := 2) y
      have r₂ := avoid inv pos r₁ (f9 t (by omega))
      have r₃ := avoid inv pos r₂ (f10 t (by omega))
      have r₄ := visible out late r₃ 1 (by decide +kernel)
      have r₅ := visible out late r₄ 4 (by decide +kernel)
      exact Or.inr (Or.inr (from_inside r₅ (by decide +kernel)))
    · have m := occ_snoc r (c := 3) y
      exact Or.inr (Or.inl (from_inside m (by decide +kernel)))
  · have l := occ_snoc s (c := 3) z
    exact Or.inl (from_inside l (by decide +kernel))
def Ready (W : List ℤ) : Prop :=
  2 ≤ W.length ∧ digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 3
instance (W : List ℤ) : Decidable (Ready W) := by
  unfold Ready
  infer_instance
lemma add_right (a : Occurs X i U) (b : Occurs X (i+U.length) V) :
    Occurs X i (U++V) := by
  intro u hu
  by_cases hi : u < U.length
  · rw [dig_left _ _ _ hi]
    exact a u hi
  rw [List.length_append] at hu
  let k := u-U.length
  have eq : u = k+U.length := by dsimp [k]; omega
  rw [eq,dig_right,show i+(k+U.length) = i+U.length+k by omega]
  exact b k (by omega)
lemma continue_gap (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) :
    Occurs X i (W++shortGap) ∨ Occurs X i (W++midGap) ∨
    Occurs X i (W++BasicGap) := by
  obtain ⟨size,a,b⟩ := ready
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact Or.inl (add_right h next)
  · exact Or.inr (Or.inl (add_right h next))
  · exact Or.inr (Or.inr (add_right h next))
lemma continue_first (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) : Occurs X i (W++headGap) := by
  obtain ⟨size,a,b⟩ := ready
  apply add_right h
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
def Trap (W : List ℤ) (a p : ℕ) : Prop :=
  0 < p ∧ a+3*p ≤ W.length ∧ digit W a = 3 ∧ digit W (a+3*p-1) = 3 ∧
    ∀ u : Fin (2*p), digit W (a+u.val) = digit W (a+u.val+p)
instance (W : List ℤ) (a p : ℕ) : Decidable (Trap W a p) := by
  unfold Trap
  infer_instance
theorem no_trap (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (a p : ℕ) (test : Trap W a p) : False := by
  obtain ⟨pos,fit,begin3,end3,same⟩ := test
  let b := i+a-1
  have eq : b+1 = i+a := by dsimp [b]; omega
  have tile : Tile (letter L) (b+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    rw [eq,Nat.add_assoc i a k,Nat.add_assoc i,h (a+k) (by omega),
        h (a+k+p) (by omega)]
    exact same ⟨k,hk⟩
  have first : letter L (b+1) = 3 := by
    rw [eq,h a (by omega),begin3]
  have last : letter L (b+3*p) = 3 := by
    rw [show b+3*p = i+(a+3*p-1) by omega,h (a+3*p-1) (by omega),end3]
  have next := forward_force out b p (by omega) tile
  have run := shift_right tile (by rw [show b+1+3*p = b+3*p+1 by omega,first,next])
  have extra := forward_force out (b+1) p (by omega) run
  rw [show b+1+3*p+1 = b+3*p+2 by omega] at extra
  exact no_three_letters out (b+3*p) (by omega) last next extra
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem dead (out : outputs L) (choice : Choices (letter L) n)
    (seed : RecurrentFactor (letter L) initial) : False := by
  obtain ⟨a,ha,start⟩ := seed (n+L.length+1)
  have late : L.length < a := by omega
  have ge : n ≤ a := by omega
  have h : Occurs (letter L) a initial := start
  rcases continue_gap choice ge h (by decide +kernel) with f | f | f
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 22 5 (by decide +kernel)
  · rcases continue_gap choice ge f (by decide +kernel) with g | g | g
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 31 5 (by decide +kernel)
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 18 9 (by decide +kernel)
    · exact no_trap out late g 18 9 (by decide +kernel)
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 1 13 (by decide +kernel)
theorem exists_pair (L : Data) (hn : Witness L) (inv : Bits L) (out : outputs L)
    (start : RecurrentFactor (letter L) [3,3]) : Pair (letter L) := by
  have seed : RecurrentFactor (letter L) initial :=
    follow_checked hn out inv start (gapSteps++gapSteps) two_steps_checked
  have ru : RecurrentFactor (letter L) firstMark :=
    again seed (n := 0) (by decide +kernel)
  have rv : RecurrentFactor (letter L) lastMark :=
    again seed (n := 4) (by decide +kernel)
  by_contra np
  have a := omit1 hn out inv ru np
  have b := omit2 hn out inv ru np
  have g : Guard (letter L) [3,3,2,2,2] :=
    force_two inv (force_two inv (start_guard out inv) a) b
  obtain ⟨N,step⟩ := choices out inv g (omit5 hn out inv rv g np)
    (omit6 hn out inv rv g np) (omit9 hn out inv rv g np) (omit10 hn out inv rv g np)
  exact dead out step seed
end Duo.BinaryPair
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace Duo
variable {w : Line} {B t p K : ℤ}
def input (w : Line) (B : ℤ) : Data := ⟨fun i => w (i-1 : ℤ),B.toNat⟩
lemma index (w : Line) (B : ℤ) (i : ℕ) : letter (input w B) i = w (i-1 : ℤ) := rfl
lemma bits (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) : Bits (input w B) := by
  intro t h
  obtain ⟨j,l,e⟩ := stable (t-1) 1 (by omega) (by omega) B
  have := (v.law j l).bounds
  have match0 := e 0 le_rfl (by decide)
  rw [add_zero,add_zero] at match0
  rw [index]
  omega
lemma witness (v : Actual w B 3) : Witness (input w B) := by
  intro t late hit
  change B.toNat < t at late
  rw [index] at hit
  obtain ⟨d,fit,cu⟩ := v.mark (t-1) (by omega) hit
  have dp := cu.1
  let a := (t-1-3*d : ℤ).toNat
  have ae : (a:ℤ) = t-1-3*d := by dsimp [a]; omega
  refine ⟨a,d.toNat,by omega,by omega,?_⟩
  intro i lo
  rw [index,index,show (↑(a+1+i:ℕ):ℤ)-1 = a+(i:ℤ) by omega,
    show (↑(a+1+i+d.toNat:ℕ):ℤ)-1 = a+(i:ℤ)+d by omega]
  exact cu.2 _ (by omega) (by omega)
lemma three (v : Actual w B 3) (late : B ≤ t) (fit : 3*p ≤ t) (cu : CuAt w t p) :
    w t = 3 := by
  have := (v.law t late).bounds
  have := v.force t p late fit cu
  omega
lemma ban (v : Actual w B 3) (late : B ≤ t)
    (a : w t = 3) (b : w (t+1) = 3) (c : w (t+2) = 3) : False := by
  have bp := v.bp
  have cu : CuAt w (t+3) 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 by omega) with eq|eq
    · rw [eq,a,b]
    rw [eq,b,show t+1+1 = t+2 by omega,c]
  have d := three v (by omega) (by omega) cu
  have pow : Power w (t+4) 4 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 ∨ i = t+2 by omega) with eq|eq|eq
    · rw [eq,a,b]
    · rw [eq,b,show t+1+1 = t+2 by omega,c]
    rw [eq,c,show t+2+1 = t+3 by omega,d]
  have := v.strong (t+4) 4 1 (by omega) (by decide) (by omega) pow
  have := (v.law (t+4) (by omega)).bounds
  omega
lemma rules (v : Actual w B 3) : outputs (input w B) := by
  constructor
  · intro a p late tile
    change B.toNat ≤ a+3*p at late
    have pp := tile.1
    rw [index,show (↑(a+3*p+1:ℕ):ℤ)-1 = a+3*(p:ℤ) by omega]
    apply three v (p:=p) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    intro i lo hi
    have h := tile.2 (i-a).toNat (by omega)
    rw [index,index,show (↑(a+1+(i-a).toNat:ℕ):ℤ)-1 = i by omega,
      show (↑(a+1+(i-a).toNat+p:ℕ):ℤ)-1 = i+p by omega] at h
    exact h
  intro t l a b c
  change B.toNat < t at l
  rw [index] at a b c
  exact ban v (t:=t-1) (by omega) a (by rwa [show (t:ℤ)-1+1 = (↑(t+1:ℕ):ℤ)-1 by omega])
    (by rwa [show (t:ℤ)-1+2 = (↑(t+2:ℕ):ℤ)-1 by omega])
theorem pair (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) :
    BinaryPair.Pair (letter (input w B)) := by
  apply BinaryPair.exists_pair _ (witness v) (bits v stable pos) (rules v)
  intro N
  obtain ⟨t,hi,a,b⟩ := v.double_three N
  refine ⟨t.toNat+1,by omega,?_⟩
  intro j hj
  change j < 2 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [index,show (↑(t.toNat+1+0:ℕ):ℤ)-1 = t by omega]
    exact a
  rw [index,show (↑(t.toNat+1+1:ℕ):ℤ)-1 = t+1 by omega]
  exact b
end Duo
end OMA.CurlingProof

namespace OMA.CurlingProof
namespace Duo
variable {w : Line} {A C : Marker} {W U V : List ℤ} {B M t d u K : ℤ} {i : ℕ}
def Spells (w : Line) (W : List ℤ) (t : ℤ) : Prop :=
  ∀ r : ℕ, r < W.length → w (t-W.length+r) = digit W r
lemma spelling (e : (i:ℤ)+W.length-1 = t) :
    Occurs (letter (input w B)) i W ↔ Spells w W t := by
  unfold Occurs Spells
  simp only [index]
  have h (r : ℕ) : (↑(i+r:ℕ):ℤ)-1 = t-W.length+r := by omega
  simp only [h]
lemma Spells.tail (x : Spells w W t) (y : Spells w W u) : Tail w w t u W.length := by
  intro r lo hi
  let i := (W.length+r : ℤ).toNat
  have eq : (i:ℤ) = W.length+r := by dsimp [i]; omega
  rw [show t+r = t-W.length+i by omega,show u+r = u-W.length+i by omega,
    x i (by omega),y i (by omega)]
lemma Spells.transfer (x : Spells w W t) (e : Tail w w t u W.length) :
    Spells w W u := by
  intro i hi
  have g := e ((i:ℤ)-W.length) (by omega) (by omega)
  rw [show t+(i-W.length) = t-W.length+i by omega,
      show u+(i-W.length) = u-W.length+i by omega,x i hi] at g
  exact g.symm
structure Represents (w : Line) (W : List ℤ) (A : Marker) : Prop where
  length : A.len = W.length
  text : Spells w W A.stop
lemma Represents.readAt (h : Represents w W A) (u : A.ends w t)
    (e : (i:ℤ)+W.length-1 = t) (B : ℤ) : Occurs (letter (input w B)) i W := by
  apply (spelling e).mpr
  apply h.text.transfer
  rwa [← h.length]
lemma as_marker (v : Actual w B M) (h : BinaryPair.Marker (letter (input w B)) W) :
    ∃ A, Represents w W A ∧ A.recurs w ∧ 0 < A.len ∧ w (A.stop-1) = 2 ∧
      EventuallyHard w A := by
  obtain ⟨pos,_,last,freq,N,stiff⟩ := h
  obtain ⟨s,_,atS⟩ := freq 1
  let A := Marker.mk ((s:ℤ)+W.length-1) W.length
  have len : A.len = W.length := rfl
  have g : Represents w W A := ⟨len,(spelling (B:=B) (i:=s) rfl).mp atS⟩
  refine ⟨A,g,?_,by omega,?_,?_⟩
  · intro L
    obtain ⟨j,l,e⟩ := freq (L.toNat+1)
    exact ⟨(j:ℤ)+W.length-1,by omega,
      g.text.tail ((spelling (B:=B) (i:=j) rfl).mp e)⟩
  · rw [show A.stop-1 = A.stop-W.length+(↑(W.length-1:ℕ):ℤ) by omega,
      g.text _ (by omega),last]
  have bp := v.bp
  refine ⟨2*B+N+W.length,?_⟩
  intro a late hit p sq
  let j := (a+1-W.length).toNat
  have je : (j:ℤ)+W.length-1 = a := by dsimp [j]; omega
  have fit := v.square_fits (by omega) sq
  have pp := sq.1
  have cut : BinaryPair.EndSquare (letter (input w B)) (j+W.length-1) p.toNat := by
    refine ⟨by omega,by omega,?_⟩
    intro k lo hi
    have rep := sq.2 ((k:ℤ)-1-p) (by omega) (by omega)
    rw [index,index,show (↑(k-p.toNat:ℕ):ℤ)-1 = k-1-p by omega,rep,sub_add_cancel]
  have := stiff j (by omega) (g.readAt hit je B) p.toNat cut
  omega
theorem two_markers (v : Actual w B 3) (f : Stable w K) (pos : 0 < K) :
    ∃ A C, LatePair w A C := by
  obtain ⟨U,V,hu,hv,N,apart⟩ := pair v f pos
  obtain ⟨A,r,x,s,b,p⟩ := as_marker v hu
  obtain ⟨C,q,y,l,a,t⟩ := as_marker v hv
  refine ⟨A,C,x,y,s,l,b,a,p,t,N+A.len+C.len,?_⟩
  intro i j il jl u z
  have := r.length
  have := q.length
  let n := (i+1-U.length).toNat
  let m := (j+1-V.length).toNat
  have ne : (n:ℤ)+U.length-1 = i := by dsimp [n]; omega
  have me : (m:ℤ)+V.length-1 = j := by dsimp [m]; omega
  have := apart n (by omega) m (by omega) (r.readAt u ne B) (q.readAt z me B)
  omega
end Duo
end OMA.CurlingProof

namespace OMA.CurlingProof
section SharedEndgame
variable {w : Line} {M B : ℤ} {A C : Marker}
theorem LivePair.maximize (p : LivePair w A C) (v : Actual w B M) :
    ∃ P Q, BestPair w P Q := by
  classical
  have bound (F G : Marker) (z : LivePair w F G) : F.len+G.len ≤ 2*B := by
    have := z.oftenA.short v.toHistory z.left
    have := z.oftenC.short v.toHistory z.right
    omega
  have ex : ∃ n : ℕ, ∃ D E, LivePair w D E ∧ D.len+E.len = 2*B-n :=
    ⟨(2*B-(A.len+C.len)).toNat,A,C,p,by have := bound _ _ p; omega⟩
  obtain ⟨D,E,h,eq⟩ := Nat.find_spec ex
  refine ⟨D,E,h,?_⟩
  intro F G q
  have := bound _ _ q
  have := Nat.find_min' ex (m:=(2*B-(F.len+G.len)).toNat) ⟨F,G,q,by omega⟩
  omega
lemma StrongPair.swap (u : StrongPair w A C) : StrongPair w C A := by
  refine ⟨u.toBestPair.flip,?_⟩
  intro P Q z
  have := u.late _ _ z
  omega
end SharedEndgame
end OMA.CurlingProof
