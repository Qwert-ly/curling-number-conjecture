module

public import Curling.Certificates

@[expose] public section

/-!
# Closing the two cases and returning to lists

Apply the same preparation to every integer seed. The two entry cases differ only in how the first pair of markers is obtained. Restarting the recurrence yields arbitrarily late occurrences of one.

Proof credit: @Qwert-ly.
-/

/- Closing the argument on the original orbit -/

namespace OMA.CurlingProof
theorem Isolated.no_isolated {w : Line} {B M : ℤ} {P Q : Marker} {R S : Row}
    (act : Actual w B M) (g : StrongPair w P Q) (p : LiveRow w P Q R)
    (q : LiveRow w Q P S) (alone : ¬ S.repeats) : False := by
  obtain ⟨_,layout⟩ := Isolated.setup act g p q alone
  obtain ⟨e,z,v,m,h,d⟩ := layout.interior
  obtain ⟨b,f⟩ := h.finalTwo d
  rcases f.ends with eq|⟨low,_⟩
  · subst b
    exact h.noSix f
  exact h.noSevenEnd (h.sevenEnd f low)
theorem Actual.impossible {w : Line} {B M : ℤ} (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ A C, LatePair z A C → LivePair z A C) → ∃ A C, LivePair z A C) : False :=
  v.protocol start (fun _ _ _ _ _ _ => Isolated.no_isolated)
    (fun _ _ _ _ _ _ => Alternating.no_two_repeating)
/-- The recurrent maximum selects the initial pair. No restriction on the seed is needed. -/
theorem Actual.contradiction {w : Line} {B M : ℤ} (v : Actual w B M) : False := by
  rcases v.top.eq_or_lt with h|h
  · subst M
    exact v.impossible (fun _ _ _ => Actual.binary_start)
  exact v.impossible (fun _ _ _ g _ _ _ => g.wide_pair (by omega))
end OMA.CurlingProof

namespace Arxiv.«0912.2382»

/-- Every nonempty starting word of integers reaches curling number one. -/
theorem curling_number_conjecture (S₀ : List ℤ) (h : S₀ ≠ []) : ∃ m, k (S S₀ m) = 1 := by
  by_contra! never
  obtain ⟨_,_,tail⟩ := OMA.CurlingProof.Orbit.prepare S₀ h never
  exact tail.actual.contradiction

/-- In fact a curling number of one occurs arbitrarily late on every orbit. -/
theorem curling_number_one_often (S₀ : List ℤ) (h : S₀ ≠ []) (N : ℕ) :
    ∃ m ≥ N, k (S S₀ m) = 1 := by
  obtain ⟨j, hit⟩ := curling_number_conjecture (S S₀ N) (S_ne_nil h N)
  rw [OMA.CurlingProof.Orbit.shift] at hit
  exact ⟨N+j, Nat.le_add_right _ _, hit⟩

end Arxiv.«0912.2382»
