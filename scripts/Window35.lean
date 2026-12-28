module

import Curling.Certificates

/-!
# A local obstruction to reducing 36 by one

Run with `lake env lean scripts/Window35.lean`. This file is separate
from the solution. The periodic counts below are test data for the finite
conditions. They cannot describe an infinite orbit in the proof.

Every factor of length at most 34 has a legal extension at some phase
of the same cycle. All windows through length 35 obey the order and
adjacency tests. A 36th return always completes a cube of period 12.
-/

-- The earlier finite tests are kept here solely to examine their limits.
namespace OMA.F1.WindowDigits
def digit (w i : ℕ) : ℕ := w / 10^i % 10
def read (w j : ℕ) : ℕ := digit w (j-1)
def echo (w q m : ℕ) : Bool := w % 10^m == (w / 10^q) % 10^m
def append (w x : ℕ) : ℕ := w*10 + x
def packed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => append (packed d t) (d t)
end OMA.F1.WindowDigits

namespace OMA.CurlingSmall
open OMA.F1.WindowDigits
def anyOne (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p (n+1) || anyOne p n
def excess (w q : ℕ) : Bool :=
  echo w q (2*q-1) && decide (read w (2*q) ≤ read w (3*q))
def full (t w q : ℕ) : Bool :=
  echo w q (min t (3*q-1)-q) && decide (0 < read w q) &&
    decide (t < 3*q ∨ read w (3*q) < read w q)
def cut (t w q : ℕ) : Bool :=
  let d := read w (if q = 1 then 1 else q-1)
  echo w q (min t (3*q-2)-q) && decide (read w q = 1) &&
    decide (d < 2) && decide (d = 0 ∨ t+1 < 3*q ∨ d < read w (3*q-1))
def legal (t w x : ℕ) : Bool :=
  (if x = 0 then decide (0 < read w 1) && anyOne (full t w) (t/2)
   else if x = 1 then true else anyOne (cut t w) ((t+1)/2)) &&
    !(anyOne (excess (append w x)) ((t+1)/3))
end OMA.CurlingSmall

open OMA.CurlingSmall OMA.F1.WindowDigits

namespace Window35

def spelling : ℕ → (ℕ → ℕ) → List Bool
  | 0, _ => [false]
  | n+1, y => false :: (List.replicate (y 0) true ++ spelling n (fun i => y (i+1)))
def mask (u n i : ℕ) : Bool := read u (n+1-i) == 1
def sharp (u n : ℕ) : Prop :=
  mask u n 0 ≠ mask u n n ∧ ∀ j : Fin n,
    ∃ k : Fin (min (j.val+1) (n-j.val)),
      mask u n (j.val-k.val) ≠ mask u n (n-k.val)
def failCross (u n v m : ℕ) : Prop :=
  ∀ j : Fin (m+1), ∃ k : Fin (min n j.val + 1),
    mask u n (n-k.val) ≠ mask v m (j.val-k.val)
def blockPair (u n v m : ℕ) : Prop :=
  sharp u n ∧ sharp v m ∧ failCross u n v m ∧ failCross v m u n
instance (u n v m : ℕ) : Decidable (blockPair u n v m) := by
  unfold blockPair sharp failCross
  infer_instance

def phase (i j : ℕ) := read 212120110110 (12 - ((i+j) % 12))
def phases := List.range 12

def continues (t i : ℕ) : Bool :=
  let w := packed (phase i) t
  phases.any fun j => w == packed (phase j) t && legal t w (phase j t)

def clean (t i : ℕ) : Bool :=
  let w := packed (phase i) t
  !(anyOne (excess w) (t/3)) && !(read w 1 == 0 && read w 2 == 0)

example : phases.all (fun i => (List.range 34).all (fun j => continues (j+1) i)) = true :=
  by decide +kernel
example : phases.all (fun i => (List.range 34).all (fun j => clean (j+2) i)) = true :=
  by decide +kernel
example : phases.all (fun i => excess (packed (phase i) 36) 12) = true :=
  by decide +kernel

-- Each period gives 24 markers before the shared endpoint. Check that
-- the 12 actual spellings lie in the repeated word and have length ≤ 72.
def period := (spelling 12 (phase 0)).take 24
def repeated := period ++ period ++ period ++ period

-- A is false and C is true. The second half visits the opposite
-- marker at every position. The last endpoint closes the circuit.
theorem halfTurn : spelling 12 (phase 0) = period ++ [false] ∧
    period.length = 24 ∧ period.drop 12 ++ period.take 12 = period.map Bool.not :=
  by decide +kernel

-- Start at the first C and count A's between C's. The new counts
-- start at offset 5 in exactly the same 12-count word.
theorem fromC : period.drop 1 ++ period.take 1 ++ [true] =
    (spelling 12 (phase 5)).map Bool.not := by decide +kernel

example : phases.all (fun i =>
    let word := spelling 35 (phase i)
    let start := (spelling i (phase 0)).length - 1
    decide (start < 24 ∧ word.length ≤ 72) &&
      word == (repeated.drop start).take word.length) = true := by decide +kernel

def bits (s : List Bool) := s.foldl (fun acc b => 10*acc + (if b then 1 else 0)) 0
def marker (i n : ℕ) := bits ((repeated.drop i).take (n+1))
def hard (a n : ℕ) : Bool := by
  let d : Decidable (sharp a n) := by unfold sharp; infer_instance
  exact @decide (sharp a n) d

-- Check even the words spanning different windows. The pair (a,n)
-- stores n+1 digits, so a leading zero is significant.
def pool := ((List.range 24).flatMap fun i =>
  (List.range 72).filterMap fun n =>
    let a := marker i n
    if hard a n then some (a,n) else none).eraseDups

example : (pool.length == 10 && pool.all fun x => pool.all fun y =>
    !(decide (blockPair x.1 x.2 y.1 y.2))) = true := by decide +kernel

-- The two pairs used to reject four of the 36-count candidates
-- are exchanged by the same marker swap, with leading zeros retained.
def opposite (u v n : ℕ) : Bool :=
  (List.range (n+1)).all fun i => mask u n i != mask v n i

example : (opposite 1010010100110101101011001101 110101101011001010010100110010 29 &&
    opposite 101001010011010110101100101001101 11010110101100101001010011010110010 34)
    = true := by decide +kernel

end Window35
