import Parity

/-!
# Explicit convergence of the eight discrepancy parity shares

An integer-only epsilon argument. The same threshold works for every
phase and both digits. The final theorem uses reduced rational targets.
-/

namespace CETRISx2.Kimberling
open Phase

theorem square_le_pow (k : Nat) (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction h with
  | refl => decide
  | @step k h ih =>
    have h4 := Nat.mul_le_mul_right k h
    rw [Nat.pow_succ,Nat.mul_succ,Nat.succ_mul]
    have hk : k ≥ 4 := h
    omega

def threshold (q : Nat) : Nat := 2^(22*q + 4)

theorem precision_bound (q n : Nat) (hn : threshold q ≤ n) :
    q * (18 + 4*n.log2) < n := by
  unfold threshold at hn
  have hn0 : n ≠ 0 := by
    have : 0 < 2^(22*q+4) := Nat.pow_pos (by decide)
    omega
  have hk := (Nat.le_log2 hn0).mpr hn
  have h1 := Nat.mul_le_mul_left q (show 18 + 4*n.log2 ≤ 22*n.log2 by omega)
  have h2 := Nat.mul_lt_mul_of_pos_right (show 22*q < n.log2 by omega)
    (show 0 < n.log2 by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm q 22] at h1
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2
    (Nat.le_trans (square_le_pow _ (by omega)) (Nat.log2_self_le hn0)))

theorem signed_limit (q : Nat) (d : Bool) (p : Phase) (u : Word)
    (hu : seen p u) (hn : threshold q ≤ u.count d) :
    q * ((4 + (phase p:Int)) * score d 0 0 u -
      bias p * (u.count d:Int)).natAbs < u.count d := by
  have h := log_bound d p u ((u.count d).log2+1) hu Nat.lt_log2_self
  have hp : phase p ≤ 3 := by cases p <;> decide
  apply Nat.lt_of_le_of_lt _ (precision_bound q (u.count d) hn)
  apply Nat.mul_le_mul_left
  dsimp at h
  omega

/-- Number of even discrepancies among the chosen digit's occurrences. -/
def evens (d : Bool) (r j : Nat) : Word → Nat
  | [] => 0
  | b::bs =>
    if b = d then
      (if err d (r+1) (j+1) % 2 = 0 then 1 else 0) + evens d (r+1) (j+1) bs
    else evens d r (j+1) bs

theorem score_evens (d : Bool) (r j : Nat) (w : Word) :
    score d r j w = 2 * (evens d r j w : Int) - (w.count d:Int) := by
  induction w generalizing r j with
  | nil => simp [score,evens]
  | cons b bs ih =>
    by_cases h : b = d
    · subst b
      simp [score,evens,ih]
      split <;> omega
    · simp [score,evens,ih,h]

def num : Phase → Nat
  | p0 => 1
  | p1 => 2
  | p2 => 1
  | p3 => 4

def den : Phase → Nat
  | p0 => 2
  | p1 => 5
  | p2 => 2
  | p3 => 7

theorem even_limit (q : Nat) (d : Bool) (p : Phase) (u : Word)
    (hu : seen p u) (hn : threshold q ≤ u.count d) :
    q * ((den p:Int) * (evens d 0 0 u:Int) -
      (num p:Int) * (u.count d:Int)).natAbs < u.count d := by
  have h := signed_limit q d p u hu hn
  rw [score_evens] at h
  apply Nat.lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_left
  cases p <;> simp [num,den,phase,bias] <;> omega

/-- Uniform natural-precision convergence in all eight streams.
    At every sufficiently large rank an actual scan prefix realizes it,
    and every such prefix meets both signed and even-share targets. -/
theorem uniform_limit :
    ∀ q : Nat, 0 < q → ∃ N : Nat, ∀ (d : Bool) (p : Phase) (n : Nat), N ≤ n →
      (∃ u, seen p u ∧ u.count d = n) ∧
      ∀ u, seen p u → u.count d = n →
        q * ((4 + (phase p:Int)) * score d 0 0 u - bias p * (n:Int)).natAbs < n ∧
        q * ((den p:Int) * (evens d 0 0 u:Int) - (num p:Int) * (n:Int)).natAbs < n := by
  intro q _
  refine ⟨threshold q,?_⟩
  intro d p n hn
  obtain ⟨_,_,_,hu,_⟩ := all_ranks d p n
  refine ⟨hu,?_⟩
  intro u h e
  subst n
  exact ⟨signed_limit q d p u h hn, even_limit q d p u h hn⟩

#print axioms signed_limit
#print axioms score_evens
#print axioms even_limit
#print axioms uniform_limit

end CETRISx2.Kimberling
