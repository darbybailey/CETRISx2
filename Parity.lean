import Std

/-!
# A parity law for all eight Kimberling position sequences

Darby Bailey / CETRISx2, 14 December 2026 Eastern
Independent formalization using Lean and the standard library.

The phase words are the OEIS sequences A288729, A288733, A288736, A288741.
The two positions per phase are indexed from 1. The scanner below follows
the public problem's left-to-right, disjoint substitution convention.
See README.md for provenance, the theorem scope, and local replay.
-/

namespace CETRISx2.Kimberling

abbrev Word := List Bool

/-- A disjoint pass. A lone digit or a digit before a one is copied. -/
def scan : Word → Word
  | [] => []
  | [b] => [b]
  | false :: false :: t => true :: false :: false :: false :: scan t
  | true :: false :: t => false :: true :: scan t
  | b :: true :: t => b :: scan (true :: t)

def word : Nat → Word
  | 0 => [false, false]
  | n + 1 => scan (word n)

inductive Phase where
  | p0 | p1 | p2 | p3
  deriving DecidableEq, Repr
open Phase

def phase : Phase → Nat
  | p0 => 0
  | p1 => 1
  | p2 => 2
  | p3 => 3

/-- (110)^n followed by 00. -/
def base : Nat → Word
  | 0 => [false, false]
  | n+1 => true :: true :: false :: base n

/-- The parameter t will be the 2-adic valuation of the one-based block number. -/
def chunk : Phase → Nat → Word
  | p0, t => base (2*t)
  | p1, t => true :: false :: base (2*t)
  | p2, t => false :: base (2*t+1)
  | p3, t => false :: true :: false :: base (2*t+1)

/-- Number of trailing ones of m, i.e. the exponent of 2 in m+1. -/
def depth (m : Nat) : Nat :=
  if m % 2 = 0 then 0 else depth (m / 2) + 1
termination_by m
decreasing_by omega

theorem depth_even (m : Nat) : depth (2*m) = 0 := by
  rw [depth, if_pos (by omega)]
theorem depth_odd (m : Nat) : depth (2*m+1) = depth m + 1 := by
  rw [depth, if_neg (by omega), show (2*m+1)/2 = m by omega]

/-- First m complete blocks. -/
def part (p : Phase) : Nat → Word
  | 0 => []
  | m+1 => part p m ++ chunk p (depth m)

theorem scan_base (n : Nat) (tail : Word) :
    scan (base n ++ tail) = true :: false :: (base n ++ scan tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [base, List.cons_append, scan]
    rw [ih]

theorem scan_chunk0 (n : Nat) (tail : Word) :
    scan (chunk p0 n ++ tail) = chunk p1 n ++ scan tail := by
  exact scan_base (2*n) tail

theorem scan_chunk1 (n : Nat) (tail : Word) :
    scan (chunk p1 n ++ tail) = chunk p2 n ++ scan tail := by
  simp only [chunk, base, List.cons_append, scan, scan_base]

theorem scan_chunk2 (n : Nat) (tail : Word) :
    scan (chunk p2 n ++ tail) = chunk p3 n ++ scan tail := by
  have h := scan_base (2*n+1) tail
  rw [chunk, chunk, List.cons_append]
  change false :: scan (base (2*n+1) ++ tail) = _
  rw [h]
  rfl

theorem scan_chunk3 (n : Nat) (tail : Word) :
    scan (chunk p3 n ++ tail) =
      chunk p0 0 ++ chunk p0 (n+1) ++ scan tail := by
  simp only [chunk, List.cons_append, scan, scan_base]
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  rfl

theorem transfer {p q : Phase}
    (h : ∀ n tail, scan (chunk p n ++ tail) = chunk q n ++ scan tail)
    (m : Nat) (tail : Word) :
    scan (part p m ++ tail) = part q m ++ scan tail := by
  induction m generalizing tail with
  | zero => rfl
  | succ m ih =>
    rw [part, part, List.append_assoc, ih, h, List.append_assoc]

theorem double (m : Nat) (tail : Word) :
    scan (part p3 m ++ tail) = part p0 (2*m) ++ scan tail := by
  induction m generalizing tail with
  | zero => rfl
  | succ m ih =>
    rw [part, List.append_assoc, ih, scan_chunk3, show 2*(m+1) = 2*m+1+1 by omega]
    rw [part, part, depth_odd, depth_even]
    simp only [List.append_assoc]

theorem scan_part {p q : Phase}
    (h : ∀ n tail, scan (chunk p n ++ tail) = chunk q n ++ scan tail)
    (m : Nat) : scan (part p m) = part q m := by
  simpa [scan] using transfer h m []

theorem scan_double (m : Nat) : scan (part p3 m) = part p0 (2*m) := by
  simpa [scan] using double m []

theorem iterate_zero (k : Nat) : word (4*k) = part p0 (2^k) := by
  induction k with
  | zero =>
    change [false, false] = part p0 1
    rw [part, show depth 0 = 0 from depth_even 0]
    rfl
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by omega, word, word, word, word, ih]
    rw [scan_part scan_chunk0, scan_part scan_chunk1, scan_part scan_chunk2, scan_double]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem iterate (p : Phase) (k : Nat) :
    word (4*k + phase p) = part p (2^k) := by
  cases p <;> simp only [phase, show 3 = Nat.succ 2 by rfl, show 2 = Nat.succ 1 by rfl,
    show 1 = Nat.succ 0 by rfl, Nat.add_succ, Nat.add_zero, word, iterate_zero,
    scan_part scan_chunk0, scan_part scan_chunk1, scan_part scan_chunk2]

theorem nested (p : Phase) {m n : Nat} (h : m ≤ n) :
    ∃ tail, part p n = part p m ++ tail := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step n _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u ++ chunk p (depth n), by rw [part, hu, List.append_assoc]⟩

theorem block_prefix (p : Phase) {m k : Nat} (h : m ≤ 2^k) :
    ∃ tail, word (4*k+phase p) = part p m ++ tail := by
  rw [iterate]
  exact nested p h

/-- Discrepancy of the r-th occurrence at position j, indexed from one.
    The zero discrepancy is reflected. -/
def err (d : Bool) (r j : Nat) : Int :=
  if d then (j:Int)-2*(r:Int) else 2*(r:Int)-(j:Int)-1

/-- Even discrepancies count +1 and odd ones -1. Before w, exactly r
    occurrences of d have occurred in j positions. -/
def score (d : Bool) (r j : Nat) : Word → Int
  | [] => 0
  | b::bs =>
    if b = d then
      (if err d (r+1) (j+1) % 2 = 0 then 1 else -1) + score d (r+1) (j+1) bs
    else score d r (j+1) bs

def alt (d : Bool) : Word → Int
  | [] => 0
  | b::bs => (if b = d then (if d then -1 else 1) else 0) - alt d bs

theorem score_alt (d : Bool) (r j : Nat) (w : Word) :
    score d r j w = if j%2=0 then alt d w else - alt d w := by
  induction w generalizing r j with
  | nil => simp [score,alt]
  | cons b bs ih =>
    cases b <;> cases d <;> simp [score, alt, ih, err]
    all_goals repeat' first | omega | split

theorem alt_append (d : Bool) (u v : Word) :
    alt d (u ++ v) = alt d u + (if u.length%2=0 then alt d v else -alt d v) := by
  induction u with
  | nil => simp [alt]
  | cons b u ih =>
    simp only [List.cons_append,alt,List.length_cons,ih]
    all_goals repeat' first | omega | split

theorem base_even (t : Nat) : (base (2*t)).length % 2 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    simp only [base, List.length_cons]
    omega

theorem alt_base (d : Bool) (t : Nat) : alt d (base (2*t)) = 0 := by
  induction t with
  | zero => cases d <;> rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    cases d <;> simp [base,alt,ih]

def bias : Phase → Int
  | p0 => 0
  | p1 => -1
  | p2 => 0
  | p3 => 1

theorem chunk_even (p : Phase) (t : Nat) : (chunk p t).length % 2 = 0 := by
  have h := base_even t
  cases p <;> simp only [chunk,base,List.length_cons] <;> omega

theorem alt_chunk (d : Bool) (p : Phase) (t : Nat) : alt d (chunk p t) = bias p := by
  cases p <;> cases d <;> simp [chunk,base,alt,bias,alt_base]

theorem part_even (p : Phase) (m : Nat) : (part p m).length % 2 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [part,List.length_append]
    have h := chunk_even p (depth m)
    omega

theorem alt_part (d : Bool) (p : Phase) (m : Nat) :
    alt d (part p m) = (m:Int) * bias p := by
  induction m with
  | zero => simp [part,alt]
  | succ m ih =>
    rw [part,alt_append,if_pos (part_even p m), ih,alt_chunk]
    simp [Int.add_mul]

theorem complete (d : Bool) (p : Phase) (m : Nat) :
    score d 0 0 (part p m) = (m:Int) * bias p := by
  rw [score_alt,if_pos rfl,alt_part]

theorem law (d : Bool) (p : Phase) {m k : Nat} (h : m ≤ 2^k) :
    ∃ u v, word (4*k + phase p) = u ++ v ∧
      u = part p m ∧ score d 0 0 u = (m:Int) * bias p := by
  obtain ⟨v,hv⟩ := block_prefix p h
  exact ⟨part p m,v,hv,rfl,complete d p m⟩

/-- Binary digit sum. -/
def pop (m : Nat) : Nat :=
  if m = 0 then 0 else pop (m/2) + m%2
termination_by m
decreasing_by omega

theorem pop_zero : pop 0 = 0 := by rw [pop,if_pos rfl]

theorem pop_even (m : Nat) : pop (2*m) = pop m := by
  by_cases h : m = 0
  · subst m; rfl
  · rw [pop, if_neg (by omega), show (2*m)/2 = m by omega,show (2*m)%2 = 0 by omega, Nat.add_zero]

theorem pop_odd (m : Nat) : pop (2*m+1) = pop m + 1 := by
  rw [pop, if_neg (by omega), show (2*m+1)/2 = m by omega,show (2*m+1)%2 = 1 by omega]

theorem carry (m : Nat) : pop (m+1) + depth m = pop m + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain he|ho := Nat.mod_two_eq_zero_or_one m
    · obtain ⟨t,rfl⟩ : ∃ t, m = 2*t := ⟨m/2,by omega⟩
      rw [pop_odd,depth_even,pop_even]
    · obtain ⟨t,rfl⟩ : ∃ t, m = 2*t+1 := ⟨m/2,by omega⟩
      rw [show 2*t+1+1=2*(t+1) by omega, pop_even,depth_odd,pop_odd]
      have h := ih t (by omega)
      omega

def weight (d : Bool) : Nat := if d then 4 else 2

theorem base_count (d : Bool) (n : Nat) :
    (base n).count d = if d then 2*n else n+2 := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih =>
    cases d <;> simp [base, ih] <;> omega

theorem chunk_count (d : Bool) (p : Phase) (t : Nat) :
    (chunk p t).count d + weight d = 4 + phase p + weight d * t := by
  cases d <;> cases p <;> simp [chunk, weight,phase,base_count] <;> omega

theorem part_count (d : Bool) (p : Phase) (m : Nat) :
    (part p m).count d + weight d * pop m = (4+phase p)*m := by
  induction m with
  | zero => simp [part,pop_zero]
  | succ m ih =>
    rw [part,List.count_append,Nat.mul_succ]
    have h := chunk_count d p (depth m)
    have e := carry m
    cases d <;> simp only [weight,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem exact_law (d : Bool) (p : Phase) {m k : Nat} (h : m ≤ 2^k) :
    ∃ u v, word (4*k + phase p) = u ++ v ∧
      u.count d + weight d * pop m = (4+phase p)*m ∧
      score d 0 0 u = (m:Int) * bias p := by
  obtain ⟨v,hv⟩ := block_prefix p h
  exact ⟨part p m,v,hv,part_count d p m,complete d p m⟩

theorem base_fragment (d : Bool) (t j : Nat) :
    -1 ≤ alt d ((base (2*t)).take j) ∧ alt d ((base (2*t)).take j) ≤ 1 := by
  induction t generalizing j with
  | zero =>
    rcases j with _ | _ | j <;> cases d <;> simp [base,alt]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega]
    rcases j with _ | _ | _ | _ | _ | _ | j
    all_goals try (cases d <;> simp [base,alt])
    all_goals have h := ih j; omega

theorem fragment (d : Bool) (p : Phase) (t j : Nat) :
    bias p - 1 ≤ alt d ((chunk p t).take j) ∧
    alt d ((chunk p t).take j) ≤ bias p + 1 := by
  cases p with
  | p0 => exact base_fragment d t j
  | p1 =>
    rcases j with _ | _ | j
    all_goals try (cases d <;> simp [chunk,alt,bias])
    all_goals have h := base_fragment false t j; have h' := base_fragment true t j; omega
  | p2 =>
    rcases j with _ | _ | _ | _ | j
    all_goals try (cases d <;> simp [chunk,base,alt,bias])
    all_goals have h := base_fragment false t j; have h' := base_fragment true t j; omega
  | p3 =>
    rcases j with _ | _ | _ | _ | _ | _ | j
    all_goals try (cases d <;> simp [chunk,base,alt,bias])
    all_goals have h := base_fragment false t j; have h' := base_fragment true t j; omega

/-- The rank threshold up to block m, with subtraction exact by part_count. -/
def rank (d : Bool) (p : Phase) (m : Nat) : Nat :=
  (4+phase p)*m - weight d * pop m

theorem count_rank (d : Bool) (p : Phase) (m : Nat) :
    (part p m).count d = rank d p m := by
  unfold rank
  have h := part_count d p m
  omega

theorem pop_pow (k : Nat) : pop (2^k) = 1 := by
  induction k with
  | zero => exact (pop_odd 0).trans (by rw [pop_zero])
  | succ k ih => rw [Nat.pow_succ, Nat.mul_comm, pop_even, ih]

theorem bracket_aux (d : Bool) (p : Phase) (n b : Nat) (h : n < rank d p b) :
    ∃ m, rank d p m ≤ n ∧ n < rank d p (m+1) := by
  induction b with
  | zero => simp [rank] at h
  | succ b ih =>
    by_cases e : rank d p b ≤ n
    · exact ⟨b,e,h⟩
    · exact ih (by omega)

theorem bracket (d : Bool) (p : Phase) (n : Nat) :
    ∃ m, rank d p m ≤ n ∧ n < rank d p (m+1) := by
  apply bracket_aux d p n (2^(n+1))
  have h : n + 1 < 2^(n+1) := Nat.lt_two_pow_self
  have hw : weight d ≤ 4 := by cases d <;> decide
  rw [rank,pop_pow,Nat.mul_one,Nat.add_mul]
  omega

theorem count_take (d : Bool) (w : Word) (n : Nat) (h : n ≤ w.count d) :
    ∃ j, (w.take j).count d = n := by
  induction w generalizing n with
  | nil => exact ⟨0,by simp at *; omega⟩
  | cons b bs ih =>
    by_cases hz : n = 0
    · exact ⟨0,by simp [hz]⟩
    by_cases he : b = d
    · subst b
      simp at h
      obtain ⟨j,hj⟩ := ih (n-1) (by omega)
      exact ⟨j+1,by simp [hj]; omega⟩
    · simp [he] at h
      obtain ⟨j,hj⟩ := ih n h
      exact ⟨j+1,by simp [he,hj]⟩

theorem alt_empty (d : Bool) (w : Word) (h : w.count d = 0) : alt d w = 0 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    by_cases he : b = d
    · simp [he] at h
    · simp [he] at h
      simp [alt,he,ih h]

open List in
theorem alt_stable (d : Bool) {u v : Word} (h : u <+: v) (e : u.count d = v.count d) :
    alt d u = alt d v := by
  obtain ⟨t,rfl⟩ := h
  rw [List.count_append] at e
  have ht : t.count d = 0 := by omega
  rw [alt_append,alt_empty d t ht]
  simp

open List in
theorem score_stable (d : Bool) (p : Phase) {k l : Nat} {u v : Word}
    (hu : u <+: part p k) (hv : v <+: part p l) (e : u.count d = v.count d) :
    score d 0 0 u = score d 0 0 v := by
  have liftA : part p k <+: part p (k+l) := by
    obtain ⟨t,ht⟩ := nested p (show k ≤ k+l by omega)
    exact ⟨t,ht.symm⟩
  have liftB : part p l <+: part p (k+l) := by
    obtain ⟨t,ht⟩ := nested p (show l ≤ k+l by omega)
    exact ⟨t,ht.symm⟩
  rw [score_alt, score_alt,if_pos rfl,if_pos rfl]
  cases List.prefix_or_prefix_of_prefix (hu.trans liftA) (hv.trans liftB) with
  | inl h => exact alt_stable d h e
  | inr h => exact (alt_stable d h e.symm).symm

/-- A prefix of some finite phase iterate, hence of the stabilized phase stream. -/
def seen (p : Phase) (u : Word) : Prop :=
  ∃ k v, word (4*k + phase p) = u ++ v

theorem seen_part (p : Phase) (u : Word) :
    seen p u ↔ ∃ m, List.IsPrefix u (part p m) := by
  constructor
  · rintro ⟨k,v,h⟩
    rw [iterate] at h
    exact ⟨2^k,v,h.symm⟩
  · rintro ⟨m,v,h⟩
    obtain ⟨t,ht⟩ := block_prefix p (show m ≤ 2^m from Nat.le_of_lt Nat.lt_two_pow_self)
    exact ⟨m,v++t,by rw [ht,← h,List.append_assoc]⟩

theorem build (d : Bool) (p : Phase) {m n : Nat}
    (lo : rank d p m ≤ n) (hi : n < rank d p (m+1)) :
    ∃ u, seen p u ∧ u.count d = n ∧
      ((m:Int)+1)*bias p - 1 ≤ score d 0 0 u ∧ score d 0 0 u ≤ ((m:Int)+1)*bias p + 1 := by
  rw [← count_rank,part,List.count_append,count_rank] at hi
  obtain ⟨j,hj⟩ := count_take d (chunk p (depth m)) (n - rank d p m) (by omega)
  refine ⟨part p m ++ (chunk p (depth m)).take j,?_,?_,?_⟩
  · apply (seen_part p _).mpr
    refine ⟨m+1,?_⟩
    rw [part]
    obtain ⟨v,hv⟩ := List.take_prefix j (chunk p (depth m))
    exact ⟨v, by rw [List.append_assoc,hv]⟩
  · rw [List.count_append,count_rank,hj]
    omega
  · rw [score_alt,if_pos rfl,alt_append,if_pos (part_even p m),alt_part,Int.add_mul,Int.one_mul]
    have h := fragment d p (depth m) j
    omega

/-- Every rank n is attained. All prefixes with n occurrences satisfy the
    same signed bound, including through runs of empty blocks for digit d. -/
theorem all_ranks (d : Bool) (p : Phase) (n : Nat) :
    ∃ m, rank d p m ≤ n ∧ n < rank d p (m+1) ∧
      (∃ u, seen p u ∧ u.count d = n) ∧
      ∀ u, seen p u → u.count d = n →
        ((m:Int)+1)*bias p - 1 ≤ score d 0 0 u ∧
        score d 0 0 u ≤ ((m:Int)+1)*bias p + 1 := by
  obtain ⟨m,lo,hi⟩ := bracket d p n
  obtain ⟨v,hv,ev,b⟩ := build d p lo hi
  refine ⟨m,lo,hi,⟨v,hv,ev⟩,?_⟩
  intro u hu eu
  obtain ⟨k,hk⟩ := (seen_part p u).mp hu
  obtain ⟨l,hl⟩ := (seen_part p v).mp hv
  rw [score_stable d p hk hl (eu.trans ev.symm)]
  exact b

theorem pop_le (m : Nat) : pop m ≤ m := by
  induction m with
  | zero => simp [pop_zero]
  | succ m ih => have h := carry m; omega

theorem pop_bits (k m : Nat) (h : m < 2^k) : pop m ≤ k := by
  induction k generalizing m with
  | zero =>
    rw [Nat.pow_zero] at h
    simp [show m = 0 by omega, pop_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hb := ih (m/2) (by omega)
    rw [pop]
    split <;> omega

/-- A finite, division-free error estimate about the limiting slope.
    Even phases already have the stronger uniform +-1 estimate in all_ranks. -/
theorem log_bound (d : Bool) (p : Phase) (u : Word) (k : Nat)
    (hu : seen p u) (hk : u.count d < 2^k) :
    let c : Int := 4 + (phase p:Int)
    let diff := c * score d 0 0 u - bias p * (u.count d:Int);
    -(2*c + 4*(k:Int)) ≤ diff ∧ diff ≤ 2*c + 4*(k:Int) := by
  obtain ⟨m,lo,hi,_,ha⟩ := all_ranks d p (u.count d)
  obtain ⟨lb,ub⟩ := ha u hu rfl
  have sw : weight d * pop m ≤ 4 * pop m := by cases d <;> simp [weight] <;> omega
  have sn : u.count d < (4 + phase p)*(m+1) := by
    rw [rank] at hi
    omega
  rw [rank] at lo
  have hm := pop_le m
  have hb : m < 2^k → pop m ≤ k := pop_bits k m
  cases p <;> simp only [phase,bias,Int.mul_zero,Int.one_mul,Int.neg_mul,Int.zero_mul,
    Int.natCast_zero,Int.add_zero] at * <;> omega

#print axioms iterate
#print axioms complete
#print axioms exact_law
#print axioms all_ranks
#print axioms log_bound

end CETRISx2.Kimberling
