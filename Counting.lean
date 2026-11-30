import Std

/-! A counting lower bound for ordinary labeled sample compression on a
shattered even-sized set. Each pair of fixed coordinates records absence, a
positive sign, or a negative sign in each coordinate, with no message order.
-/

namespace GraphBallCompression.Counting

abbrev PairCode := Option Bool × Option Bool
private def blank : PairCode := (none,none)

/-- Number of retained signed examples. -/
def retained (s : List PairCode) : Nat :=
  (s.map (fun p => p.1.toList.length + p.2.toList.length)).sum

private def nonblank : List PairCode :=
  [(none,some false),(none,some true),(some false,none),(some true,none),
   (some false,some false),(some false,some true),(some true,some false),(some true,some true)]

private theorem member_nonblank (p : PairCode) (h : p ≠ blank) : p ∈ nonblank := by
  rcases p with ⟨a,b⟩
  cases a with
  | none =>
    cases b with
    | none => exact (h rfl).elim
    | some v => cases v <;> decide
  | some u =>
    cases b with
    | none => cases u <;> decide
    | some v => cases u <;> cases v <;> decide

private theorem signature_positive (p : PairCode) (h : p ≠ blank) :
    0 < p.1.toList.length + p.2.toList.length := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp_all [blank]

private def patterns : Nat → Nat → List (List PairCode)
  | 0,_ => [[]]
  | n+1,0 => (patterns n 0).map (blank :: ·)
  | n+1,k+1 =>
    (patterns n (k+1)).map (blank :: ·) ++
    nonblank.flatMap (fun v => (patterns n k).map (v :: ·))

private theorem in_patterns {s : List PairCode} (k : Nat) (hk : retained s ≤ k) :
    s ∈ patterns s.length k := by
  induction s generalizing k with
  | nil => simp [patterns]
  | cons v tail ih =>
    have h := hk
    change v.1.toList.length + v.2.toList.length + retained tail ≤ k at h
    by_cases eq : v = blank
    · subst v
      have ht : retained tail ≤ k := by simpa [blank] using h
      cases k <;> simp [patterns,ih _ ht]
    · have pos := signature_positive v eq
      cases k with
      | zero => omega
      | succ k =>
        have ht : retained tail ≤ k := by omega
        apply List.mem_append_right
        exact List.mem_flatMap.mpr
          ⟨v,member_nonblank v eq,List.mem_map.mpr ⟨tail,ih k ht,rfl⟩⟩

private theorem flat_length {A B : Type} (xs : List A) (f : A → List B) (c : Nat)
    (fixed : ∀ x, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [fixed, ih, Nat.succ_mul, Nat.add_comm]

private theorem patterns_length (n k : Nat) : (patterns n k).length ≤ 2^n * 8^k := by
  induction n generalizing k with
  | zero =>
    simp only [patterns,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_zero,Nat.one_mul]
    exact Nat.pow_pos (by decide)
  | succ n ih =>
    cases k with
    | zero =>
      simp only [patterns,List.length_map,Nat.pow_zero,Nat.mul_one,Nat.pow_succ]
      have h := ih 0
      simp at h
      omega
    | succ k =>
      simp only [patterns,List.length_append,List.length_map]
      rw [flat_length nonblank _ (patterns n k).length (fun _ => List.length_map _)]
      change (patterns n (k+1)).length + 8 * (patterns n k).length ≤ _
      have h1 := ih (k+1)
      have h2 := ih k
      have eq : 2^n * 8^(k+1) = (2^n * 8^k) * 8 := by rw [Nat.pow_succ, Nat.mul_assoc]
      rw [eq] at h1
      rw [Nat.pow_succ 2, Nat.mul_right_comm (2^n) 2, eq]
      omega

private def side : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((side n).map (false :: ·) ++ (side n).map (true :: ·))

private theorem in_side {xs : List Bool} {b : Nat} (len : xs.length ≤ b) : xs ∈ side b := by
  induction b generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [side,e]
  | succ b ih =>
    cases xs with
    | nil => simp [side]
    | cons h t =>
      have small : t.length ≤ b := by simpa using len
      cases h <;> simp [side,ih small]

private theorem side_length (b : Nat) : (side b).length < 2^(b+1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    simp only [side,List.length_cons,List.length_append,List.length_map,Nat.pow_succ 2 (b+1)]
    omega

private def suffixes (b : Bool) (words : List (List Bool)) : List (List Bool) :=
  words.filterMap (fun word => match word with
    | [] => none
    | h :: rest => if b = h then some rest else none)

private theorem tails_count (words : List (List Bool)) :
    (suffixes false words).length + (suffixes true words).length ≤ words.length := by
  induction words with
  | nil => decide
  | cons x xs ih =>
    cases x with
    | nil => simpa [suffixes] using Nat.le_succ_of_le ih
    | cons b bs =>
      cases b <;> simp [suffixes] at * <;> omega

private theorem full_count (n : Nat) (words : List (List Bool))
    (covers : ∀ x : List Bool, x.length = n → x ∈ words) : 2^n ≤ words.length := by
  induction n generalizing words with
  | zero =>
    have mem := covers [] rfl
    cases words <;> simp_all
  | succ n ih =>
    have bound (b : Bool) : 2^n ≤ (suffixes b words).length := by
      apply ih
      intro x len
      exact List.mem_filterMap.mpr
        ⟨b::x,covers _ (by simp [len]),by simp⟩
    have counts := tails_count words
    have b0 := bound false
    have b1 := bound true
    rw [Nat.pow_succ]
    omega

/-- Suppose all labelings of 2n coordinates are decoded using k retained
labeled examples and at most b side bits. Then n ≤ 3k+b+1. The side array
in the statement records the unordered signed subsample in fixed coordinate
order; every pair contains exactly two ternary entries. A decoder may be
arbitrary and need not be proper. -/
theorem shattered_pair_bound (n k b : Nat)
    (decode : List PairCode → List Bool → List Bool)
    (covers : ∀ word : List Bool, word.length = 2*n →
      ∃ signed sideBits, signed.length = n ∧ retained signed ≤ k ∧
        sideBits.length ≤ b ∧ decode signed sideBits = word) :
    n ≤ 3*k+b+1 := by
  let predictions := (patterns n k).flatMap (fun s => (side b).map (decode s))
  have count : 2^(2*n) ≤ predictions.length := by
    apply full_count
    intro word length
    obtain ⟨signed,sideBits,len,kept,bits,eq⟩ := covers word length
    exact List.mem_flatMap.mpr ⟨signed,len ▸ in_patterns k kept,
      List.mem_map.mpr ⟨sideBits,in_side bits,eq⟩⟩
  have listLen : predictions.length = (patterns n k).length * (side b).length :=
    flat_length _ _ _ (fun s => List.length_map (decode s))
  rw [listLen] at count
  have h := Nat.le_trans count (Nat.mul_le_mul (patterns_length n k) (Nat.le_of_lt (side_length b)))
  have eight : 8^k = 2^(3*k) := by rw [Nat.pow_mul]
  rw [eight, ←Nat.pow_add, ←Nat.pow_add] at h
  have exp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

end GraphBallCompression.Counting

#print axioms GraphBallCompression.Counting.shattered_pair_bound
