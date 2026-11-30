import Std

/-!
An ordinary labeled sample and one bit string for three sample locators,
two witness sets and an activity mask. Scanning a fixed public vertex
enumeration makes decoding independent of the order of the transmitted
sample. A locator uses one bit per retained point, with all zeros for null.
-/

namespace GraphBallCompression.Packet

variable {X : Type} [DecidableEq X]

structure Slots (X : Type) where
  first : Option X
  second : Option X
  third : Option X

structure Data (X : Type) where
  slots : Slots X
  pos : List X
  neg : List X
  active : List Bool

structure Wire (X : Type) where
  sample : List (X × Bool)
  bits : List Bool

def Slots.points (s : Slots X) : List X :=
  [s.first, s.second, s.third].filterMap id

def Data.points (d : Data X) : List X := d.pos ++ d.neg ++ d.slots.points

private def canonical (order entries : List X) : List X :=
  order.filter fun x => decide (x ∈ entries)

private def slotFlags (s : Option X) (x : X) : Bool := decide (s = some x)

private def witnessFlag (d : Data X) (x : X) : Bool := decide (x ∈ d.pos ∨ x ∈ d.neg)

private def serialize (xs : List X) (d : Data X) : List Bool :=
  xs.map (slotFlags d.slots.first) ++
    (xs.map (slotFlags d.slots.second) ++
      (xs.map (slotFlags d.slots.third) ++ (xs.map (witnessFlag d) ++ d.active)))

def encode (order : List X) (sign : X → Bool) (d : Data X) : Wire X :=
  let xs := canonical order d.points
  ⟨xs.map (fun x => (x, sign x)), serialize xs d⟩

private def selectFlags : List X → List Bool → List X
  | x :: xs, b :: bs => if b then x :: selectFlags xs bs else selectFlags xs bs
  | _, _ => []

private def readField (xs : List X) (bits : List Bool) : List X × List Bool :=
  (selectFlags xs (bits.take xs.length), bits.drop xs.length)

private def readFields (xs : List X) (isPos : X → Bool) (bits : List Bool) : Data X :=
  let a := readField xs bits
  let b := readField xs a.2
  let c := readField xs b.2
  let w := readField xs c.2
  ⟨⟨a.1.head?, b.1.head?, c.1.head?⟩, w.1.filter isPos, w.1.filter (fun x => !(isPos x)), w.2⟩

def decode (order : List X) (wire : Wire X) : Data X :=
  let xs := canonical order (wire.sample.map Prod.fst)
  readFields xs (fun x => decide ((x, true) ∈ wire.sample)) wire.bits

private theorem mem_canonical {x : X} {order entries : List X} :
    x ∈ canonical order entries ↔ x ∈ order ∧ x ∈ entries := by
  simp [canonical]

omit [DecidableEq X] in
private theorem selectFlags_map (xs : List X) (f : X → Bool) :
    selectFlags xs (xs.map f) = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [selectFlags, List.filter_cons, h, ih]

omit [DecidableEq X] in
private theorem readField_map (xs : List X) (f : X → Bool) (rest : List Bool) :
    readField xs (xs.map f ++ rest) = (xs.filter f, rest) := by
  simp only [readField, List.take_left' (List.length_map f),
    List.drop_left' (List.length_map f), selectFlags_map]

private theorem head_slot (s : Option X) (xs : List X)
    (included : ∀ x, s = some x → x ∈ xs) :
    (xs.filter (slotFlags s)).head? = s := by
  cases s with
  | none => simp [slotFlags]
  | some y =>
    have mem := included y rfl
    clear included
    induction xs with
    | nil => simp at mem
    | cons a tail ih =>
      by_cases eq : y = a
      · subst a
        simp [List.filter_cons, slotFlags]
      · exact (by simpa [List.filter_cons, slotFlags, eq] using ih ((List.mem_cons.mp mem).resolve_left eq))

private theorem decode_encode_full (order : List X) (sign : X → Bool) (d : Data X)
    (total : ∀ x, x ∈ order) :
    decode order (encode order sign d) =
      let xs := canonical order d.points
      let witnesses := xs.filter (witnessFlag d)
      ⟨d.slots, witnesses.filter (fun x => decide ((x,true) ∈ (encode order sign d).sample)),
        witnesses.filter (fun x => !(decide ((x,true) ∈ (encode order sign d).sample))), d.active⟩ := by
  let xs := canonical order d.points
  have normalize : canonical order xs = xs := by
    apply List.filter_congr
    intro x hx
    simp [xs, mem_canonical, hx]
  have rr : canonical order ((encode order sign d).sample.map Prod.fst) = xs := by
    simpa [encode, xs, List.map_map, Function.comp_def] using normalize
  have loc (s : Option X) (hs : s ∈ [d.slots.first, d.slots.second, d.slots.third]) :
      (xs.filter (slotFlags s)).head? = s := by
    apply head_slot
    intro x eq
    apply mem_canonical.mpr
    refine ⟨total x, ?_⟩
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨s, hs, eq⟩
  have first := loc _ (List.Mem.head _)
  have second := loc _ (List.Mem.tail _ (List.Mem.head _))
  have third := loc _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  unfold decode
  rw [rr]
  change readFields xs _ (serialize xs d) = _
  simp only [readFields, serialize, readField_map, first, second, third]
  rfl

private theorem mem_labeled (order : List X) (sign : X → Bool) (d : Data X) (x : X) (b : Bool) :
    (x,b) ∈ (encode order sign d).sample ↔ x ∈ canonical order d.points ∧ sign x = b := by
  change (x,b) ∈ (canonical order d.points).map (fun y => (y,sign y)) ↔ _
  constructor
  · intro h
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, hb⟩
    exact List.mem_map.mpr ⟨x, hx, by simp [hb]⟩

/-- Recovers the exact locators and mask and the membership of both witness
sets. Repetitions in the original lists carry no information. -/
theorem unpack_encode (order : List X) (sign : X → Bool) (d : Data X)
    (total : ∀ x, x ∈ order) (hp : ∀ x ∈ d.pos, sign x = true)
    (hn : ∀ x ∈ d.neg, sign x = false) :
    let out := decode order (encode order sign d)
    out.slots = d.slots ∧ (∀ x, x ∈ out.pos ↔ x ∈ d.pos) ∧
      (∀ x, x ∈ out.neg ↔ x ∈ d.neg) ∧ out.active = d.active := by
  dsimp only
  rw [decode_encode_full order sign d total]
  simp only
  refine ⟨True.intro, ?_, ?_, True.intro⟩
  · intro x
    simp only [List.mem_filter, witnessFlag, decide_eq_true_eq, mem_labeled]
    constructor
    · rintro ⟨⟨_, p | n⟩, _, s⟩
      · exact p
      · simp [hn x n] at s
    · intro p
      have keep : x ∈ canonical order d.points := mem_canonical.mpr ⟨total x, by simp [Data.points,p]⟩
      exact ⟨⟨keep, Or.inl p⟩, keep, hp x p⟩
  · intro x
    simp only [List.mem_filter, witnessFlag, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, mem_labeled]
    constructor
    · rintro ⟨⟨keep, p | n⟩, no⟩
      · exact False.elim (no ⟨keep, hp x p⟩)
      · exact n
    · intro n
      have keep : x ∈ canonical order d.points := mem_canonical.mpr ⟨total x, by simp [Data.points,n]⟩
      exact ⟨⟨keep, Or.inr n⟩, by simp [hn x n]⟩

/-- Input order and multiplicity of an ordinary labeled subsample are invisible
to the decoder, as long as labeled membership and the bit string are fixed. -/
theorem decode_ext (order : List X) {v w : Wire X}
    (sampleEq : ∀ p, p ∈ v.sample ↔ p ∈ w.sample) (bitsEq : v.bits = w.bits) :
    decode order v = decode order w := by
  have xs : canonical order (v.sample.map Prod.fst) = canonical order (w.sample.map Prod.fst) := by
    apply List.filter_congr
    intro x _
    have eqv : x ∈ v.sample.map Prod.fst ↔ x ∈ w.sample.map Prod.fst := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨p, h, eq⟩
        exact ⟨p,(sampleEq p).mp h,eq⟩
      · rintro ⟨p, h, eq⟩
        exact ⟨p,(sampleEq p).mpr h,eq⟩
    simp [eqv]
  have signs : (fun x => decide ((x,true) ∈ v.sample)) = (fun x => decide ((x,true) ∈ w.sample)) := by
    funext x
    simp [sampleEq]
  simp [decode, xs, signs, bitsEq]

private theorem length_le_of_nodup_subset {a b : List X} (ha : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp ha
    have hx := sub (List.Mem.head _)
    have rest : xs ⊆ b.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne (fun eq : y = x => fresh (eq ▸ hy))).mpr
      exact sub (List.Mem.tail _ hy)
    have le := ih tail rest
    rw [List.length_erase_of_mem hx] at le
    have nonempty : b.length ≠ 0 := by
      intro h
      simp [List.length_eq_zero_iff.mp h] at hx
    simp only [List.length_cons]
    omega

/-- Each retained vertex occurs at most once even when it is used in several
roles. Its sign travels with the vertex, as part of the labeled subsample. -/
theorem unique_sample (order : List X) (sign : X → Bool) (d : Data X) (unique : order.Nodup) :
    ((encode order sign d).sample.map Prod.fst).Nodup := by
  have h : (canonical order d.points).Nodup := unique.sublist (List.filter_sublist)
  simpa [encode, List.map_map, Function.comp_def] using h

/-- All signed points on the wire have their original labels and were retained
as a locator or as a witness. -/
theorem sample_origin (order : List X) (sign : X → Bool) (d : Data X) (x : X) (b : Bool) :
    (x,b) ∈ (encode order sign d).sample ↔ x ∈ order ∧ x ∈ d.points ∧ sign x = b := by
  rw [mem_labeled, mem_canonical]
  simp [and_assoc]

/-- The main mode needs at most 2m+3 sample elements and 9m+12 auxiliary
bits in this one-hot implementation. The activity vector can be read only
after the locators because its length need not be available to the parser. -/
theorem wire_bound (order : List X) (sign : X → Bool) (d : Data X) (m : Nat)
    (unique : order.Nodup) (p : d.pos.length ≤ m) (n : d.neg.length ≤ m)
    (a : d.active.length ≤ m) :
    (encode order sign d).sample.length ≤ 2*m+3 ∧
    (encode order sign d).bits.length ≤ 9*m+12 := by
  let xs := canonical order d.points
  have hslots : d.slots.points.length ≤ 3 := List.length_filterMap_le id _
  have hs : xs.length ≤ d.points.length := by
    apply length_le_of_nodup_subset
    · exact unique.sublist (List.filter_sublist)
    · intro x hx
      exact (mem_canonical.mp hx).2
  simp only [Data.points, List.length_append] at hs
  change (xs.map _).length ≤ _ ∧ (serialize xs d).length ≤ _
  simp only [serialize, List.length_append, List.length_map]
  omega

end GraphBallCompression.Packet

#print axioms GraphBallCompression.Packet.unpack_encode
#print axioms GraphBallCompression.Packet.wire_bound
#print axioms GraphBallCompression.Packet.decode_ext
#print axioms GraphBallCompression.Packet.unique_sample
