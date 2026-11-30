import Compression
import Packet

/-!
A single public decoder for all samples and targets. A chart is the part of a
fixed geometry selected by three sample markers and a mode bit. Its traces
must have the public prefix representation on the chart's domain only.
-/

namespace GraphBallCompression.Localization

open GraphBallCompression Packet

variable {X I Y : Type}

structure Chart (X I Y : Type) where
  domain : X → Prop
  eligible : Y → Prop
  rows : List I
  rank : I → X → Nat

def Represents (ch : Chart X I Y) (member : Y → X → Prop) : Prop :=
  ∀ y, ch.eligible y → ∃ b, ∀ x, ch.domain x →
    (member y x ↔ RowUnion ch.rows ch.rank b x)

def Agrees (member : Y → X → Prop) (pos neg : X → Prop) (y : Y) : Prop :=
  (∀ x, pos x → member y x) ∧ (∀ x, neg x → ¬ member y x)

/-- This test depends only on the decoded message, public chart and candidate. -/
def Passes (ch : Chart X I Y) (member : Y → X → Prop)
    (d : Data X) (y : Y) : Prop :=
  ch.eligible y ∧
    (∀ i ∈ ch.rows, (i,true) ∈ ch.rows.zip d.active → ∀ x, ch.domain x →
      (∀ p ∈ d.pos, ch.rank i x ≤ ch.rank i p) → member y x) ∧
    (∀ n ∈ d.neg, ¬ member y n)

private theorem passes_congr {ch : Chart X I Y} {member : Y → X → Prop}
    {v w : Data X} {y : Y} (ha : v.active = w.active)
    (hp : ∀ x, x ∈ v.pos ↔ x ∈ w.pos) (hn : ∀ x, x ∈ v.neg ↔ x ∈ w.neg) :
    Passes ch member v y ↔ Passes ch member w y := by
  simp only [Passes, ha, hp, hn]

private theorem local_witnesses (ch : Chart X I Y) (member : Y → X → Prop)
    (repr : Represents ch member) (pos neg : X → Prop) (y : Y)
    (loc : ∀ x, pos x ∨ neg x → ch.domain x) (allow : ch.eligible y)
    (correct : Agrees member pos neg y) (slots : Slots X) :
    ∃ d : Data X, d.slots = slots ∧
      d.pos.length ≤ ch.rows.length ∧ d.neg.length ≤ ch.rows.length ∧
      d.active.length ≤ ch.rows.length ∧
      (∀ x ∈ d.pos, pos x) ∧ (∀ x ∈ d.neg, neg x) ∧ Passes ch member d y ∧
      ∀ z, Passes ch member d z → Agrees member pos neg z := by
  let D := {x : X // ch.domain x}
  let fam := fun h : D → Prop => ∃ u, ch.eligible u ∧ h = fun x => member u x.val
  have rep : ∀ h, fam h → ∃ b, ∀ x, h x ↔
      RowUnion ch.rows (fun i (x : D) => ch.rank i x.val) b x := by
    rintro h ⟨u, hu, rfl⟩
    obtain ⟨b, hb⟩ := repr u hu
    exact ⟨b, fun x => hb x x.property⟩
  obtain ⟨bits, p, n, bitslen, plen, nlen, psub, nsub, tok, allok⟩ :=
    proper_bits ch.rows (fun i (x : D) => ch.rank i x.val) fam rep
      (fun x => pos x.val) (fun x => neg x.val) (fun x => member y x.val)
      ⟨y,allow,rfl⟩ (fun x => correct.1 x.val) (fun x => correct.2 x.val)
  let d : Data X := ⟨slots, p.map Subtype.val, n.map Subtype.val, bits⟩
  have transfer (z : Y) :
      Passes ch member d z ↔ ch.eligible z ∧
        Accept ch.rows (fun i (x : D) => ch.rank i x.val)
          (fun i => (i,true) ∈ ch.rows.zip bits) p n (fun x => member z x.val) := by
    constructor
    · rintro ⟨ok, plus, minus⟩
      refine ⟨ok, fun i hi ai x cover => plus i hi ai x x.property ?_, ?_⟩
      · rintro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact cover w hw
      · intro w hw
        exact minus w (List.mem_map.mpr ⟨w,hw,rfl⟩)
    · rintro ⟨ok, plus, minus⟩
      refine ⟨ok, fun i hi ai x hx cover => plus i hi ai ⟨x,hx⟩ ?_, ?_⟩
      · intro w hw
        exact cover w (List.mem_map.mpr ⟨w,hw,rfl⟩)
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact minus w hw
  refine ⟨d, rfl, by simpa [d] using plen, by simpa [d] using nlen,
    Nat.le_of_eq bitslen, ?_, ?_, (transfer y).mpr ⟨allow,tok⟩, ?_⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact psub w hw
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact nsub w hw
  · intro z pass
    obtain ⟨eligible, accepted⟩ := (transfer z).mp pass
    obtain ⟨pp, nn⟩ := allok (fun x => member z x.val) ⟨z,eligible,rfl⟩ accepted
    exact ⟨fun x hx => pp ⟨x,loc x (Or.inl hx)⟩ hx,
      fun x hx => nn ⟨x,loc x (Or.inr hx)⟩ hx⟩

/-- Domain-specific structural input. The decoder can recover the chart from
the three markers and one bit. Every non-null marker must be a sample point. -/
def Locates (chart : Bool → Slots X → Chart X I Y) (member : Y → X → Prop) : Prop :=
  ∀ (pos neg : X → Prop), (∃ y, Agrees member pos neg y) →
    ∃ mode slots y, Agrees member pos neg y ∧ (chart mode slots).eligible y ∧
      (∀ v ∈ slots.points, pos v ∨ neg v) ∧
      ∀ v, pos v ∨ neg v → (chart mode slots).domain v

variable [DecidableEq X]

private noncomputable def pick (fallback : Y) (accept : Y → Prop) : Y := by
  classical
  exact if h : ∃ y, accept y then h.choose else fallback

private theorem pick_spec (fallback : Y) (accept : Y → Prop) (h : ∃ y, accept y) :
    accept (pick fallback accept) := by
  classical
  simpa [pick,h] using h.choose_spec

/-- The sole external inputs of the reconstructed concept are the ordinary
labeled subsample and its bit string. The first bit selects the chart mode. -/
noncomputable def reconstruct (order : List X) (fallback : Y)
    (chart : Bool → Slots X → Chart X I Y) (member : Y → X → Prop)
    (wire : Wire X) : Y :=
  match wire.bits with
  | [] => fallback
  | mode :: bits =>
    let d := decode order ⟨wire.sample, bits⟩
    pick fallback (Passes (chart mode d.slots) member d)

theorem reconstruct_ext (order : List X) (fallback : Y)
    (chart : Bool → Slots X → Chart X I Y) (member : Y → X → Prop)
    (v w : Wire X) (same : ∀ p, p ∈ v.sample ↔ p ∈ w.sample) (bh : v.bits = w.bits) :
    reconstruct order fallback chart member v = reconstruct order fallback chart member w := by
  cases v with | mk vs vb =>
    cases w with | mk ws wb =>
      cases bh
      cases vb with
      | nil => rfl
      | cons mode bs =>
        have eq := decode_ext order (v:=⟨vs,bs⟩) (w:=⟨ws,bs⟩) same rfl
        simp only [reconstruct, eq]

/-- A fixed, sample-independent proper reconstruction function, with an actual
bounded ordinary subsample and bit string for each realizable labeling. -/
theorem localized_scheme (order : List X) (all : ∀ x, x ∈ order) (unique : order.Nodup)
    (member : Y → X → Prop) (fallback : Y) (chart : Bool → Slots X → Chart X I Y)
    (M : Nat) (bound : ∀ mode slots, (chart mode slots).rows.length ≤ M)
    (repr : ∀ mode slots, Represents (chart mode slots) member) (locate : Locates chart member)
    (pos neg : X → Prop) (realizable : ∃ y, Agrees member pos neg y) :
    ∃ wire : Wire X, wire.sample.length ≤ 2*M+3 ∧ wire.bits.length ≤ 9*M+13 ∧
      (wire.sample.map Prod.fst).Nodup ∧
      (∀ x b, (x,b) ∈ wire.sample → if b then pos x else neg x) ∧
      Agrees member pos neg (reconstruct order fallback chart member wire) := by
  classical
  obtain ⟨mode, slots, y, correct, allowed, locmem, dom⟩ := locate pos neg realizable
  let ch := chart mode slots
  obtain ⟨d, dslots, plen, nlen, alen, posmem, negmem, ypass, good⟩ :=
    local_witnesses ch member (repr mode slots) pos neg y dom allowed correct slots
  let sign := fun v => decide (pos v)
  have positive : ∀ v ∈ d.pos, sign v = true := fun v h => decide_eq_true (posmem v h)
  have noPos (v : X) (h : neg v) : ¬pos v :=
    fun p => correct.2 v h (correct.1 v p)
  have negative : ∀ v ∈ d.neg, sign v = false := fun v h => decide_eq_false (noPos v (negmem v h))
  let body := encode order sign d
  let wire : Wire X := ⟨body.sample,mode :: body.bits⟩
  obtain ⟨length, size⟩ := wire_bound order sign d M unique
    (Nat.le_trans plen (bound mode slots)) (Nat.le_trans nlen (bound mode slots)) (Nat.le_trans alen (bound mode slots))
  refine ⟨wire, length, ?_, unique_sample order sign d unique, ?_, ?_⟩
  · change body.bits.length + 1 ≤ _
    change body.bits.length ≤ _ at size
    omega
  · intro x b hx
    obtain ⟨_, kept, lab⟩ := (sample_origin order sign d x b).mp hx
    have fromSample : pos x ∨ neg x := by
      rcases List.mem_append.mp kept with witnesses | locator
      · rcases List.mem_append.mp witnesses with p | n
        · exact Or.inl (posmem x p)
        · exact Or.inr (negmem x n)
      · exact locmem x (dslots ▸ locator)
    cases b with
    | true => exact of_decide_eq_true lab
    | false => exact fromSample.resolve_left (of_decide_eq_false lab)
  · let out := decode order body
    obtain ⟨slotsEq,pe,ne,ae⟩ := unpack_encode order sign d all positive negative
    have equivalence (z : Y) : Passes (chart mode out.slots) member out z ↔ Passes ch member d z := by
      rw [show out.slots = slots from slotsEq.trans dslots]
      exact passes_congr ae pe ne
    let ok := Passes (chart mode out.slots) member out
    have accepted := pick_spec fallback ok ⟨y,(equivalence y).mpr ypass⟩
    exact good _ ((equivalence _).mp accepted)

end GraphBallCompression.Localization

#print axioms GraphBallCompression.Localization.localized_scheme
#print axioms GraphBallCompression.Localization.reconstruct_ext
