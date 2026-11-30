import Localized
import Locator

/-! End-to-end proper compression of metric balls from a binary graph
decomposition. All public inputs to the decoder are fixed before the sample.
-/

namespace GraphBallCompression.TreeCharts

open SeparatorGeometry Locator Packet Localization

variable {V : Type}

/-- None is the empty ball (radius -1 in the paper's convention). A nonempty
ball specifies an actual vertex and an arbitrary natural radius. -/
abbrev Ball (V : Type) := Option (V × Nat)

def ballMember (edge : V → V → Prop) (b : Ball V) (x : V) : Prop :=
  match b with
  | none => False
  | some (v,r) => InBall edge v r x

private noncomputable def treeChart (vertices : List V) (edge : V → V → Prop)
    (bag : Address → List V) (link : Address → Address → Prop) (home : V → Address)
    (bit : Bool) (slots : Slots V) : Chart V V (Ball V) :=
  let shape := readShape home bit slots.first slots.second slots.third
  { domain := shape.right bag
    eligible := fun b => match b with
      | none => True
      | some (v,_) => shape.left bag v
    rows := shape.gates link bag
    rank := fixedRank vertices edge }

private theorem tree_locates (vertices : List V) (edge : V → V → Prop)
    (bag : Address → List V) (link : Address → Address → Prop)
    (home : V → Address) (home_mem : ∀ x, x ∈ bag (home x)) :
    Locates (treeChart vertices edge bag link home) (ballMember edge) := by
  classical
  rintro pos neg ⟨b,agrees⟩
  by_cases existsVertex : Nonempty V
  · let center := match b with
      | none => Classical.choice existsVertex
      | some (v,_) => v
    obtain ⟨code, origin, left, right⟩ :=
      sample_frame bag home home_mem (fun x => pos x ∨ neg x) center
    obtain ⟨bit,a,m,c,recovers,kept⟩ := pack_slots home _ code origin
    let slots : Slots V := ⟨a,m,c⟩
    refine ⟨bit, slots, b, agrees, ?_, kept, ?_⟩
    · cases b with
      | none => trivial
      | some vr =>
        change (readShape home bit a m c).left bag vr.1
        rw [recovers]
        exact left
    · change ∀ x, _ → (readShape home bit a m c).right bag x
      rw [recovers]
      exact right
  · refine ⟨false,⟨none,none,none⟩,none,?_,trivial,by simp [Slots.points],?_⟩
    · exact ⟨fun x => (existsVertex ⟨x⟩).elim, fun x => (existsVertex ⟨x⟩).elim⟩
    · exact fun x => (existsVertex ⟨x⟩).elim

/-- One decoder works for every realizable sample. It returns a ball of the
given graph and uses only a labeled subsample and bits. Its value is invariant
under any reordering or repetition of the retained labeled points.
The bags indexed by addresses may be empty at absent nodes of the binary
decomposition. Adjacency between bags only uses parent/child addresses. -/
theorem binary_tree_ball_scheme [DecidableEq V] (vertices : List V)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (edge : V → V → Prop)
    (bag : Address → List V) (link : Address → Address → Prop) (model : BagModel edge link bag)
    (treeEdges : ∀ i j, link i j → Locator.Adjacent i j)
    (t : Nat) (width : ∀ i, (bag i).length ≤ t+1) :
    ∃ decoder : Wire V → Ball V,
      (∀ a b : Wire V, (∀ p, p ∈ a.sample ↔ p ∈ b.sample) → a.bits = b.bits →
        decoder a = decoder b) ∧
      ∀ pos neg : V → Prop, (∃ y, Agrees (ballMember edge) pos neg y) →
        ∃ wire : Wire V, wire.sample.length ≤ 4*(t+1)+3 ∧ wire.bits.length ≤ 18*(t+1)+13 ∧
          (wire.sample.map Prod.fst).Nodup ∧
          (∀ x b, (x,b) ∈ wire.sample → if b then pos x else neg x) ∧
          Agrees (ballMember edge) pos neg (decoder wire) := by
  classical
  let home := fun v => (model.vertexCovered v).choose
  have home_mem (v) : v ∈ bag (home v) := (model.vertexCovered v).choose_spec
  let chart := treeChart vertices edge bag link home
  refine ⟨reconstruct vertices none chart (ballMember edge),
    reconstruct_ext vertices none chart (ballMember edge), ?_⟩
  intro pos neg realizes
  have bound (bit : Bool) (slots : Slots V) : (chart bit slots).rows.length ≤ 2*(t+1) :=
    (shape_rows all model treeEdges width (readShape home bit slots.first slots.second slots.third)).1
  have rep (bit : Bool) (slots : Slots V) : Represents (chart bit slots) (ballMember edge) := by
    intro y eligible
    cases y with
    | none =>
      refine ⟨fun _ => 0, fun _ _ => ?_⟩
      simp [ballMember, RowUnion]
    | some vr =>
      obtain ⟨v,r⟩ := vr
      refine ⟨cutoff vertices edge v r, fun x hx => ?_⟩
      exact (shape_rows all model treeEdges width
        (readShape home bit slots.first slots.second slots.third)).2 v eligible x hx r
  obtain ⟨w, len, bits, nodup, original, agree⟩ :=
    localized_scheme vertices all unique (ballMember edge) none chart (2*(t+1)) bound rep
      (tree_locates vertices edge bag link home home_mem) pos neg realizes
  exact ⟨w, by omega, by omega, nodup, original, agree⟩

end GraphBallCompression.TreeCharts

#print axioms GraphBallCompression.TreeCharts.binary_tree_ball_scheme
