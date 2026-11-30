import TreeBinarize
import CliqueScheme

/-! A conventional two-function scheme. Encoders receive only the positive
and negative parts of the sample; they are never given a target ball. -/

namespace GraphBallCompression.Scheme

open Packet TreeCharts Localization CliqueScheme
variable {V : Type}

/-- An ordinary compression pair with independent uniform budgets for retained
labeled examples and for the auxiliary string. -/
def HasEncoderDecoder (edge : V → V → Prop) (k b : Nat) : Prop :=
  ∃ (encodeSample : (V → Prop) → (V → Prop) → Wire V) (decodeBall : Wire V → Ball V),
    (∀ w z : Wire V, (∀ p, p ∈ w.sample ↔ p ∈ z.sample) → w.bits = z.bits →
      decodeBall w = decodeBall z) ∧
    ∀ pos neg : V → Prop, (∃ y, Agrees (ballMember edge) pos neg y) →
      let w := encodeSample pos neg
      w.sample.length ≤ k ∧ w.bits.length ≤ b ∧ (w.sample.map Prod.fst).Nodup ∧
      (∀ x tag, (x,tag) ∈ w.sample → if tag then pos x else neg x) ∧
      Agrees (ballMember edge) pos neg (decodeBall w)

/-- Choice fixes one correct wire for *each sample*, holding the same decoder
fixed throughout. Conversely, a pair immediately supplies the witness wire. -/
theorem encoder_decoder_iff (edge : V → V → Prop) (k b : Nat) :
    HasEncoderDecoder edge k b ↔ HasBallScheme edge k b := by
  classical
  constructor
  · rintro ⟨enc,dec,order,correct⟩
    exact ⟨dec,order,fun p n ex => ⟨enc p n,correct p n ex⟩⟩
  · rintro ⟨dec,order,correct⟩
    let enc (p n : V → Prop) : Wire V :=
      if h : ∃ y, Agrees (ballMember edge) p n y then (correct p n h).choose else ⟨[],[]⟩
    refine ⟨enc,dec,order,?_⟩
    intro p n ex
    simpa only [enc,dif_pos ex] using (correct p n ex).choose_spec

theorem treewidth [DecidableEq V] (vertices : List V) (all : ∀ v, v ∈ vertices)
    (unique : vertices.Nodup) (edge : V → V → Prop) (t : Nat)
    (width : TreeBinarize.TreewidthAtMost edge t) :
    HasEncoderDecoder edge (4*(t+1)+3) (18*(t+1)+13) :=
  (encoder_decoder_iff ..).mpr
    (TreeBinarize.treewidth_ball_scheme vertices all unique edge t width)

theorem cliquewidth (edge : V → V → Prop) (t : Nat) (width : HasCliqueWidthAtMost edge t) :
    HasEncoderDecoder edge (4*t+3) (18*t+13) :=
  (encoder_decoder_iff ..).mpr (cliquewidth_ball_scheme edge t width)

end GraphBallCompression.Scheme

#print axioms GraphBallCompression.Scheme.treewidth
#print axioms GraphBallCompression.Scheme.cliquewidth
