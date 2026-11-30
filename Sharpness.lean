import IncidenceTree
import IncidenceClique
import IncidenceCounting
import Scheme

/-! The same explicit graph witnesses the worst-case linear order for both
width parameters in the very same ordinary labeled-message model. -/

namespace GraphBallCompression.Sharpness
open Incidence TreeBinarize CliqueScheme Scheme

/-- For every width ceiling t ≥ 2, an explicit graph of both widths ≤ t
forces t ≤ 6(p+b)+5 for any ordinary proper encoder/decoder with point
budget p and auxiliary-bit budget b. The constants are not asserted optimal. -/
theorem graph_width_lower (t : Nat) (ht : 2 ≤ t) :
    ∃ k : Nat, Nonempty (Vertex k) ∧ TreewidthAtMost (@Incidence.adjacent k) t ∧
      HasCliqueWidthAtMost (@Incidence.adjacent k) (k+2) ∧ k+2 ≤ t ∧
      ∀ p b, HasEncoderDecoder (@Incidence.adjacent k) p b → t ≤ 6*(p+b)+5 := by
  let n := (t-2)/2
  have width : 2*n+2 ≤ t := by dsimp [n]; omega
  obtain ⟨decomp⟩ := incidence_treewidth (2*n)
  let wider : RootedDecomposition (@Incidence.adjacent (2*n)) t :=
    { nodes := decomp.nodes, rooted := decomp.rooted, closed := decomp.closed,
      bag := decomp.bag, listed := decomp.listed, model := decomp.model,
      width := fun i => Nat.le_trans (decomp.width i) (by omega) }
  refine ⟨2*n, ⟨Sum.inr (fun _ => false)⟩, ⟨wider⟩,
    IncidenceClique.incidence_cliquewidth _, width, ?_⟩
  intro p b pair
  have count := incidence_scheme_lower n p b ((encoder_decoder_iff ..).mp pair)
  dsimp [n] at count
  omega

end GraphBallCompression.Sharpness

#print axioms GraphBallCompression.Sharpness.graph_width_lower
