import CliqueWidth
import CliqueCharts
import TreeCharts

/-!
Transport an ordinary graph-ball compression scheme across a vertex bijection.
The public decoder maps the received points one by one and copies the bits.
-/

namespace GraphBallCompression.CliqueScheme

open Packet Localization TreeCharts SeparatorGeometry

variable {V W : Type}

def HasBallScheme (edge : V → V → Prop) (pointBound bitBound : Nat) : Prop :=
  ∃ decoder : Wire V → Ball V,
    (∀ a b : Wire V, (∀ p, p ∈ a.sample ↔ p ∈ b.sample) → a.bits = b.bits →
      decoder a = decoder b) ∧
    ∀ pos neg : V → Prop, (∃ y, Agrees (ballMember edge) pos neg y) →
      ∃ wire : Wire V, wire.sample.length ≤ pointBound ∧ wire.bits.length ≤ bitBound ∧
        (wire.sample.map Prod.fst).Nodup ∧
        (∀ x b, (x,b) ∈ wire.sample → if b then pos x else neg x) ∧
        Agrees (ballMember edge) pos neg (decoder wire)

private def labelMap (f : V → W) (p : V × Bool) : W × Bool := (f p.1, p.2)

private def mapWire (f : V → W) (wire : Wire V) : Wire W :=
  ⟨wire.sample.map (labelMap f), wire.bits⟩

private def mapBall (f : V → W) : Ball V → Ball W
  | none => none
  | some (c,r) => some (f c,r)

private theorem equiv_mem {e : V → V → Prop} {k : W → W → Prop} {f : V → W}
    (h : ∀ c x r, InBall e c r x ↔ InBall k (f c) r (f x)) (y : Ball V) (x : V) :
    ballMember e y x ↔ ballMember k (mapBall f y) (f x) := by
  cases y with
  | none => rfl
  | some vr => exact h vr.1 x vr.2

private theorem mapWire_ext {f : V → W} {a b : Wire V}
    (same : ∀ p, p ∈ a.sample ↔ p ∈ b.sample) :
    ∀ p, p ∈ (mapWire f a).sample ↔ p ∈ (mapWire f b).sample := by
  intro p
  simp only [mapWire, List.mem_map]
  constructor
  · rintro ⟨x, h, eq⟩
    exact ⟨x, (same x).mp h, eq⟩
  · rintro ⟨x, h, eq⟩
    exact ⟨x, (same x).mpr h, eq⟩

private theorem round_trip {f : V → W} {g : W → V} (gf : ∀ x, g (f x) = x) (wire : Wire V) :
    mapWire g (mapWire f wire) = wire := by
  cases wire with
  | mk vertices bits =>
    change Wire.mk ((vertices.map (labelMap f)).map (labelMap g)) bits = Wire.mk vertices bits
    congr 1
    induction vertices with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨v,b⟩
      simp only [List.map_cons, labelMap, gf, ih]

private theorem nodup_map_of_injective {f : V → W} (inj : ∀ {x y}, f x = f y → x = y)
    (vertices : List V) (unique : vertices.Nodup) : (vertices.map f).Nodup := by
  induction vertices with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨notMem, uniq⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    refine ⟨?_, ih uniq⟩
    intro mem
    obtain ⟨w, hw, fw⟩ := List.mem_map.mp mem
    exact notMem (inj fw ▸ hw)

theorem rename_ball_scheme {e : V → V → Prop} {k : W → W → Prop} (f : V → W) (g : W → V)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (preserves : ∀ c x r, InBall e c r x ↔ InBall k (f c) r (f x))
    {p b : Nat} (scheme : HasBallScheme k p b) : HasBallScheme e p b := by
  obtain ⟨decoder, invariant, works⟩ := scheme
  let pullDecoder := fun wire => mapBall g (decoder (mapWire f wire))
  refine ⟨pullDecoder, ?_, ?_⟩
  · intro s t eq bits
    exact congrArg (mapBall g) (invariant _ _ (mapWire_ext eq) bits)
  · intro pos neg realizes
    obtain ⟨sourceTarget, positives, negatives⟩ := realizes
    have pushed : Agrees (ballMember k) (fun y => pos (g y)) (fun y => neg (g y))
        (mapBall f sourceTarget) := by
      constructor
      · intro y label
        have h := (equiv_mem preserves sourceTarget (g y)).mp (positives _ label)
        simpa [fg] using h
      · intro y label covered
        apply negatives _ label
        apply (equiv_mem preserves sourceTarget (g y)).mpr
        simpa [fg] using covered
    obtain ⟨wire, pts, bits, unique, signed, fits⟩ :=
      works (fun y => pos (g y)) (fun y => neg (g y)) ⟨_, pushed⟩
    have backward : ∀ c x r, InBall k c r x ↔ InBall e (g c) r (g x) := by
      intro c x r
      simpa [fg] using (preserves (g c) (g x) r).symm
    have returned (x : V) : ballMember e (pullDecoder (mapWire g wire)) x ↔
        ballMember k (decoder wire) (f x) := by
      change ballMember e (mapBall g (decoder (mapWire f (mapWire g wire)))) x ↔ _
      rw [round_trip fg]
      simpa [gf] using (equiv_mem backward (decoder wire) (f x)).symm
    refine ⟨mapWire g wire, by simpa [mapWire] using pts, bits, ?_, ?_, ?_⟩
    · have injective {x y : W} (eq : g x = g y) : x = y := by
        simpa [fg] using congrArg f eq
      have h := nodup_map_of_injective (f := g) injective _ unique
      simpa [mapWire, labelMap, List.map_map, Function.comp_def] using h
    · intro x label mem
      obtain ⟨⟨y,b⟩, hy, eq⟩ := List.mem_map.mp mem
      change (g y, b) = (x, label) at eq
      cases eq
      exact signed y _ hy
    · constructor
      · intro x hx
        exact (returned x).mpr (fits.1 (f x) (by simpa [gf] using hx))
      · intro x hx hxInside
        exact fits.2 (f x) (by simpa [gf] using hx) ((returned x).mp hxInside)


/-- The standard expression definition, allowing arbitrary vertex names. An
empty vertex set is included explicitly. All nonempty represented graphs are
finite because the expression has finitely many leaf occurrences. -/
def HasCliqueWidthAtMost (edge : V → V → Prop) (t : Nat) : Prop :=
  (∀ _ : V, False) ∨
    ∃ (e : CWGeometry.CWExpr (Fin t)) (f : V → CWGeometry.Vertex e) (g : CWGeometry.Vertex e → V),
      CWGeometry.WellFormed e ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
      ∀ u v, edge u v ↔ CWGeometry.Adjacent e (f u) (f v)

private theorem empty_scheme (edge : V → V → Prop) (empty : ∀ _ : V, False) (p b : Nat) :
    HasBallScheme edge p b := by
  refine ⟨fun _ => none, fun _ _ _ _ => rfl, ?_⟩
  intro pos neg _
  exact ⟨⟨[],[]⟩, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
    ⟨fun x => (empty x).elim, fun x => (empty x).elim⟩⟩

/-- Rename the vertices of a represented graph without any extra point or
bit. Ball membership follows from adjacency preservation at every edge. -/
private theorem scheme_of_representation (edge : V → V → Prop) (t p b : Nat)
    (width : HasCliqueWidthAtMost edge t)
    (expressions : ∀ e : CWGeometry.CWExpr (Fin t), HasBallScheme (CWGeometry.Adjacent e) p b) :
    HasBallScheme edge p b := by
  rcases width with empty | ⟨e,f,g,_,gf,fg,pres⟩
  · exact empty_scheme edge empty p b
  · exact rename_ball_scheme f g gf fg (CWGeometry.ball_iff_of_iso f g gf fg pres)
      (expressions e)

/-- A palette can be enumerated without transmitting any part of it. -/
private theorem fin_color_mem (t : Nat) (q : Fin t) : q ∈ List.finRange t := by
  exact List.mem_ofFn.mpr ⟨q, rfl⟩

private theorem of_compiled_scheme {Q : Type} (e : CWGeometry.CWExpr Q) {p b : Nat}
    (scheme : HasBallScheme (NLCGeometry.Adjacent (CWGeometry.compile e)) p b) :
    HasBallScheme (CWGeometry.Adjacent e) p b :=
  rename_ball_scheme (CWGeometry.toNLC e) (CWGeometry.fromNLC e)
    (CWGeometry.from_to e) (CWGeometry.to_from e) (CWGeometry.ball_iff e) scheme

/-- The original vertices and ball parameters of a clique-width expression
support ordinary compression using the same number of colors as its palette. -/
theorem expression_ball_scheme {Q : Type} (e : CWGeometry.CWExpr Q) (qs : List Q)
    (all : ∀ q, q ∈ qs) : HasBallScheme (CWGeometry.Adjacent e) (4*qs.length+3) (18*qs.length+13) := by
  apply of_compiled_scheme e
  have same : CliqueCharts.member (CWGeometry.compile e) =
      ballMember (NLCGeometry.Adjacent (CWGeometry.compile e)) := by
    funext y x
    cases y <;> rfl
  unfold HasBallScheme
  simpa only [same] using CliqueCharts.nlc_ball_scheme (CWGeometry.compile e) qs all

/-- For any graph of clique-width at most t, one proper decoder handles all
realizable samples. The message contains at most 4t+3 retained labeled
vertices and 18t+13 auxiliary bits. None denotes the empty concept (the
ball of negative radius on a nonempty graph, as in the source). -/
theorem cliquewidth_ball_scheme (edge : V → V → Prop) (t : Nat)
    (width : HasCliqueWidthAtMost edge t) : HasBallScheme edge (4*t+3) (18*t+13) := by
  apply scheme_of_representation edge t _ _ width
  intro e
  simpa only [List.length_finRange] using expression_ball_scheme e (List.finRange t) (fin_color_mem t)

end GraphBallCompression.CliqueScheme

#print axioms GraphBallCompression.CliqueScheme.rename_ball_scheme

#print axioms GraphBallCompression.CliqueScheme.expression_ball_scheme
#print axioms GraphBallCompression.CliqueScheme.cliquewidth_ball_scheme
