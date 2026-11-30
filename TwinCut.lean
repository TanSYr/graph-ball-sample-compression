import Separator

/-!
Ball membership across a cut with twins. The two theorems below give the
finite-radius form of the two distance decompositions in Section 6 of Bourneuf,
Hodor, Micek and Rambaud (arXiv:2604.02949v1). The induced segment and the
unrestricted segment may use different endpoints of the same class.
-/

namespace GraphBallCompression.TwinGeometry

open GraphBallCompression.SeparatorGeometry

variable {V I : Type} {edge : V → V → Prop}

/-- Extend classes from the far side, with a center on the near side.
The result needs only coverage, so it also permits overlapping twin classes. -/
structure TwinCut (edge : V → V → Prop) (near : V → Prop)
    (rows : List I) (group : I → V → Prop) : Prop where
  cover : ∀ x, ¬near x → ∃ i ∈ rows, group i x
  far : ∀ i ∈ rows, ∀ x, group i x → ¬near x
  twins : ∀ i ∈ rows, ∀ u v z, group i u → group i v → near z → edge z u → edge z v

/-- Edges of the graph induced by the near side and one class. -/
def Inside (edge : V → V → Prop) (near row : V → Prop) (u v : V) : Prop :=
  (near u ∨ row u) ∧ edge u v ∧ (near v ∨ row v)

/-- Split at the first crossing of a walk. The part up to and including the
crossing is contained in the near side together with the class reached. -/
private theorem first_crossing {near : V → Prop} {rows : List I} {group : I → V → Prop}
    (cut : TwinCut edge near rows group) {c x : V} {n : Nat}
    (p : Walk edge c x n) (hc : near c) (hx : ¬near x) :
    ∃ i ∈ rows, ∃ u, group i u ∧ ∃ a b,
      Walk (Inside edge near (group i)) c u a ∧ Walk edge u x b ∧ a+b=n := by
  induction p with
  | nil z => exact False.elim (hx hc)
  | @cons c y x k step tail ih =>
    by_cases hy : near y
    · obtain ⟨i, hi, u, hu, a, b, left, right, sum⟩ := ih hy hx
      exact ⟨i, hi, u, hu, a+1, b,
        .cons ⟨Or.inl hc, step, Or.inl hy⟩ left, right, by omega⟩
    · obtain ⟨i, hi, hg⟩ := cut.cover y hy
      exact ⟨i, hi, y, hg, 1, k,
        .cons ⟨Or.inl hc, step, Or.inr hg⟩ (.nil y), tail, by omega⟩

/-- A restricted walk to one class member can reach any other member at no
greater cost. At its first departure from the near side redirect its crossing
edge to the desired endpoint and discard the unused suffix. -/
private theorem redirect {near : V → Prop} {rows : List I} {group : I → V → Prop}
    (cut : TwinCut edge near rows group) {i : I} (hi : i ∈ rows)
    {c u : V} {n : Nat} (p : Walk (Inside edge near (group i)) c u n)
    (hc : near c) (hu : group i u) (v : V) (hv : group i v) :
    ∃ a, Walk edge c v a ∧ a ≤ n := by
  induction p with
  | nil z => exact False.elim (cut.far i hi z hu hc)
  | @cons c y x k step _ ih =>
    by_cases hy : near y
    · obtain ⟨n, before, le⟩ := ih hy hu
      exact ⟨n+1, .cons step.2.1 before, by omega⟩
    · have hg : group i y := step.2.2.resolve_left hy
      have last := cut.twins i hi y v c hg hv hc step.2.1
      exact ⟨1, .cons last (.nil v), by omega⟩

/-- Far-side (sample-side) classes. This is the threshold form of
d(c,x) = min_i d[near ∪ group i](c,group i) + d(group i,x).
Every quantity is defined by actual walks. If x is unreachable neither
side holds at any finite radius. -/
theorem ball_iff_sample_twins {near : V → Prop} {rows : List I}
    {group : I → V → Prop} (cut : TwinCut edge near rows group)
    {c x : V} (hc : near c) (hx : ¬near x) (r : Nat) :
    InBall edge c r x ↔
    ∃ i ∈ rows, ∃ a b,
      (∃ u, group i u ∧ Walk (Inside edge near (group i)) c u a) ∧
      (∃ v, group i v ∧ Walk edge v x b) ∧ a+b ≤ r := by
  constructor
  · rintro ⟨n, p, le⟩
    obtain ⟨i, hi, u, hu, a, b, before, after, len⟩ := first_crossing cut p hc hx
    exact ⟨i, hi, a, b, ⟨u, hu, before⟩, ⟨u, hu, after⟩, by omega⟩
  · rintro ⟨i, hi, a, b, ⟨u, hu, before⟩, ⟨v, hv, after⟩, le⟩
    obtain ⟨a', before', shorter⟩ := redirect cut hi before hc hu v hv
    exact ⟨a'+b, before'.append after, by omega⟩

private theorem inside_symm {near row : V → Prop}
    (symm : ∀ {u v}, edge u v → edge v u) {u v : V}
    (step : Inside edge near row u v) : Inside edge near row v u :=
  ⟨step.2.2, symm step.2.1, step.1⟩

/-- Far-side (center-side) classes. Reverse a walk in an undirected graph
and apply the first formula from the sample vertex. In this orientation
the center-to-class distance is unrestricted and the class-to-sample
distance is taken in the induced graph on the sample side and the class. -/
theorem ball_iff_center_twins {near : V → Prop} {rows : List I}
    {group : I → V → Prop} (cut : TwinCut edge near rows group)
    (symm : ∀ {u v}, edge u v → edge v u) {c x : V}
    (hc : ¬near c) (hx : near x) (r : Nat) :
    InBall edge c r x ↔
    ∃ i ∈ rows, ∃ a b,
      (∃ u, group i u ∧ Walk edge c u a) ∧
      (∃ v, group i v ∧ Walk (Inside edge near (group i)) v x b) ∧ a+b ≤ r := by
  have rev : InBall edge c r x ↔ InBall edge x r c :=
    ⟨fun ⟨n, w, h⟩ => ⟨n, w.reverse symm, h⟩,
     fun ⟨n, w, h⟩ => ⟨n, w.reverse symm, h⟩⟩
  rw [rev, ball_iff_sample_twins cut hx hc r]
  constructor
  · rintro ⟨i, hi, b, a, ⟨v, hv, before⟩, ⟨u, hu, after⟩, le⟩
    exact ⟨i, hi, a, b, ⟨u, hu, after.reverse symm⟩,
      ⟨v, hv, Walk.reverse (edge := Inside edge near (group i)) (fun h => inside_symm symm h) before⟩, by omega⟩
  · rintro ⟨i, hi, a, b, ⟨u, hu, before⟩, ⟨v, hv, after⟩, le⟩
    exact ⟨i, hi, b, a, ⟨v, hv, Walk.reverse (edge := Inside edge near (group i)) (fun h => inside_symm symm h) after⟩,
      ⟨u, hu, before.reverse symm⟩, by omega⟩

/-- Fixed description of a cut shared by the encoder and decoder. Each row
class belongs to the complement of the near side. -/
structure CutData (V I : Type) where
  near : V → Prop
  rows : List I
  group : I → V → Prop

variable {J : Type}

def combinedRows (left : CutData V I) (right : CutData V J) : List (Sum I J) :=
  left.rows.map Sum.inl ++ right.rows.map Sum.inr

theorem combinedRows_length_bound (left : CutData V I) (right : CutData V J) (t : Nat)
    (hl : left.rows.length ≤ t) (hr : right.rows.length ≤ t) :
    (combinedRows left right).length ≤ 2*t := by
  simp [combinedRows]
  omega

/-- Center-to-class lengths on the two cuts. -/
def offsetLengths (edge : V → V → Prop) (left : CutData V I) (right : CutData V J) :
    Sum I J → V → Nat → Prop
  | .inl i, c, a => ∃ u, left.group i u ∧ Walk (Inside edge left.near (left.group i)) c u a
  | .inr j, c, a => ∃ u, right.group j u ∧ Walk edge c u a

/-- Class-to-sample lengths. A row outside its domain has no finite length. -/
def sampleLengths (edge : V → V → Prop) (left : CutData V I) (right : CutData V J) :
    Sum I J → V → Nat → Prop
  | .inl i, x, b => ¬left.near x ∧ ∃ v, left.group i v ∧ Walk edge v x b
  | .inr j, x, b => right.near x ∧
      ∃ v, right.group j v ∧ Walk (Inside edge right.near (right.group j)) v x b

private theorem two_cut_lengths {left : CutData V I} {right : CutData V J}
    (hl : TwinCut edge left.near left.rows left.group)
    (hr : TwinCut edge right.near right.rows right.group)
    (symm : ∀ {u v}, edge u v → edge v u) {c x : V}
    (hc : left.near c ∧ ¬right.near c) (hx : ¬left.near x ∨ right.near x) (r : Nat) :
    InBall edge c r x ↔ ∃ k ∈ combinedRows left right, ∃ a b,
      offsetLengths edge left right k c a ∧ sampleLengths edge left right k x b ∧ a+b ≤ r := by
  constructor
  · intro hit
    rcases hx with h1 | h2
    · obtain ⟨i, hi, a, b, off, rest, le⟩ := (ball_iff_sample_twins hl hc.1 h1 r).mp hit
      exact ⟨Sum.inl i, by simp [combinedRows, hi], a, b, off, ⟨h1, rest⟩, le⟩
    · obtain ⟨j, hj, a, b, off, rest, le⟩ := (ball_iff_center_twins hr symm hc.2 h2 r).mp hit
      exact ⟨Sum.inr j, by simp [combinedRows, hj], a, b, off, ⟨h2, rest⟩, le⟩
  · rintro ⟨i | j, mem, a, b, off, rest, le⟩
    · have hi : i ∈ left.rows := by simpa [combinedRows] using mem
      exact (ball_iff_sample_twins hl hc.1 rest.1 r).mpr ⟨i, hi, a, b, off, rest.2, le⟩
    · have hj : j ∈ right.rows := by simpa [combinedRows] using mem
      exact (ball_iff_center_twins hr symm hc.2 rest.1 r).mpr ⟨j, hj, a, b, off, rest.2, le⟩

/-- The minimum length when finite. The zero default is never used as an
attained length without a nonemptiness proof. -/
private noncomputable def least (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ n, P n then (has_least_length h).choose else 0

private theorem least_spec {P : Nat → Prop} (h : ∃ n, P n) :
    P (least P) ∧ ∀ n, P n → least P ≤ n := by
  classical
  simpa [least, h] using (has_least_length h).choose_spec

/-- Per-row unreachable sentinel, fixed by the public graph and row. -/
private noncomputable def sentinel (vertices : List V) (lengths : V → Nat → Prop) : Nat :=
  1 + maxOn vertices (fun x => least (lengths x))

private noncomputable def sampleRank (vertices : List V) (lengths : V → Nat → Prop) (x : V) :
    Nat := by
  classical
  exact if ∃ b, lengths x b then least (lengths x) else sentinel vertices lengths

private noncomputable def offsetCutoff (vertices : List V) (lengths : V → Nat → Prop)
    (offset : Nat → Prop) (r : Nat) : Nat := by
  classical
  exact if ∃ a, offset a then min (sentinel vertices lengths) (r + 1 - least offset) else 0

private theorem lengths_iff_prefix (vertices : List V) {x : V} (hx : x ∈ vertices)
    (lengths : V → Nat → Prop) (offset : Nat → Prop) (r : Nat) :
    (∃ a b, offset a ∧ lengths x b ∧ a+b ≤ r) ↔
      sampleRank vertices lengths x < offsetCutoff vertices lengths offset r := by
  classical
  constructor
  · rintro ⟨a, b, ha, hb, le⟩
    have oa : ∃ k, offset k := ⟨a, ha⟩
    have sx : ∃ k, lengths x k := ⟨b, hb⟩
    have ba := (least_spec oa).2 a ha
    have bb := (least_spec sx).2 b hb
    have bound := le_maxOn hx (fun y => least (lengths y))
    simp only [sampleRank, offsetCutoff, if_pos oa, if_pos sx, sentinel]
    omega
  · intro hit
    by_cases oa : ∃ k, offset k
    · by_cases sx : ∃ k, lengths x k
      · simp only [sampleRank, offsetCutoff, if_pos oa, if_pos sx] at hit
        exact ⟨_, _, (least_spec oa).1, (least_spec sx).1, by omega⟩
      · simp only [sampleRank, offsetCutoff, if_pos oa, if_neg sx] at hit
        omega
    · simp [offsetCutoff, oa] at hit

/-- This rank is independent of the center, radius, target ball and sample. -/
noncomputable def combinedRank (vertices : List V) (edge : V → V → Prop)
    (left : CutData V I) (right : CutData V J) (k : Sum I J) (x : V) : Nat :=
  sampleRank vertices (sampleLengths edge left right k) x

noncomputable def combinedCutoff (vertices : List V) (edge : V → V → Prop)
    (left : CutData V I) (right : CutData V J) (c : V) (r : Nat) (k : Sum I J) : Nat :=
  offsetCutoff vertices (sampleLengths edge left right k) (offsetLengths edge left right k c) r

/-- The two cut descriptions produce one shared rank family for all admissible
balls. On the union of the two sample sides a ball trace is exactly a union of
prefixes of these fixed rows. No diameter limit is imposed on the radius. -/
theorem two_cut_ball_rows (vertices : List V) (all : ∀ x, x ∈ vertices)
    {left : CutData V I} {right : CutData V J}
    (hl : TwinCut edge left.near left.rows left.group)
    (hr : TwinCut edge right.near right.rows right.group)
    (symm : ∀ {u v}, edge u v → edge v u) {c x : V}
    (hc : left.near c ∧ ¬right.near c) (hx : ¬left.near x ∨ right.near x) (r : Nat) :
    InBall edge c r x ↔ ∃ k ∈ combinedRows left right,
      combinedRank vertices edge left right k x < combinedCutoff vertices edge left right c r k := by
  rw [two_cut_lengths hl hr symm hc hx r]
  constructor
  · rintro ⟨k, hk, cost⟩
    exact ⟨k, hk, (lengths_iff_prefix vertices (all x) _ _ r).mp cost⟩
  · rintro ⟨k, hk, hit⟩
    exact ⟨k, hk, (lengths_iff_prefix vertices (all x) _ _ r).mpr hit⟩

end GraphBallCompression.TwinGeometry

#print axioms GraphBallCompression.TwinGeometry.ball_iff_sample_twins
#print axioms GraphBallCompression.TwinGeometry.ball_iff_center_twins
#print axioms GraphBallCompression.TwinGeometry.combinedRows_length_bound
#print axioms GraphBallCompression.TwinGeometry.two_cut_ball_rows
