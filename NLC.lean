import TwinCut

/-!
A rooted binary NLC expression generates one graph vertex per leaf. At a join,
two child-specific relabelings are applied before an ordered label relation
selects edges between the two children. This matches the edge-relabeling /
least-common-ancestor semantics in Bourneuf et al., Section 2.2.
-/

namespace GraphBallCompression.NLCGeometry

open GraphBallCompression.TwinGeometry

variable {Q : Type}

inductive Expr (Q : Type) where
  | leaf (initial : Q)
  | join (left right : Expr Q) (renameLeft renameRight : Q → Q) (link : Q → Q → Prop)

/-- Sum tags locate each vertex at its precise leaf occurrence. -/
def Vertex : Expr Q → Type
  | .leaf _ => Unit
  | .join l r _ _ _ => Sum (Vertex l) (Vertex r)

def label : (e : Expr Q) → Vertex e → Q
  | .leaf q, _ => q
  | .join l _ f _ _, .inl a => f (label l a)
  | .join _ r _ g _, .inr b => g (label r b)

def Adjacent : (e : Expr Q) → Vertex e → Vertex e → Prop
  | .leaf _, _, _ => False
  | .join l _ _ _ _, .inl a, .inl b => Adjacent l a b
  | .join _ r _ _ _, .inr a, .inr b => Adjacent r a b
  | .join l r f g link, .inl a, .inr b => link (f (label l a)) (g (label r b))
  | .join l r f g link, .inr b, .inl a => link (f (label l a)) (g (label r b))

theorem adjacent_symm (e : Expr Q) : ∀ {u v}, Adjacent e u v → Adjacent e v u := by
  induction e with
  | leaf q => intro u v h; exact False.elim h
  | join l r f g link ihL ihR =>
    rintro (u | u) (v | v) edge
    · exact ihL edge
    · exact edge
    · exact edge
    · exact ihR edge

theorem adjacent_irrefl (e : Expr Q) (v : Vertex e) : ¬Adjacent e v v := by
  induction e with
  | leaf _ => exact id
  | join l r f g link ihL ihR =>
    cases v with
    | inl u => exact ihL u
    | inr u => exact ihR u

/-- An occurrence of a subexpression, including either child at any depth. -/
inductive Occurrence : Expr Q → Expr Q → Type where
  | here (e : Expr Q) : Occurrence e e
  | left {s l : Expr Q} (p : Occurrence s l) (r : Expr Q) (f g : Q → Q) (link : Q → Q → Prop) :
      Occurrence s (.join l r f g link)
  | right {s r : Expr Q} (p : Occurrence s r) (l : Expr Q) (f g : Q → Q) (link : Q → Q → Prop) :
      Occurrence s (.join l r f g link)

namespace Occurrence

variable {s e : Expr Q}

def lift : {e : Expr Q} → (p : Occurrence s e) → Vertex s → Vertex e
  | _, .here _, v => v
  | _, .left p _ _ _ _, v => Sum.inl (lift p v)
  | _, .right p _ _ _ _, v => Sum.inr (lift p v)

def Outside (p : Occurrence s e) (z : Vertex e) : Prop :=
  ¬ ∃ u : Vertex s, p.lift u = z

theorem equal_labels_above (p : Occurrence s e) {u v : Vertex s}
    (h : label s u = label s v) : label e (p.lift u) = label e (p.lift v) := by
  induction p with
  | here => exact h
  | left p r f g q ih => exact congrArg f ih
  | right p l f g q ih => exact congrArg g ih

/-- All leaves of a given color at the subtree root see the same neighbors
outside that subtree, in the graph of the entire expression. -/
theorem equal_external_neighbors (p : Occurrence s e) {u v : Vertex s}
    (h : label s u = label s v) (z : Vertex e) (hz : p.Outside z) :
    Adjacent e z (p.lift u) ↔ Adjacent e z (p.lift v) := by
  induction p with
  | here => exact False.elim (hz ⟨z, rfl⟩)
  | left p r f g link ih =>
    cases z with
    | inl w =>
      apply ih w
      rintro ⟨y, hy⟩
      exact hz ⟨y, congrArg Sum.inl hy⟩
    | inr w =>
      change link (f (label _ (p.lift u))) (g (label r w)) ↔
        link (f (label _ (p.lift v))) (g (label r w))
      rw [p.equal_labels_above h]
  | right p l f g link ih =>
    cases z with
    | inr w =>
      apply ih w
      rintro ⟨y, hy⟩
      exact hz ⟨y, congrArg Sum.inr hy⟩
    | inl w =>
      change link (f (label l w)) (g (label _ (p.lift u))) ↔
        link (f (label l w)) (g (label _ (p.lift v)))
      rw [p.equal_labels_above h]

/-- The class of a particular color, viewed as a set of vertices of the full graph. -/
def colorClass (p : Occurrence s e) (q : Q) (v : Vertex e) : Prop :=
  ∃ x : Vertex s, label s x = q ∧ p.lift x = v

def cut (p : Occurrence s e) (colors : List Q) : CutData (Vertex e) Q :=
  ⟨p.Outside, colors, p.colorClass⟩

/-- A finite color palette supplies exactly the rows required by the actual
twin-cut metric theorem. No equal-neighborhood hypothesis is needed. -/
theorem valid_cut (p : Occurrence s e) (colors : List Q) (all : ∀ q, q ∈ colors) :
    TwinCut (Adjacent e) (p.cut colors).near (p.cut colors).rows (p.cut colors).group := by
  classical
  constructor
  · intro x hx
    have inside : ∃ v : Vertex s, p.lift v = x := Classical.byContradiction hx
    obtain ⟨u, hu⟩ := inside
    exact ⟨label s u, all _, u, rfl, hu⟩
  · intro i _ x ⟨u, _, hu⟩ out
    exact out ⟨u, hu⟩
  · rintro i _ _ _ z ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ outside edge
    exact (p.equal_external_neighbors (hu.trans hv.symm) z outside).mp edge

end Occurrence

/-- The planar order of the expression gives a public enumeration of its leaves. -/
def vertices : (e : Expr Q) → List (Vertex e)
  | .leaf _ => [()]
  | .join l r _ _ _ => (vertices l).map Sum.inl ++ (vertices r).map Sum.inr

theorem all_vertices (e : Expr Q) (v : Vertex e) : v ∈ vertices e := by
  induction e with
  | leaf q => cases v; simp [vertices]
  | join l r f g link ihL ihR =>
    cases v with
    | inl u => exact List.mem_append_left _ (List.mem_map.mpr ⟨u, ihL u, rfl⟩)
    | inr u => exact List.mem_append_right _ (List.mem_map.mpr ⟨u, ihR u, rfl⟩)

theorem vertices_nodup (e : Expr Q) : (vertices e).Nodup := by
  induction e with
  | leaf q => simp [vertices]
  | join l r f g link ihL ihR =>
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (ihL.imp (fun h eq => h (Sum.inl.inj eq))),
      List.pairwise_map.mpr (ihR.imp (fun h eq => h (Sum.inr.inj eq))), ?_⟩
    intro _ ha _ hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.noConfusion

abbrev Subtree (e : Expr Q) := (s : Expr Q) × Occurrence s e

/-- If the first boundary edge is absent, its sample side is empty, so its
list of classes is empty and every center is on its near side. -/
def sampleCut (e : Expr Q) (boundary : Option (Subtree e)) (colors : List Q) :
    CutData (Vertex e) Q :=
  match boundary with
  | some ⟨_, p⟩ => p.cut colors
  | none => ⟨fun _ => True, [], fun _ _ => False⟩

/-- If the second boundary edge is absent, its sample side is empty. The
whole expression is a valid class-bearing subtree with no outside leaves. -/
def centerCut (e : Expr Q) (boundary : Option (Subtree e)) (colors : List Q) :
    CutData (Vertex e) Q :=
  match boundary with
  | some ⟨_, p⟩ => p.cut colors
  | none => (Occurrence.here e).cut colors

theorem valid_sampleCut (e : Expr Q) (boundary : Option (Subtree e)) (colors : List Q)
    (all : ∀ q, q ∈ colors) :
    let d := sampleCut e boundary colors
    TwinCut (Adjacent e) d.near d.rows d.group := by
  cases boundary with
  | some slot => exact slot.2.valid_cut colors all
  | none =>
    constructor
    · intro x h
      exact False.elim (h True.intro)
    · intro i hi
      contradiction
    · intro i hi
      contradiction

theorem valid_centerCut (e : Expr Q) (boundary : Option (Subtree e)) (colors : List Q)
    (all : ∀ q, q ∈ colors) :
    let d := centerCut e boundary colors
    TwinCut (Adjacent e) d.near d.rows d.group := by
  cases boundary with
  | some slot => exact slot.2.valid_cut colors all
  | none => exact (Occurrence.here e).valid_cut colors all

theorem nlc_row_count (e : Expr Q) (first second : Option (Subtree e)) (colors : List Q) :
    (combinedRows (sampleCut e first colors) (centerCut e second colors)).length ≤
      2 * colors.length := by
  apply combinedRows_length_bound
  · cases first <;> simp [sampleCut, Occurrence.cut]
  · cases second <;> simp [centerCut, Occurrence.cut]

/-- For any two supplied boundary edges of the NLC expression, including
either absent edge, membership in a ball trace equals membership in a union
of at most twice the palette size many publicly ranked prefixes. -/
theorem nlc_two_cut_ball_rows (e : Expr Q) (first second : Option (Subtree e))
    (colors : List Q) (all : ∀ q, q ∈ colors) (c x : Vertex e) (r : Nat) :
    let left := sampleCut e first colors
    let right := centerCut e second colors
    (left.near c ∧ ¬right.near c) → (¬left.near x ∨ right.near x) →
      (SeparatorGeometry.InBall (Adjacent e) c r x ↔ ∃ k ∈ combinedRows left right,
       combinedRank (vertices e) (Adjacent e) left right k x <
         combinedCutoff (vertices e) (Adjacent e) left right c r k) := by
  intro left right hc hx
  exact two_cut_ball_rows (vertices e) (all_vertices e)
    (valid_sampleCut e first colors all) (valid_centerCut e second colors all)
    (adjacent_symm e) hc hx r

end GraphBallCompression.NLCGeometry

#print axioms GraphBallCompression.NLCGeometry.Occurrence.equal_external_neighbors
#print axioms GraphBallCompression.NLCGeometry.Occurrence.valid_cut
#print axioms GraphBallCompression.NLCGeometry.nlc_row_count
#print axioms GraphBallCompression.NLCGeometry.nlc_two_cut_ball_rows
