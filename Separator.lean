import Std

/-! A graph separator gives fixed prefix rows for all ball traces on its far side.
All distances arise from walks in the input adjacency relation.
-/

namespace GraphBallCompression.SeparatorGeometry

variable {V : Type}

inductive Walk (edge : V → V → Prop) : V → V → Nat → Prop where
  | nil (v : V) : Walk edge v v 0
  | cons {u v w : V} {n : Nat} : edge u v → Walk edge v w n → Walk edge u w (n+1)

theorem Walk.append {edge : V → V → Prop} {u v w : V} {m n : Nat}
    (first : Walk edge u v m) (second : Walk edge v w n) : Walk edge u w (m+n) := by
  induction first with
  | nil => simpa using second
  | cons step _ ih => simpa [Nat.succ_add] using Walk.cons step (ih second)

theorem Walk.reverse {edge : V → V → Prop} (symm : ∀ {u v}, edge u v → edge v u)
    {u v : V} {n : Nat} (walk : Walk edge u v n) : Walk edge v u n := by
  induction walk with
  | nil z => exact .nil z
  | cons step _ ih => exact ih.append (.cons (symm step) (.nil _))

def InBall (edge : V → V → Prop) (center : V) (r : Nat) (x : V) : Prop :=
  ∃ n, Walk edge center x n ∧ n ≤ r

/-- The usual ordered separation: the sides cover the vertices, and no edge
leads from a left-only vertex directly to a right-only vertex. For an undirected
graph this is the usual prohibition on edges between the exclusive sides. -/
structure Separation (edge : V → V → Prop) (left right : V → Prop) : Prop where
  cover : ∀ v, left v ∨ right v
  noCross : ∀ u v, left u → ¬right u → right v → ¬left v → ¬edge u v

/-- Split a walk exactly at an intersection vertex; the two lengths add to the
original length. The proof also covers walks of length zero. -/
theorem split_at_separator {edge : V → V → Prop} {left right : V → Prop}
    (sep : Separation edge left right) {c x : V} {n : Nat}
    (walk : Walk edge c x n) (hc : left c) (hx : right x) :
    ∃ s, left s ∧ right s ∧ ∃ a b, Walk edge c s a ∧ Walk edge s x b ∧ a+b=n := by
  induction walk with
  | nil v => exact ⟨v, hc, hx, 0, 0, .nil v, .nil v, rfl⟩
  | @cons u v w k step tail ih =>
    by_cases hu : right u
    · exact ⟨u, hc, hu, 0, k+1, .nil u, .cons step tail, Nat.zero_add _⟩
    · have hv : left v := by
        rcases sep.cover v with hl | hr
        · exact hl
        · apply Classical.byContradiction
          intro nl
          exact sep.noCross u v hc hu hr nl step
      obtain ⟨s, sl, sr, a, b, before, after, lengths⟩ := ih hv hx
      exact ⟨s, sl, sr, a+1, b, .cons step before, after, by omega⟩

def Reachable (edge : V → V → Prop) (u v : V) : Prop := ∃ n, Walk edge u v n

theorem has_least_length {P : Nat → Prop} (witness : ∃ n, P n) :
    ∃ k, P k ∧ ∀ n, P n → k ≤ n := by
  classical
  obtain ⟨n, hn⟩ := witness
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ k, k < n ∧ P k
    · obtain ⟨k, lt, hk⟩ := lower
      exact ih k lt hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      apply Nat.le_of_not_gt
      exact fun lt => lower ⟨k, lt, hk⟩

/-- Zero is an unused placeholder on unreachable pairs. Membership tests below
always handle unreachability separately. -/
noncomputable def shortest (edge : V → V → Prop) (u v : V) : Nat := by
  classical
  exact if h : Reachable edge u v then (has_least_length h).choose else 0

theorem shortest_spec {edge : V → V → Prop} {u v : V} (h : Reachable edge u v) :
    Walk edge u v (shortest edge u v) ∧
      ∀ n, Walk edge u v n → shortest edge u v ≤ n := by
  classical
  simpa [shortest, h] using (has_least_length h).choose_spec

def maxOn (items : List V) (value : V → Nat) : Nat :=
  (items.map value).foldr max 0

theorem le_maxOn {x : V} {items : List V} (hx : x ∈ items) (f : V → Nat) :
    f x ≤ maxOn items f := by
  induction items with
  | nil => simp at hx
  | cons v vs ih =>
    change f x ≤ max (f v) (maxOn vs f)
    rcases List.mem_cons.mp hx with h | h
    · subst v
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A public bound on all finite distances. Taking a maximum keeps the proof
independent of any convention for the diameter of disconnected graphs. -/
noncomputable def finiteBound (vertices : List V) (edge : V → V → Prop) : Nat :=
  maxOn vertices (fun u => maxOn vertices (shortest edge u))

theorem shortest_le_bound {vertices : List V} (all : ∀ v, v ∈ vertices)
    (edge : V → V → Prop) (u v : V) : shortest edge u v ≤ finiteBound vertices edge :=
  Nat.le_trans (le_maxOn (all v) (shortest edge u))
    (le_maxOn (all u) (fun y => maxOn vertices (shortest edge y)))

/-- Each gate has one public ranking shared by every candidate center and radius. -/
noncomputable def fixedRank (vertices : List V) (edge : V → V → Prop) (s x : V) : Nat := by
  classical
  exact if Reachable edge s x then shortest edge s x else finiteBound vertices edge + 1

/-- A candidate's cutoff. Capping at the unreachable sentinel permits arbitrary radii. -/
noncomputable def cutoff (vertices : List V) (edge : V → V → Prop) (c : V) (r : Nat)
    (s : V) : Nat := by
  classical
  exact if Reachable edge c s then
    min (finiteBound vertices edge + 1) (r + 1 - shortest edge c s)
  else 0

/-- For a supplied legal separation, every ball centered on the left has a
trace on the right equal to a union of prefixes of the fixed separator rows.
There is no shortest-path factorization hypothesis. -/
theorem separated_ball_rows {vertices gates : List V} (all : ∀ v, v ∈ vertices)
    {edge : V → V → Prop} {left right : V → Prop} (sep : Separation edge left right)
    (intersection : ∀ s, s ∈ gates ↔ left s ∧ right s)
    {c x : V} (hc : left c) (hx : right x) (r : Nat) :
    InBall edge c r x ↔
      ∃ s ∈ gates, fixedRank vertices edge s x < cutoff vertices edge c r s := by
  classical
  constructor
  · rintro ⟨n, walk, budget⟩
    obtain ⟨s, sl, sr, a, b, first, second, eq⟩ := split_at_separator sep walk hc hx
    have toGate : Reachable edge c s := ⟨a, first⟩
    have fromGate : Reachable edge s x := ⟨b, second⟩
    have ha := (shortest_spec toGate).2 a first
    have hb := (shortest_spec fromGate).2 b second
    have bounded := shortest_le_bound all edge s x
    refine ⟨s, (intersection s).mpr ⟨sl, sr⟩, ?_⟩
    simp only [fixedRank, cutoff, if_pos toGate, if_pos fromGate]
    omega
  · rintro ⟨s, _, hit⟩
    by_cases toGate : Reachable edge c s
    · by_cases fromGate : Reachable edge s x
      · simp only [fixedRank, cutoff, if_pos toGate, if_pos fromGate] at hit
        have walk := (shortest_spec toGate).1.append (shortest_spec fromGate).1
        exact ⟨_, walk, by omega⟩
      · simp only [fixedRank, cutoff, if_pos toGate, if_neg fromGate] at hit
        omega
    · simp [cutoff, toGate] at hit

/-- The graph axioms of a tree decomposition used by the cut argument. The
last field is connectivity of the bags containing each fixed vertex. These
three properties suffice even if the bag-index graph has extra edges. -/
structure BagModel {B : Type} (edge : V → V → Prop) (link : B → B → Prop)
    (bag : B → List V) : Prop where
  vertexCovered : ∀ v, ∃ i, v ∈ bag i
  edgeCovered : ∀ u v, edge u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  connected : ∀ v i j, v ∈ bag i → v ∈ bag j → ∃ n,
    Walk (fun a b => link a b ∧ v ∈ bag a ∧ v ∈ bag b) i j n

def bagSide {B : Type} (bag : B → List V) (inside : B → Prop) (x : V) : Prop :=
  ∃ i, inside i ∧ x ∈ bag i

theorem bag_separation {B : Type} {edge : V → V → Prop}
    {link : B → B → Prop} {bag : B → List V} (model : BagModel edge link bag)
    (inside : B → Prop) :
    Separation edge (bagSide bag inside) (bagSide bag (fun j => ¬inside j)) := by
  classical
  constructor
  · intro v
    obtain ⟨i, hi⟩ := model.vertexCovered v
    by_cases mem : inside i
    · exact Or.inl ⟨i, mem, hi⟩
    · exact Or.inr ⟨i, mem, hi⟩
  · intro u v _ uNotOutside _ vNotInside uv
    obtain ⟨i, bu, bv⟩ := model.edgeCovered u v uv
    by_cases h : inside i
    · exact vNotInside ⟨i, h, bv⟩
    · exact uNotOutside ⟨i, h, bu⟩

private theorem crossing_edge {B : Type} {rel : B → B → Prop}
    (inside : B → Prop) {a b : B} {n : Nat} (walk : Walk rel a b n)
    (start : inside a) (finish : ¬inside b) :
    ∃ i j, inside i ∧ ¬inside j ∧ rel i j := by
  induction walk with
  | nil => exact (finish start).elim
  | @cons i j _ _ step _ ih =>
    by_cases hj : inside j
    · exact ih hj finish
    · exact ⟨i, j, start, hj, step⟩

noncomputable def adhesion {B : Type} (bag : B → List V) (e : B × B) : List V := by
  classical
  exact (bag e.1).filter fun v => decide (v ∈ bag e.2)

private theorem mem_adhesion {B : Type} (bag : B → List V) (e : B × B) (v : V) :
    v ∈ adhesion bag e ↔ v ∈ bag e.1 ∧ v ∈ bag e.2 := by
  classical
  simp [adhesion]

/-- The exact intersection of the two lifted graph sides is the union of
adhesions of links leaving the region. Repeated vertices in this list are
harmless to the prefix scheme and are included in its upper bound. -/
theorem boundary_gates {B : Type} {edge : V → V → Prop}
    {link : B → B → Prop} {bag : B → List V} (model : BagModel edge link bag)
    (inside : B → Prop) (boundary : List (B × B))
    (listed : ∀ i j, (i,j) ∈ boundary ↔ inside i ∧ ¬inside j ∧ link i j) (v : V) :
    v ∈ boundary.flatMap (adhesion bag) ↔
      bagSide bag inside v ∧ bagSide bag (fun j => ¬inside j) v := by
  constructor
  · intro mem
    obtain ⟨⟨i,j⟩, ij, both⟩ := List.mem_flatMap.mp mem
    obtain ⟨hi,hj,_⟩ := (listed i j).mp ij
    obtain ⟨bi,bj⟩ := (mem_adhesion bag (i,j) v).mp both
    exact ⟨⟨i,hi,bi⟩,⟨j,hj,bj⟩⟩
  · rintro ⟨⟨i,hi,bi⟩,⟨j,hj,bj⟩⟩
    obtain ⟨_, walk⟩ := model.connected v i j bi bj
    obtain ⟨a,b,ha,hb,linked,ba,bb⟩ := crossing_edge inside walk hi hj
    exact List.mem_flatMap.mpr
      ⟨(a,b), (listed a b).mpr ⟨ha,hb,linked⟩, (mem_adhesion bag (a,b) v).mpr ⟨ba,bb⟩⟩

theorem boundary_length {B : Type} {bag : B → List V} {k : Nat}
    (bound : ∀ i, (bag i).length ≤ k) (boundary : List (B × B)) :
    (boundary.flatMap (adhesion bag)).length ≤ boundary.length * k := by
  induction boundary with
  | nil => simp
  | cons e tail ih =>
    have he : (adhesion bag e).length ≤ k :=
      Nat.le_trans (List.length_filter_le _ _) (bound e.1)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- The region form of the treewidth reduction. The bag-size bound and at
most two boundary links give an explicit list of at most 2(t+1) fixed rows.
The component and its links are public inputs once the marker decoder has
localized the sample. -/
theorem two_boundary_ball_rows {B : Type} {vertices : List V} (all : ∀ v, v ∈ vertices)
    {edge : V → V → Prop} {link : B → B → Prop} {bag : B → List V}
    (model : BagModel edge link bag) (inside : B → Prop) (boundary : List (B × B))
    (listed : ∀ i j, (i,j) ∈ boundary ↔ inside i ∧ ¬inside j ∧ link i j)
    {t : Nat} (width : ∀ i, (bag i).length ≤ t+1) (two : boundary.length ≤ 2) :
    let gates := boundary.flatMap (adhesion bag)
    gates.length ≤ 2 * (t+1) ∧
      ∀ c, bagSide bag inside c → ∀ x, bagSide bag (fun j => ¬inside j) x → ∀ r,
        InBall edge c r x ↔ ∃ s ∈ gates, fixedRank vertices edge s x < cutoff vertices edge c r s := by
  constructor
  · exact Nat.le_trans (boundary_length width boundary) (Nat.mul_le_mul_right _ two)
  · intro c hc x hx r
    exact separated_ball_rows all (bag_separation model inside)
      (boundary_gates model inside boundary listed) hc hx r

/-- The singleton-node branch of the source localization puts the center in
a single bag and uses the whole graph as the sample side. -/
theorem single_bag_ball_rows {vertices : List V} (all : ∀ v, v ∈ vertices)
    (edge : V → V → Prop) (bag : List V) {c : V} (hc : c ∈ bag) (x : V) (r : Nat) :
    InBall edge c r x ↔ ∃ s ∈ bag, fixedRank vertices edge s x < cutoff vertices edge c r s := by
  have sep : Separation edge (fun v => v ∈ bag) (fun _ => True) :=
    ⟨fun _ => Or.inr trivial, fun _ _ _ h => (h trivial).elim⟩
  exact separated_ball_rows all sep (fun _ => by simp) hc trivial r

end GraphBallCompression.SeparatorGeometry

#print axioms GraphBallCompression.SeparatorGeometry.split_at_separator
#print axioms GraphBallCompression.SeparatorGeometry.separated_ball_rows
#print axioms GraphBallCompression.SeparatorGeometry.two_boundary_ball_rows
#print axioms GraphBallCompression.SeparatorGeometry.single_bag_ball_rows
