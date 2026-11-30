import Separator

/-! Localization by at most three sample addresses in a rooted binary tree.
An address is the finite sequence of left/right choices from the root.
-/

namespace GraphBallCompression.Locator

open SeparatorGeometry

abbrev Address := List Bool
abbrev Below (top node : Address) := List.IsPrefix top node

/-- The longest common prefix of two root-to-node addresses. -/
def lca : Address → Address → Address
  | a :: as, b :: bs => if a = b then a :: lca as bs else []
  | _, _ => []

theorem lca_prefix (x y : Address) : Below (lca x y) x ∧ Below (lca x y) y := by
  induction x generalizing y with
  | nil => simp [lca, Below]
  | cons a xs ih =>
    cases y with
    | nil => simp [lca, Below]
    | cons b ys =>
      by_cases eq : a = b
      · subst b
        simpa [lca, Below, List.cons_prefix_cons] using ih ys
      · simp [lca, eq, Below]

theorem below_lca {p x y : Address} (hx : Below p x) (hy : Below p y) :
    Below p (lca x y) := by
  induction p generalizing x y with
  | nil => exact List.nil_prefix
  | cons a tail ih =>
    cases x with
    | nil => simp [Below] at hx
    | cons b xs =>
      cases y with
      | nil => simp [Below] at hy
      | cons c ys =>
        obtain ⟨ab, hxs⟩ := List.cons_prefix_cons.mp hx
        obtain ⟨ac, hys⟩ := List.cons_prefix_cons.mp hy
        subst b
        subst c
        simpa [lca, Below, List.cons_prefix_cons] using ih hxs hys

private theorem choose_min {A : Type} (P : A → Prop) (f : A → Nat) (hex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨v, hv⟩ := hex
  obtain ⟨k, ⟨a, ha, eq⟩, least⟩ :=
    has_least_length (P := fun k => ∃ x, P x ∧ f x = k) ⟨f v, v, hv, rfl⟩
  exact ⟨a, ha, fun b hb => eq ▸ least (f b) ⟨b, hb, rfl⟩⟩

/-- For any nonempty collection of addresses, two members encode the common
ancestor of the whole collection. They may coincide. -/
theorem common_pair (marks : Address → Prop) (hex : ∃ p, marks p) :
    ∃ a b, marks a ∧ marks b ∧ ∀ z, marks z → Below (lca a b) z := by
  obtain ⟨a, ha⟩ := hex
  obtain ⟨b, hb, least⟩ := choose_min marks (fun v => (lca a v).length) ⟨a,ha⟩
  refine ⟨a,b,ha,hb,fun z hz => ?_⟩
  exact (List.prefix_of_prefix_length_le (lca_prefix a b).1 (lca_prefix a z).1 (least z hz)).trans
    (lca_prefix a z).2

private theorem shared_endpoint {A x y p : Address} (hA : A = lca x y) (hp : Below A p) :
    lca p x = A ∨ lca p y = A := by
  subst A
  have bx := below_lca hp (lca_prefix x y).1
  have by' := below_lca hp (lca_prefix x y).2
  rcases List.prefix_or_prefix_of_prefix (lca_prefix p x).1 (lca_prefix p y).1 with h | h
  · exact Or.inl ((below_lca (lca_prefix p x).2 (h.trans (lca_prefix p y).2)).eq_of_length_le bx.length_le)
  · exact Or.inr ((below_lca (h.trans (lca_prefix p x).2) (lca_prefix p y).2).eq_of_length_le by'.length_le)

/-- A region consists of one rooted subtree with at most one rooted subtree
removed. A singleton uses the different, single-bag separator construction. -/
inductive Shape where
  | singleton (node : Address)
  | region (top : Address) (excluded : Option Address)

def inside (q : Address) (b : Option Address) (v : Address) : Prop :=
  Below q v ∧ match b with
  | none => True
  | some a => ¬Below a v

def Fits (shape : Shape) (marks : Address → Prop) (center : Address) : Prop :=
  match shape with
  | .singleton a => a = center
  | .region q b => inside q b center ∧ ∀ v, marks v → ¬inside q b v

/-- A fixed finite mode and at most three marker addresses. The two cases with
a direction contribute one extra bit. -/
inductive Code where
  | singleton (a b : Address)
  | whole
  | above (a b : Address)
  | below (a b : Address) (side : Bool)
  | between (a b other : Address) (side : Bool)

def Code.markers : Code → List Address
  | .singleton a b | .above a b | .below a b _ => [a,b]
  | .whole => []
  | .between a b other _ => [a,b,other]

theorem Code.length_le_three (code : Code) : code.markers.length ≤ 3 := by
  cases code <;> simp [Code.markers]

def Code.decode : Code → Shape
  | .singleton a b => .singleton (lca a b)
  | .whole => .region [] none
  | .above a b => .region [] (some (lca a b))
  | .below a b side => .region (lca a b ++ [side]) none
  | .between a b other side => .region (lca a other ++ [side]) (some (lca a b))

private theorem child_step {u c : Address} (h : Below u c) (ne : u ≠ c) :
    ∃ bit, Below (u ++ [bit]) c := by
  obtain ⟨tail, ht⟩ := h
  cases tail with
  | nil => exact (ne (by simpa using ht)).elim
  | cons bit more => exact ⟨bit, more, by simpa [List.append_assoc] using ht⟩

/-- Complete locator. Every marker is drawn from the sample, and the decoder
uses only the marker tuple, its mode, and at most one direction bit. In the
region case the decoded region contains the center and avoids *all* sample
addresses, including addresses never retained in the message. -/
theorem locate (marks : Address → Prop) (center : Address) :
    ∃ code : Code, (∀ v ∈ code.markers, marks v) ∧ Fits code.decode marks center := by
  classical
  let onPath := fun z => Below z center ∧ ∃ x y, marks x ∧ marks y ∧ z = lca x y
  by_cases has : ∃ z, onPath z
  · obtain ⟨A, ⟨ac,x,y,hx,hy,hA⟩, least⟩ := choose_min onPath (fun z => center.length - z.length) has
    by_cases eq : A = center
    · refine ⟨.singleton x y, ?_, ?_⟩
      · simpa [Code.markers] using And.intro hx hy
      · exact hA.symm.trans eq
    · obtain ⟨bit, qc⟩ := child_step ac eq
      let q := A ++ [bit]
      let inQ := fun z => marks z ∧ Below q z
      by_cases populated : ∃ z, inQ z
      · obtain ⟨a,b,⟨ha,qa⟩,⟨hb,qb⟩,covers⟩ := common_pair inQ populated
        have qB := below_lca qa qb
        have away : ¬Below (lca a b) center := by
          intro bc
          have bound := least (lca a b) ⟨bc,a,b,ha,hb,rfl⟩
          have longer := qB.length_le
          simp [q] at longer
          have h1 := ac.length_le
          have h2 := bc.length_le
          omega
        have aq : Below A q := List.prefix_append _ _
        obtain ⟨other, ho, matchA⟩ : ∃ other, marks other ∧ lca a other = A := by
          rcases shared_endpoint hA (aq.trans qa) with e | e
          · exact ⟨x,hx,e⟩
          · exact ⟨y,hy,e⟩
        refine ⟨.between a b other bit, ?_, ?_⟩
        · simpa [Code.markers] using And.intro ha (And.intro hb ho)
        · change inside (lca a other ++ [bit]) (some (lca a b)) center ∧ _
          rw [matchA]
          exact ⟨⟨qc,away⟩,fun z hz hzIn => hzIn.2 (covers z ⟨hz,hzIn.1⟩)⟩
      · refine ⟨.below x y bit, ?_, ?_⟩
        · simpa [Code.markers] using And.intro hx hy
        · change inside (lca x y ++ [bit]) none center ∧ _
          rw [←hA]
          exact ⟨⟨qc,trivial⟩,fun z hz hzIn => populated ⟨z,hz,hzIn.1⟩⟩
  · by_cases pop : ∃ z, marks z
    · obtain ⟨a,b,ha,hb,allBelow⟩ := common_pair marks pop
      refine ⟨.above a b, ?_, ?_⟩
      · simpa [Code.markers] using And.intro ha hb
      · exact ⟨⟨List.nil_prefix, fun h => has ⟨lca a b,h,a,b,ha,hb,rfl⟩⟩,
          fun z hz h => h.2 (allBelow z hz)⟩
    · exact ⟨.whole, by simp [Code.markers], ⟨⟨List.nil_prefix,trivial⟩,
        fun z hz _ => pop ⟨z,hz⟩⟩⟩

/-- Single edges in a rooted binary tree connect an address with its child. -/
def Adjacent (u v : Address) : Prop :=
  (∃ d : Bool, v = u ++ [d]) ∨ (∃ d : Bool, u = v ++ [d])

private theorem leaves_subtree {q u v : Address} (edge : Adjacent u v)
    (start : Below q u) (finish : ¬Below q v) :
    u = q ∧ v = q.dropLast := by
  rcases edge with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact (finish (start.trans (List.prefix_append _ _))).elim
  · rcases List.prefix_concat_iff.mp start with eq | h
    · subst q
      simp
    · exact (finish h).elim

private def possibleBoundary (q : Address) (excluded : Option Address) : List (Address × Address) :=
  (q,q.dropLast) :: match excluded with
    | none => []
    | some b => [(b.dropLast,b)]

noncomputable def boundary (link : Address → Address → Prop) (q : Address) (b : Option Address) :
    List (Address × Address) := by
  classical
  exact (possibleBoundary q b).filter fun (u,v) =>
    decide (inside q b u ∧ ¬inside q b v ∧ link u v)

theorem boundary_size (link : Address → Address → Prop) (q : Address) (b : Option Address) :
    (boundary link q b).length ≤ 2 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  cases b <;> simp [possibleBoundary]

theorem boundary_exact (link : Address → Address → Prop)
    (treeEdges : ∀ u v, link u v → Adjacent u v) (q : Address) (b : Option Address)
    (u v : Address) :
    (u,v) ∈ boundary link q b ↔ inside q b u ∧ ¬inside q b v ∧ link u v := by
  classical
  simp only [boundary, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨hu,hv,e⟩ := h
    refine ⟨?_,hu,hv,e⟩
    by_cases qv : Below q v
    · cases b with
      | none => exact (hv ⟨qv,trivial⟩).elim
      | some a =>
        have dest : Below a v := Classical.byContradiction fun ex => hv ⟨qv,ex⟩
        have flip : Adjacent v u := Or.symm (treeEdges u v e)
        obtain ⟨vEq,uEq⟩ := leaves_subtree flip dest hu.2
        simp [possibleBoundary, uEq, vEq]
    · obtain ⟨uEq,vEq⟩ := leaves_subtree (treeEdges u v e) hu.1 qv
      simp [possibleBoundary, uEq, vEq]

variable {V : Type}

def Shape.left (shape : Shape) (bag : Address → List V) (x : V) : Prop :=
  match shape with
  | .singleton a => x ∈ bag a
  | .region q b => bagSide bag (inside q b) x

def Shape.right (shape : Shape) (bag : Address → List V) (x : V) : Prop :=
  match shape with
  | .singleton _ => True
  | .region q b => bagSide bag (fun a => ¬inside q b a) x

noncomputable def Shape.gates (shape : Shape) (link : Address → Address → Prop)
    (bag : Address → List V) : List V :=
  match shape with
  | .singleton a => bag a
  | .region q b => (boundary link q b).flatMap (adhesion bag)

/-- Both public shapes give a graph separator with at most 2(t+1) rows, and
every left-centered ball has the same fixed-rank interpretation on the right. -/
theorem shape_rows {vertices : List V} (all : ∀ v, v ∈ vertices)
    {edge : V → V → Prop} {link : Address → Address → Prop} {bag : Address → List V}
    (model : BagModel edge link bag) (treeEdges : ∀ i j, link i j → Adjacent i j)
    {t : Nat} (width : ∀ i, (bag i).length ≤ t+1) (shape : Shape) :
    (shape.gates link bag).length ≤ 2*(t+1) ∧
    ∀ c, shape.left bag c → ∀ x, shape.right bag x → ∀ r,
      InBall edge c r x ↔
        ∃ s ∈ shape.gates link bag, fixedRank vertices edge s x < cutoff vertices edge c r s := by
  cases shape with
  | singleton a =>
    exact ⟨Nat.le_trans (width a) (by omega), fun _ hc x _ r => single_bag_ball_rows all edge _ hc x r⟩
  | region q b =>
    exact two_boundary_ball_rows all model (inside q b) (boundary link q b)
      (boundary_exact link treeEdges q b) width (boundary_size link q b)

/-- A public home assignment chooses a bag containing each graph vertex.
The resulting marker addresses have preimages in the original sample. The
decoded frame contains its intended center on the left and every original
sample point on the right. -/
theorem sample_frame (bag : Address → List V) (home : V → Address)
    (home_mem : ∀ x, x ∈ bag (home x)) (sample : V → Prop) (center : V) :
    ∃ code : Code,
      (∀ a ∈ code.markers, ∃ x, sample x ∧ home x = a) ∧
      code.decode.left bag center ∧ ∀ x, sample x → code.decode.right bag x := by
  let marked := fun a => ∃ x, sample x ∧ home x = a
  obtain ⟨code,hm,fit⟩ := locate marked (home center)
  refine ⟨code,hm,?_⟩
  cases sh : code.decode with
  | singleton a =>
    rw [sh] at fit
    exact ⟨(show a = home center from fit) ▸ home_mem center, fun _ _ => trivial⟩
  | region q b =>
    rw [sh] at fit
    exact ⟨⟨home center,fit.1,home_mem center⟩,
      fun x hx => ⟨home x,fit.2 (home x) ⟨x,hx,rfl⟩,home_mem x⟩⟩

/-- The null-slot pattern identifies the mode. Only below/between use the bit.
Invalid patterns decode to the whole tree. -/
def readShape (home : V → Address) (direction : Bool) : Option V → Option V → Option V → Shape
  | some a, some b, none => (Code.singleton (home a) (home b)).decode
  | none, some a, some b => (Code.above (home a) (home b)).decode
  | some a, none, some b => (Code.below (home a) (home b) direction).decode
  | some a, some b, some u => (Code.between (home a) (home b) (home u) direction).decode
  | _, _, _ => Code.whole.decode

/-- Turn a locator into three actual sample vertices and one bit. Ordered
indices or the vertices' hidden original order are not needed. -/
theorem pack_slots (home : V → Address) (sample : V → Prop) (code : Code)
    (origin : ∀ a ∈ code.markers, ∃ v, sample v ∧ home v = a) :
    ∃ (bit : Bool) (a b c : Option V), readShape home bit a b c = code.decode ∧
      ∀ v ∈ [a,b,c].filterMap id, sample v := by
  cases code with
  | whole => exact ⟨false,none,none,none,rfl,by simp⟩
  | singleton a b =>
    obtain ⟨va,ha,rfl⟩ := origin a (by simp [Code.markers])
    obtain ⟨vb,hb,rfl⟩ := origin b (by simp [Code.markers])
    exact ⟨false,some va,some vb,none,rfl,by simpa using And.intro ha hb⟩
  | above a b =>
    obtain ⟨va,ha,rfl⟩ := origin a (by simp [Code.markers])
    obtain ⟨vb,hb,rfl⟩ := origin b (by simp [Code.markers])
    exact ⟨false,none,some va,some vb,rfl,by simpa using And.intro ha hb⟩
  | below a b direction =>
    obtain ⟨va,ha,rfl⟩ := origin a (by simp [Code.markers])
    obtain ⟨vb,hb,rfl⟩ := origin b (by simp [Code.markers])
    exact ⟨direction,some va,none,some vb,rfl,by simpa using And.intro ha hb⟩
  | between a b u direction =>
    obtain ⟨va,ha,rfl⟩ := origin a (by simp [Code.markers])
    obtain ⟨vb,hb,rfl⟩ := origin b (by simp [Code.markers])
    obtain ⟨vu,hu,rfl⟩ := origin u (by simp [Code.markers])
    exact ⟨direction,some va,some vb,some vu,rfl,by simpa using And.intro ha (And.intro hb hu)⟩

end GraphBallCompression.Locator

#print axioms GraphBallCompression.Locator.locate
#print axioms GraphBallCompression.Locator.boundary_exact
#print axioms GraphBallCompression.Locator.shape_rows
#print axioms GraphBallCompression.Locator.sample_frame
#print axioms GraphBallCompression.Locator.pack_slots
