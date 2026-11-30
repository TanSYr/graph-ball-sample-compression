import TreeCharts

/-!
A finite rooted tree is represented by its finite prefix-closed list of
addresses. The children of a node have distinct natural-number labels;
numbering siblings in any finite rooted tree gives this representation.
Bags outside the listed nodes are empty. Binary addresses replace child j
by a chain of j true bits followed by a false bit. Intermediate positions
copy the parent bag.
-/

namespace GraphBallCompression.TreeBinarize

open SeparatorGeometry Locator

abbrev Node := List Nat

def Neighbor (i j : Node) : Prop :=
  (∃ k, j = i ++ [k]) ∨ (∃ k, i = j ++ [k])

structure RootedDecomposition {V : Type} (edge : V → V → Prop) (t : Nat) where
  nodes : List Node
  rooted : [] ∈ nodes
  closed : ∀ i ∈ nodes, ∀ j, List.IsPrefix j i → j ∈ nodes
  bag : Node → List V
  listed : ∀ v i, v ∈ bag i → i ∈ nodes
  model : BagModel edge Neighbor bag
  width : ∀ i, (bag i).length ≤ t+1

def embed (node : Node) : Address :=
  node.flatMap fun j => List.replicate j true ++ [false]

private def spine (node : Node) (j : Nat) : Address := embed node ++ List.replicate j true

private def step (s : Node × Nat) (d : Bool) : Node × Nat :=
  if d then (s.1,s.2+1) else (s.1 ++ [s.2],0)

private def state (u : Address) : Node × Nat := u.foldl step ([],0)

private theorem snoc_ind {A : Type} {P : List A → Prop} (base : P [])
    (next : ∀ xs b, P xs → P (xs ++ [b])) (xs : List A) : P xs := by
  have go (ys : List A) : P ys.reverse := by
    induction ys with
    | nil => exact base
    | cons b ys ih => simpa using next ys.reverse b ih
  simpa using go xs.reverse

private theorem state_snoc (u : Address) (d : Bool) : state (u ++ [d]) = step (state u) d := by
  simp [state, List.foldl_append]

private theorem spine_succ (p : Node) (k : Nat) :
    spine p (k+1) = spine p k ++ [true] := by simp [spine, List.replicate_succ', List.append_assoc]

private theorem embed_child (p : Node) (k : Nat) :
    embed (p ++ [k]) = spine p k ++ [false] := by simp [embed,spine,List.append_assoc]

private theorem state_spine_aux (u : Address) (j : Nat) :
    state (u ++ List.replicate j true) = ((state u).1,(state u).2+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ←List.append_assoc, state_snoc, ih]
    simp [step, Nat.add_assoc]

private theorem state_embed (p : Node) : state (embed p) = (p,0) := by
  apply snoc_ind (P := fun a => state (embed a) = (a,0)) rfl _ p
  intro a k ih
  rw [embed_child, state_snoc, spine, state_spine_aux, ih]
  simp [step]

private theorem state_spine (p : Node) (j : Nat) : state (spine p j) = (p,j) := by
  simp [spine, state_spine_aux, state_embed]

private theorem rebuild (u : Address) : spine (state u).1 (state u).2 = u := by
  apply snoc_ind (P := fun a => spine (state a).1 (state a).2 = a) rfl _ u
  intro a b ih
  cases b with
  | true => simp only [state_snoc, step, if_true, spine_succ, ih]
  | false =>
    change spine (state (a ++ [false])).1 (state (a ++ [false])).2 = _
    simpa [state_snoc,step,spine,embed_child,List.append_assoc] using congrArg (fun b => b ++ [false]) ih

def Valid (nodes : List Node) (u : Address) : Prop :=
  ∃ p ∈ nodes, List.IsPrefix u (embed p)

private theorem valid_prefix {nodes : List Node} {u v : Address}
    (pre : List.IsPrefix u v) (valid : Valid nodes v) : Valid nodes u := by
  obtain ⟨p,hp,h⟩ := valid
  exact ⟨p,hp,pre.trans h⟩

noncomputable def binaryBag {V : Type} (nodes : List Node) (bag : Node → List V)
    (u : Address) : List V := by
  classical
  exact if Valid nodes u then bag (state u).1 else []

private theorem mem_binaryBag {V : Type} {nodes : List Node} {bag : Node → List V}
    {u : Address} {x : V} :
    x ∈ binaryBag nodes bag u ↔ Valid nodes u ∧ x ∈ bag (state u).1 := by
  classical
  by_cases h : Valid nodes u <;> simp [binaryBag,h]

theorem width_preserved {V : Type} (nodes : List Node) (bag : Node → List V)
    {k : Nat} (width : ∀ i, (bag i).length ≤ k) (u : Address) :
    (binaryBag nodes bag u).length ≤ k := by
  classical
  by_cases h : Valid nodes u
  · simpa [binaryBag,h] using width (state u).1
  · simp [binaryBag,h]

/-- The finite binary tree consists of prefixes of encodings of listed nodes. -/
def binaryNodes (nodes : List Node) : List Address :=
  nodes.flatMap fun node =>
    (List.range ((embed node).length+1)).map fun k => (embed node).take k

theorem valid_iff_listed (nodes : List Node) (u : Address) :
    Valid nodes u ↔ u ∈ binaryNodes nodes := by
  constructor
  · rintro ⟨p,hp,pre⟩
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,List.mem_map.mpr ⟨u.length,List.mem_range.mpr (by have := pre.length_le; omega),?_⟩⟩
    obtain ⟨suffix,he⟩ := pre
    rw [←he]
    exact List.take_left
  · intro mem
    obtain ⟨p,hp,b⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp b
    exact ⟨p,hp,List.take_prefix _ _⟩

variable {V : Type}

private abbrev Keep (nodes : List Node) (bag : Node → List V) (x : V) (a b : Address) : Prop :=
  Adjacent a b ∧ x ∈ binaryBag nodes bag a ∧ x ∈ binaryBag nodes bag b

private theorem keep_symm {nodes : List Node} {bag : Node → List V} {x : V} {a b : Address}
    (h : Keep nodes bag x a b) : Keep nodes bag x b a :=
  ⟨Or.symm h.1,h.2.2,h.2.1⟩

private theorem along_spine {nodes : List Node} {bag : Node → List V} {x : V}
    (p : Node) (j : Nat) (vx : x ∈ bag p) (dest : Valid nodes (spine p j)) :
    ∃ n, Walk (Keep nodes bag x) (embed p) (spine p j) n := by
  induction j with
  | zero => exact ⟨0,by simpa [spine] using (Walk.nil (edge := Keep nodes bag x) (embed p))⟩
  | succ j ih =>
    have before : Valid nodes (spine p j) := valid_prefix (by rw [spine_succ]; apply List.prefix_append) dest
    obtain ⟨_,walk⟩ := ih before
    have atJ := mem_binaryBag.mpr (And.intro before (by simpa [state_spine] using vx) :
      Valid nodes (spine p j) ∧ x ∈ bag (state (spine p j)).1)
    have atS := mem_binaryBag.mpr (And.intro dest (by simpa [state_spine] using vx) :
      Valid nodes (spine p (j+1)) ∧ x ∈ bag (state (spine p (j+1))).1)
    exact ⟨_,walk.append (.cons ⟨Or.inl ⟨true,spine_succ p j⟩,atJ,atS⟩ (.nil _))⟩

private theorem lift_child {nodes : List Node} {bag : Node → List V} {x : V} (p : Node)
    (j : Nat) (parent : x ∈ bag p) (child : x ∈ bag (p ++ [j])) (listed : p++[j] ∈ nodes) :
    ∃ n, Walk (Keep nodes bag x) (embed p) (embed (p++[j])) n := by
  have valid : Valid nodes (embed (p++[j])) := ⟨_,listed,List.prefix_refl _⟩
  have before : Valid nodes (spine p j) := valid_prefix (by rw [embed_child]; apply List.prefix_append) valid
  obtain ⟨_,walk⟩ := along_spine p j parent before
  have atParent := mem_binaryBag.mpr (And.intro before (by simpa [state_spine] using parent) :
    Valid nodes (spine p j) ∧ x ∈ bag (state (spine p j)).1)
  have atChild := mem_binaryBag.mpr (And.intro valid (by simpa [state_embed] using child) :
    Valid nodes (embed (p++[j])) ∧ x ∈ bag (state (embed (p++[j]))).1)
  exact ⟨_,walk.append (.cons ⟨Or.inl ⟨false,embed_child p j⟩,atParent,atChild⟩ (.nil _))⟩

private theorem lift_walk {nodes : List Node} {bag : Node → List V} {x : V}
    (listed : ∀ v i, v ∈ bag i → i ∈ nodes) {i j : Node} {k : Nat}
    (walk : Walk (fun a b => Neighbor a b ∧ x ∈ bag a ∧ x ∈ bag b) i j k) :
    ∃ n, Walk (Keep nodes bag x) (embed i) (embed j) n := by
  induction walk with
  | nil a => exact ⟨0,.nil _⟩
  | @cons a b c len step _ ih =>
    obtain ⟨_,tail⟩ := ih
    rcases step with ⟨⟨j,eq⟩ | ⟨j,eq⟩,ha,hb⟩
    · subst b
      obtain ⟨_,front⟩ := lift_child a j ha hb (listed _ _ hb)
      exact ⟨_,front.append tail⟩
    · subst a
      obtain ⟨_,front⟩ := lift_child b j hb ha (listed _ _ ha)
      exact ⟨_,(front.reverse keep_symm).append tail⟩

/-- Lifts all three tree decomposition axioms. For each vertex, copies on a
sibling chain first walk back to the canonical address of the original bag.
Between canonical addresses we lift the original connectedness walk. -/
theorem binary_model {edge : V → V → Prop} {t : Nat} (d : RootedDecomposition edge t) :
    BagModel edge Adjacent (binaryBag d.nodes d.bag) := by
  have present (v : V) (i : Node) (h : v ∈ d.bag i) :
      v ∈ binaryBag d.nodes d.bag (embed i) := by
    exact mem_binaryBag.mpr ⟨⟨_, d.listed v i h, List.prefix_refl _⟩,by simpa [state_embed] using h⟩
  constructor
  · intro v
    obtain ⟨i,h⟩ := d.model.vertexCovered v
    exact ⟨embed i,present v i h⟩
  · intro u v e
    obtain ⟨i,hu,hv⟩ := d.model.edgeCovered u v e
    exact ⟨embed i,present u i hu,present v i hv⟩
  · intro v a b ha hb
    obtain ⟨va,oa⟩ := mem_binaryBag.mp ha
    obtain ⟨vb,ob⟩ := mem_binaryBag.mp hb
    obtain ⟨_,orig⟩ := d.model.connected v (state a).1 (state b).1 oa ob
    obtain ⟨_,mid⟩ := lift_walk d.listed orig
    obtain ⟨_,left⟩ := along_spine (state a).1 (state a).2 oa (by simpa [rebuild] using va)
    obtain ⟨_,right⟩ := along_spine (state b).1 (state b).2 ob (by simpa [rebuild] using vb)
    rw [rebuild] at left right
    exact ⟨_,((left.reverse keep_symm).append mid).append right⟩

/-- Treewidth at most t, witnessed by a finite rooted tree decomposition
with arbitrary branching. The running-intersection axiom is connectivity of
the bags containing each vertex in the undirected parent/child tree. -/
def TreewidthAtMost (edge : V → V → Prop) (t : Nat) : Prop :=
  Nonempty (RootedDecomposition edge t)

open TreeCharts Packet Localization

/-- An ordinary proper ball-compression scheme for any finite graph of
treewidth at most t in the rooted address presentation. The decoder is fixed
before the sample; both retained points and the auxiliary bit string are
bounded independently of the number of graph vertices. -/
theorem treewidth_ball_scheme [DecidableEq V] (vertices : List V)
    (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (edge : V → V → Prop)
    (t : Nat) (tw : TreewidthAtMost edge t) :
    ∃ decoder : Wire V → Ball V,
      (∀ a b : Wire V, (∀ p, p ∈ a.sample ↔ p ∈ b.sample) → a.bits = b.bits →
        decoder a = decoder b) ∧
      ∀ pos neg : V → Prop, (∃ y, Agrees (ballMember edge) pos neg y) →
        ∃ wire : Wire V, wire.sample.length ≤ 4*(t+1)+3 ∧ wire.bits.length ≤ 18*(t+1)+13 ∧
          (wire.sample.map Prod.fst).Nodup ∧
          (∀ x b, (x,b) ∈ wire.sample → if b then pos x else neg x) ∧
          Agrees (ballMember edge) pos neg (decoder wire) := by
  obtain ⟨d⟩ := tw
  exact binary_tree_ball_scheme vertices all unique edge (binaryBag d.nodes d.bag)
    Adjacent (binary_model d) (fun _ _ h => h) t (width_preserved d.nodes d.bag d.width)

end GraphBallCompression.TreeBinarize

#print axioms GraphBallCompression.TreeBinarize.binary_model
#print axioms GraphBallCompression.TreeBinarize.treewidth_ball_scheme
