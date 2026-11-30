import Separator

/-! The incidence graphs from the lower-bound example in Bourneuf et al.
Restricting radius-one balls to the element vertices realizes every labeling.
A star decomposition shows that the same graph has treewidth at most k.
-/

namespace GraphBallCompression.Incidence

open SeparatorGeometry

abbrev Labeling (k : Nat) := Fin k → Bool
abbrev Vertex (k : Nat) := Sum (Fin k) (Labeling k)

def adjacent {k : Nat} : Vertex k → Vertex k → Prop
  | .inl i, .inr f | .inr f, .inl i => f i = true
  | _, _ => False

theorem adjacent_symm {k : Nat} (u v : Vertex k) : adjacent u v ↔ adjacent v u := by
  cases u <;> cases v <;> rfl

theorem adjacent_irrefl {k : Nat} (v : Vertex k) : ¬ adjacent v v := by
  cases v <;> exact id

private theorem radius_one {V : Type} {edge : V → V → Prop} {u v : V} :
    InBall edge u 1 v ↔ u = v ∨ edge u v := by
  constructor
  · rintro ⟨n,walk,bound⟩
    cases n with
    | zero => cases walk; exact Or.inl rfl
    | succ m =>
      have hm : m = 0 := by omega
      subst m
      cases walk with
      | cons e tail =>
        cases tail
        exact Or.inr e
  · rintro (rfl | e)
    · exact ⟨0,.nil _,by decide⟩
    · exact ⟨1,.cons e (.nil _),by decide⟩

/-- Each dichotomy of the k distinct element vertices is the trace of a
radius-one ball. The center is its corresponding subset vertex. -/
theorem shatters_elements (k : Nat) (f : Labeling k) :
    ∃ c : Vertex k, ∀ i : Fin k, InBall adjacent c 1 (.inl i) ↔ f i = true := by
  exact ⟨.inr f,fun i => by simp [radius_one, adjacent]⟩

private def labels : (k : Nat) → List (Labeling k)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => (labels k).flatMap fun f => [Fin.cases false f, Fin.cases true f]

private theorem mem_labels (k : Nat) (f : Labeling k) : f ∈ labels k := by
  induction k with
  | zero =>
    simp only [labels, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    let tail := fun i : Fin k => f i.succ
    have cons : Fin.cases (f 0) tail = f := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    apply List.mem_flatMap.mpr
    refine ⟨tail,ih tail,?_⟩
    rw [←cons]
    cases f 0 <;> simp

private def elements (k : Nat) : List (Vertex k) := (List.finRange k).map Sum.inl

private theorem mem_elements {k : Nat} (i : Fin k) : (Sum.inl i : Vertex k) ∈ elements k := by
  apply List.mem_map.mpr
  refine ⟨i,?_,rfl⟩
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- An explicit finite listing includes all vertices of this example. -/
def vertices (k : Nat) : List (Vertex k) := elements k ++ (labels k).map Sum.inr

theorem all_vertices {k : Nat} (v : Vertex k) : v ∈ vertices k := by
  cases v with
  | inl i => exact List.mem_append_left _ (mem_elements i)
  | inr f => exact List.mem_append_right _ (List.mem_map.mpr ⟨f,mem_labels k f,rfl⟩)

/-- The center is none, the leaf indexed by a subset f is some f. Each leaf
bag contains all k element vertices and its own subset vertex. -/
def star {k : Nat} (i j : Option (Labeling k)) : Prop :=
  (i = none ∧ j ≠ none) ∨ (i ≠ none ∧ j = none)

def bag (k : Nat) : Option (Labeling k) → List (Vertex k)
  | none => elements k
  | some f => .inr f :: elements k

theorem bag_size (k : Nat) (i : Option (Labeling k)) : (bag k i).length ≤ k+1 := by
  cases i <;> simp [bag,elements]

private theorem elem_in_bag {k : Nat} (v : Fin k) (i : Option (Labeling k)) :
    (Sum.inl v : Vertex k) ∈ bag k i := by
  cases i with
  | none => exact mem_elements v
  | some f => exact List.Mem.tail _ (mem_elements v)

private theorem subset_in_bag {k : Nat} (f : Labeling k) (i : Option (Labeling k)) :
    (Sum.inr f : Vertex k) ∈ bag k i ↔ i = some f := by
  cases i <;> simp [bag,elements,eq_comm]

/-- This is a width-at-most-k tree decomposition on the literal star tree.
The center and leaves are explicit; connectivity of every bag fiber is
witnessed by walks of length at most two. -/
theorem star_decomposition (k : Nat) : BagModel (@adjacent k) star (bag k) := by
  constructor
  · rintro (i | f)
    · exact ⟨none,elem_in_bag i none⟩
    · exact ⟨some f,(subset_in_bag f _).mpr rfl⟩
  · rintro (i | f) (j | g) e
    · exact e.elim
    · exact ⟨some g,elem_in_bag i _,(subset_in_bag g _).mpr rfl⟩
    · exact ⟨some f,(subset_in_bag f _).mpr rfl,elem_in_bag j _⟩
    · exact e.elim
  · rintro (u | f) i j hi hj
    · let rel := fun a b => star a b ∧ (Sum.inl u : Vertex k) ∈ bag k a ∧ .inl u ∈ bag k b
      have toRoot (f : Labeling k) : rel (some f) none :=
        ⟨Or.inr ⟨Option.some_ne_none _,rfl⟩,elem_in_bag _ _,elem_in_bag _ _⟩
      have fromRoot (f : Labeling k) : rel none (some f) :=
        ⟨Or.inl ⟨rfl,Option.some_ne_none _⟩,elem_in_bag _ _,elem_in_bag _ _⟩
      cases i <;> cases j
      · exact ⟨0,.nil _⟩
      · exact ⟨1,.cons (fromRoot _) (.nil _)⟩
      · exact ⟨1,.cons (toRoot _) (.nil _)⟩
      · exact ⟨2,.cons (toRoot _) (.cons (fromRoot _) (.nil _))⟩
    · rw [subset_in_bag] at hi hj
      subst i
      subst j
      exact ⟨0,.nil _⟩

end GraphBallCompression.Incidence

#print axioms GraphBallCompression.Incidence.shatters_elements
#print axioms GraphBallCompression.Incidence.all_vertices
#print axioms GraphBallCompression.Incidence.star_decomposition
#print axioms GraphBallCompression.Incidence.bag_size
