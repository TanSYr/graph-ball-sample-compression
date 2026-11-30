import TreeBinarize
import LowerBound

/-! Realize the incidence graph's explicit star of bags in the finite
rooted-tree definition used by the main treewidth theorem. -/

namespace GraphBallCompression.Incidence

open TreeBinarize SeparatorGeometry

private def code : (k : Nat) → Labeling k → Nat
  | 0, _ => 0
  | k+1, f => 2 * code k (fun i => f i.succ) + (if f 0 then 1 else 0)

private theorem code_lt (k : Nat) (f : Labeling k) : code k f < 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    have h := ih (fun i => f i.succ)
    simp only [code, Nat.pow_succ]
    split <;> omega

private theorem code_injective (k : Nat) (a b : Labeling k) (eq : code k a = code k b) : a = b := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    let fa : Labeling k := fun i => a i.succ
    let fb : Labeling k := fun i => b i.succ
    change 2*code k fa + (if a 0 then 1 else 0) = 2*code k fb + (if b 0 then 1 else 0) at eq
    have both : a 0 = b 0 ∧ code k fa = code k fb := by
      cases ha : a 0 <;> cases hb : b 0 <;> simp [ha,hb] at eq ⊢ <;> omega
    have tails := ih fa fb both.2
    funext i
    exact Fin.cases both.1 (fun j => congrFun tails j) i

private def place {k : Nat} : Option (Labeling k) → Node
  | none => []
  | some f => [code k f]

private theorem place_injective {k : Nat} {a b : Option (Labeling k)} (h : place a = place b) :
    a = b := by
  cases a with
  | none => cases b <;> simp_all [place]
  | some f =>
    cases b with
    | none => simp [place] at h
    | some g => exact congrArg some (code_injective k f g (by simpa [place] using h))

private def addresses (k : Nat) : List Node :=
  [] :: (List.range (2^k)).map (fun i => [i])

private theorem listed_place {k : Nat} (a : Option (Labeling k)) : place a ∈ addresses k := by
  cases a with
  | none => exact List.Mem.head _
  | some f =>
    exact List.Mem.tail _ (List.mem_map.mpr ⟨code k f,List.mem_range.mpr (code_lt k f),rfl⟩)

private theorem addresses_closed (k : Nat) (u : Node) (hu : u ∈ addresses k)
    (v : Node) (pre : List.IsPrefix v u) : v ∈ addresses k := by
  rcases List.mem_cons.mp hu with rfl | leaf
  · have eq : v = [] := by simpa using pre
    exact eq ▸ List.Mem.head _
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp leaf
    rcases List.prefix_concat_iff.mp (show List.IsPrefix v ([] ++ [a]) from pre) with eq | p
    · exact eq ▸ List.Mem.tail _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    · have eq : v = [] := by simpa using p
      exact eq ▸ List.Mem.head _

private noncomputable def addrBag (k : Nat) (u : Node) : List (Vertex k) := by
  classical
  exact if h : ∃ i : Option (Labeling k), place i = u then bag k h.choose else []

private theorem at_place {k : Nat} (i : Option (Labeling k)) : addrBag k (place i) = bag k i := by
  classical
  have h : ∃ j : Option (Labeling k), place j = place i := ⟨i,rfl⟩
  simp [addrBag,h,place_injective h.choose_spec]

private theorem origin {k : Nat} {u : Node} {x : Vertex k} (hx : x ∈ addrBag k u) :
    ∃ i : Option (Labeling k), place i = u := by
  classical
  by_cases h : ∃ i : Option (Labeling k), place i = u
  · exact h
  · simp [addrBag,h] at hx

private theorem neighbor_of_star {k : Nat} {i j : Option (Labeling k)} (h : star i j) :
    Neighbor (place i) (place j) := by
  rcases h with ⟨rfl,hj⟩ | ⟨hi,rfl⟩
  · cases j with
    | none => exact (hj rfl).elim
    | some f => exact Or.inl ⟨code k f,rfl⟩
  · cases i with
    | none => exact (hi rfl).elim
    | some f => exact Or.inr ⟨code k f,rfl⟩

private theorem place_walk {k : Nat} (x : Vertex k) {i j : Option (Labeling k)} {n : Nat}
    (w : Walk (fun a b => star a b ∧ x ∈ bag k a ∧ x ∈ bag k b) i j n) :
    Walk (fun a b => Neighbor a b ∧ x ∈ addrBag k a ∧ x ∈ addrBag k b) (place i) (place j) n := by
  induction w with
  | nil _ => exact .nil _
  | cons step _ ih =>
    exact .cons ⟨neighbor_of_star step.1, (at_place _).symm ▸ step.2.1,
      (at_place _).symm ▸ step.2.2⟩ ih

/-- Both sides use the *same* adjacency and radius-one balls as the
shattering theorem. The original root and its subset-indexed leaves are
placed at the empty address and one-entry addresses, respectively. -/
theorem incidence_treewidth (k : Nat) : TreewidthAtMost (@adjacent k) k := by
  classical
  have original := star_decomposition k
  refine ⟨⟨addresses k,List.Mem.head _,addresses_closed k,addrBag k,?_,?_,?_⟩⟩
  · intro v u hv
    obtain ⟨i,rfl⟩ := origin hv
    exact listed_place i
  · constructor
    · intro v
      obtain ⟨i,hi⟩ := original.vertexCovered v
      exact ⟨place i,by simpa [at_place] using hi⟩
    · intro v w e
      obtain ⟨i,hi,hj⟩ := original.edgeCovered v w e
      exact ⟨place i,by simpa [at_place] using hi,by simpa [at_place] using hj⟩
    · intro v u w hu hw
      obtain ⟨i,rfl⟩ := origin hu
      obtain ⟨j,rfl⟩ := origin hw
      obtain ⟨n,path⟩ := original.connected v i j ((at_place i) ▸ hu) ((at_place j) ▸ hw)
      exact ⟨n,place_walk _ path⟩
  · intro u
    by_cases h : ∃ i : Option (Labeling k), place i = u
    · obtain ⟨i,rfl⟩ := h
      simpa [at_place] using bag_size k i
    · simp [addrBag,h]

private def uniqueList {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | a :: xs => if a ∈ xs then uniqueList xs else a :: uniqueList xs

private theorem uniqueList_mem {X : Type} [DecidableEq X] (x : X) (xs : List X) :
    x ∈ uniqueList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    by_cases h : a ∈ xs
    · simp [uniqueList,h,ih]
      intro eq
      exact eq ▸ h
    · simp [uniqueList,h,ih]

private theorem uniqueList_nodup {X : Type} [DecidableEq X] (xs : List X) : (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    by_cases h : a ∈ xs <;> simp [uniqueList,h,ih,uniqueList_mem]

noncomputable def vertexOrder (k : Nat) : List (Vertex k) := by
  classical
  exact uniqueList (vertices k)

theorem vertexOrder_complete (k : Nat) (v : Vertex k) : v ∈ vertexOrder k := by
  classical
  exact (uniqueList_mem _ _).mpr (all_vertices v)

theorem vertexOrder_nodup (k : Nat) : (vertexOrder k).Nodup := by
  classical
  exact uniqueList_nodup _

end GraphBallCompression.Incidence

#print axioms GraphBallCompression.Incidence.incidence_treewidth
#print axioms GraphBallCompression.Incidence.vertexOrder_complete
#print axioms GraphBallCompression.Incidence.vertexOrder_nodup
