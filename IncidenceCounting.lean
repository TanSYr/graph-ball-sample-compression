import CliqueScheme
import LowerBound
import Counting

/-! Transfer a proper scheme on the incidence graph to a decoder on the
shattered element coordinates, using the ordinary message model of the two
upper bounds. -/

namespace GraphBallCompression.Incidence

open Packet Localization TreeCharts CliqueScheme Counting

private def groupPairs : List (Option Bool) → List PairCode
  | [] => []
  | [a] => [(a,none)]
  | a :: b :: xs => (a,b) :: groupPairs xs

private def ungroup : List PairCode → List (Option Bool)
  | [] => []
  | (a,b) :: xs => a :: b :: ungroup xs

private theorem group_exact (n : Nat) {xs : List (Option Bool)} (h : xs.length = 2*n) :
    (groupPairs xs).length = n ∧ ungroup (groupPairs xs) = xs := by
  induction n generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e,groupPairs,ungroup]
  | succ n ih =>
    cases xs with
    | nil => simp at h; omega
    | cons a rest =>
      cases rest with
      | nil => simp at h; omega
      | cons b xs =>
        have tail : xs.length = 2*n := by simp at h; omega
        obtain ⟨length, roundtrip⟩ := ih tail
        simp [groupPairs,ungroup,length,roundtrip]

private theorem count_group (xs : List (Option Bool)) :
    retained (groupPairs xs) = (xs.filterMap id).length := by
  match xs with
  | [] => rfl
  | [a] => cases a <;> rfl
  | a :: b :: tail =>
    have ih := count_group tail
    change a.toList.length + b.toList.length + retained (groupPairs tail) = _
    rw [ih]
    cases a <;> cases b <;> simp <;> omega

variable {X : Type}

private noncomputable def signAt (sample : List (X × Bool)) (x : X) : Option Bool := by
  classical
  exact if (x,true) ∈ sample then some true else if (x,false) ∈ sample then some false else none

private theorem sign_mem {sample : List (X × Bool)} {x : X} {b : Bool}
    (consistent : ∀ x, (x,true) ∈ sample → (x,false) ∉ sample) :
    signAt sample x = some b ↔ (x,b) ∈ sample := by
  classical
  cases b <;> by_cases t : (x,true) ∈ sample <;> by_cases f : (x,false) ∈ sample <;>
    simp_all [signAt]

private def sparse (coords : List X) (entries : List (Option Bool)) : List (X × Bool) :=
  (coords.zip entries).filterMap fun (x,v) => v.map fun b => (x,b)

private theorem sparse_map (coords : List X) (f : X → Option Bool) (x : X) (b : Bool) :
    (x,b) ∈ sparse coords (coords.map f) ↔ x ∈ coords ∧ f x = some b := by
  induction coords with
  | nil => simp [sparse]
  | cons a cs ih =>
    change (x,b) ∈ ((a, f a) :: cs.zip (cs.map f)).filterMap _ ↔ _
    rw [List.filterMap_cons]
    cases eq : f a with
    | none =>
      simpa [eq, sparse, List.mem_cons, or_and_right, eq_comm] using
        (show (x,b) ∈ sparse cs (cs.map f) ↔ (x = a ∨ x ∈ cs) ∧ f x = some b from by
          rw [ih]; constructor
          · rintro ⟨h,g⟩; exact ⟨Or.inr h,g⟩
          · rintro ⟨h|h,g⟩
            · subst x; simp [eq] at g
            · exact ⟨h,g⟩)
    | some v =>
      change (x,b) ∈ (a,v) :: sparse cs (cs.map f) ↔ _
      simp only [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨h,g⟩)
        · exact ⟨Or.inl rfl,eq⟩
        · exact ⟨Or.inr h,g⟩
      · rintro ⟨h|h,g⟩
        · subst x; exact Or.inl ⟨rfl,(Option.some.inj (g.symm.trans eq))⟩
        · exact Or.inr ⟨h,g⟩

private theorem filter_count (coords : List X) (f : X → Option Bool) :
    ((coords.map f).filterMap id).length = (coords.filter (fun x => (f x).isSome)).length := by
  induction coords with
  | nil => rfl
  | cons x xs ih => cases e : f x <;> simp [e] <;> simpa using ih

private theorem length_subset [DecidableEq X] {a b : List X}
    (ha : a.Nodup) (sub : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp ha
    have hx := sub (List.Mem.head _)
    have rest : xs ⊆ b.erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (fun e : y = x => fresh (e ▸ hy))).mpr (sub (List.Mem.tail _ hy))
    have le := ih tail rest
    rw [List.length_erase_of_mem hx] at le
    have ne : b.length ≠ 0 := fun e => by simp [List.length_eq_zero_iff.mp e] at hx
    simp only [List.length_cons]
    omega

private theorem nodup_map {Y : Type} (f : X → Y) (inj : ∀ {x y}, f x = f y → x = y)
    (a : List X) (nd : a.Nodup) : (a.map f).Nodup := by
  induction a with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      exact fresh ((inj eq) ▸ hy)
    · exact ih tail

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_,nodup_map Fin.succ (fun e => Fin.succ_inj.mp e) _ ih⟩
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact (Fin.succ_ne_zero i eq)

private theorem map_element_bits {d : Nat} (word : List Bool) (hw : word.length = d)
    (f : Fin d → Bool) (h : ∀ i, f i = word[i.val]'(hw ▸ i.isLt)) :
    (List.finRange d).map f = word := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange]
    exact h ⟨i,by omega⟩

/-- Lower bound in exactly the wire-and-decoder model of our upper bounds. -/
theorem incidence_scheme_lower (n p b : Nat) (scheme : HasBallScheme (@adjacent (2*n)) p b) :
    n ≤ 3*p+b+1 := by
  classical
  obtain ⟨dec,ext,enc⟩ := scheme
  let ids := List.finRange (2*n)
  let xs : List (Vertex (2*n)) := ids.map Sum.inl
  have xslen : xs.length = 2*n := by simp [xs,ids]
  have nd : xs.Nodup := nodup_map Sum.inl (fun e => Sum.inl.inj e) ids (finRange_nodup _)
  let read := fun (s : List PairCode) (bits : List Bool) =>
    let wire : Wire (Vertex (2*n)) := ⟨sparse xs (ungroup s),bits⟩
    ids.map fun i => decide (ballMember adjacent (dec wire) (Sum.inl i))
  apply shattered_pair_bound n p b read
  intro word hw
  let f : Labeling (2*n) := fun i => word[i.val]'(by rw [hw]; exact i.isLt)
  let pos := fun v : Vertex (2*n) => match v with
    | .inl i => f i = true
    | .inr _ => False
  let neg := fun v : Vertex (2*n) => match v with
    | .inl i => f i = false
    | .inr _ => False
  obtain ⟨center,hit⟩ := shatters_elements _ f
  have realizes : Agrees (ballMember adjacent) pos neg (some (center,1)) := by
    constructor
    · rintro (i | s) h
      · exact (hit _).mpr h
      · exact h.elim
    · rintro (i | s) h
      · exact fun isIn => Bool.noConfusion ((hit _).mp isIn |>.symm.trans h)
      · exact h.elim
  obtain ⟨wire,pointBudget,bitBudget,_,origin,valid⟩ := enc pos neg ⟨_,realizes⟩
  have consistent (v : Vertex (2*n)) (hp : (v,true) ∈ wire.sample) (hn : (v,false) ∈ wire.sample) :
      False := by
    have t := origin v true hp
    have u := origin v false hn
    cases v <;> simp_all [pos,neg]
  have onCoords (v : Vertex (2*n)) (bit : Bool) (h : (v,bit) ∈ wire.sample) : v ∈ xs := by
    cases v with
    | inl i =>
      exact List.mem_map.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    | inr _ => cases bit <;> exact (origin _ _ h).elim
  let signs := xs.map (signAt wire.sample)
  obtain ⟨len,roundtrip⟩ := group_exact n (xs := signs) (by simpa [signs] using xslen)
  let rebuilt : Wire (Vertex (2*n)) := ⟨sparse xs (ungroup (groupPairs signs)),wire.bits⟩
  have same : dec rebuilt = dec wire := by
    apply ext rebuilt wire _ rfl
    rintro ⟨v,t⟩
    change (v,t) ∈ sparse xs (ungroup (groupPairs signs)) ↔ _
    rw [roundtrip, sparse_map, sign_mem consistent]
    exact ⟨And.right, fun h => ⟨onCoords v t h,h⟩⟩
  refine ⟨groupPairs signs,wire.bits,len,?_,bitBudget,?_⟩
  · rw [count_group, show signs = _ from rfl, filter_count]
    have filtered := nd.sublist (List.filter_sublist (p := fun x => (signAt wire.sample x).isSome))
    have sub : xs.filter (fun x => (signAt wire.sample x).isSome) ⊆ wire.sample.map Prod.fst := by
      intro v hv
      have selected := (List.mem_filter.mp hv).2
      cases h : signAt wire.sample v with
      | none => simp [h] at selected
      | some bit => exact List.mem_map.mpr ⟨(v,bit),(sign_mem consistent).mp h,rfl⟩
    have bound := length_subset filtered sub
    simpa using Nat.le_trans bound (by simpa using pointBudget)
  · change ids.map (fun i => decide (ballMember adjacent (dec rebuilt) (.inl i))) = word
    rw [same]
    apply map_element_bits word hw
    intro i
    change decide (ballMember adjacent (dec wire) (.inl i)) = f i
    cases h : f i with
    | false => exact decide_eq_false (valid.2 (.inl i) h)
    | true => exact decide_eq_true (valid.1 (.inl i) h)

end GraphBallCompression.Incidence

#print axioms GraphBallCompression.Incidence.incidence_scheme_lower
