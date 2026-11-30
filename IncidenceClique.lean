import LowerBound
import CliqueScheme

/-! An explicit clique-width construction for the radius-one shattering example.
Element colors stay fixed. New vertices use a temporary color and are joined
only to the specified element colors before they receive their final color. -/

namespace GraphBallCompression.IncidenceClique

open CWGeometry

variable {X Q : Type}

/-- A well-formed expression interpreted on an externally named vertex type. -/
private structure Real (X Q : Type) (color : X → Q) (edge : X → X → Prop) where
  expr : CWExpr Q
  wf : WellFormed expr
  f : X → CWGeometry.Vertex expr
  g : CWGeometry.Vertex expr → X
  gf : ∀ u, g (f u) = u
  fg : ∀ v, f (g v) = v
  lab : ∀ u, label expr (f u) = color u
  adj : ∀ u v, Adjacent expr (f u) (f v) ↔ edge u v

private def literal (e : CWExpr Q) (wf : WellFormed e) :
    Real (CWGeometry.Vertex e) Q (label e) (Adjacent e) :=
  ⟨e,wf,id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩

private def changeEdges {lab : X → Q} {old new : X → X → Prop} (p : Real X Q lab old)
    (eq : ∀ u v, old u v ↔ new u v) : Real X Q lab new :=
  {p with adj := fun u v => (p.adj u v).trans (eq u v)}

private def addEdge {lab : X → Q} {edge : X → X → Prop} (p : Real X Q lab edge)
    (a b : Q) (ne : a ≠ b) :
    Real X Q lab (fun u v => edge u v ∨ (u ≠ v ∧ pair a b (lab u) (lab v))) where
  expr := .insert p.expr a b
  wf := ⟨p.wf, ne⟩
  f := p.f
  g := p.g
  gf := p.gf
  fg := p.fg
  lab := p.lab
  adj u v := by
    have equal : p.f u = p.f v ↔ u = v :=
      ⟨fun h => by simpa [p.gf] using congrArg p.g h, congrArg p.f⟩
    change Adjacent p.expr (p.f u) (p.f v) ∨ (_ ∧ _) ↔ _
    simp only [p.adj, ne_eq, equal, p.lab]

private def recolor [DecidableEq Q] {lab : X → Q} {edge : X → X → Prop}
    (p : Real X Q lab edge) (a b : Q) :
    Real X Q (fun x => if lab x = a then b else lab x) edge where
  expr := .rename p.expr (fun q => if q = a then b else q)
  wf := ⟨p.wf,a,b,by simp,fun q h => by simp [h]⟩
  f := p.f
  g := p.g
  gf := p.gf
  fg := p.fg
  lab u := by change (if label p.expr (p.f u) = a then b else _) = _; rw [p.lab]
  adj := p.adj

private def staged (edge : X → X → Prop) (lab : X → Q) (a : Q) (targets : List Q) (u v : X) :
    Prop := edge u v ∨ (u ≠ v ∧
      ((lab u = a ∧ lab v ∈ targets) ∨ (lab v = a ∧ lab u ∈ targets)))

private noncomputable def addAll {lab : X → Q} {edge : X → X → Prop} (p : Real X Q lab edge)
    (a : Q) (targets : List Q) (fresh : a ∉ targets) : Real X Q lab (staged edge lab a targets) := by
  induction targets with
  | nil => exact changeEdges p (fun _ _ => by simp [staged])
  | cons q qs ih =>
    have ne : a ≠ q := fun h => fresh (List.mem_cons.mpr (Or.inl h))
    let prev := ih (fun h => fresh (List.mem_cons.mpr (Or.inr h)))
    apply changeEdges (addEdge prev a q ne)
    intro u v
    simp only [staged, pair, List.mem_cons]
    constructor
    · rintro ((old | ⟨d,h⟩) | ⟨d,h⟩)
      · exact Or.inl old
      · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inr ⟨d,Or.inl ⟨ha,Or.inr hb⟩⟩
        · exact Or.inr ⟨d,Or.inr ⟨ha,Or.inr hb⟩⟩
      · rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · exact Or.inr ⟨d,Or.inl ⟨ha,Or.inl hb⟩⟩
        · exact Or.inr ⟨d,Or.inr ⟨ha,Or.inl hb⟩⟩
    · rintro (old | ⟨d,(⟨ha,hb | hb⟩ | ⟨ha,hb | hb⟩)⟩)
      · exact Or.inl (Or.inl old)
      · exact Or.inr ⟨d,Or.inl ⟨ha,hb⟩⟩
      · exact Or.inl (Or.inr ⟨d,Or.inl ⟨ha,hb⟩⟩)
      · exact Or.inr ⟨d,Or.inr ⟨hb,ha⟩⟩
      · exact Or.inl (Or.inr ⟨d,Or.inr ⟨ha,hb⟩⟩)

private abbrev Key (k : Nat) := Fin (k+2)
private def fresh (k : Nat) : Key k := ⟨k,by omega⟩
private def archive (k : Nat) : Key k := ⟨k+1,by omega⟩
private def elemKey {k : Nat} (i : Fin k) : Key k := ⟨i.val,by omega⟩

private def color {k : Nat} : Incidence.Vertex k → Key k
  | .inl i => elemKey i
  | .inr _ => archive k

private theorem not_fresh {k : Nat} (v : Incidence.Vertex k) : color v ≠ fresh k := by
  intro h
  have eq := congrArg Fin.val h
  cases v with
  | inl i => change i.val = k at eq; omega
  | inr _ => change k+1 = k at eq; omega

private def emptySet (k : Nat) : Incidence.Labeling k := fun _ => false

private structure Partial (k : Nat) where
  expr : CWExpr (Key k)
  wf : WellFormed expr
  name : CWGeometry.Vertex expr → Incidence.Vertex k
  inj : ∀ {u v}, name u = name v → u = v
  lab : ∀ u, label expr u = color (name u)
  adj : ∀ u v, Adjacent expr u v ↔ Incidence.adjacent (name u) (name v)

private def Seen {k : Nat} (p : Partial k) (v : Incidence.Vertex k) :=
  ∃ u, p.name u = v

private def seed (k : Nat) : Partial k :=
  ⟨.atom (archive k),trivial,fun _ => .inr (emptySet k),fun {u v} _ => by cases u; cases v; rfl,
    fun _ => rfl, fun _ _ => Iff.rfl⟩

private def names {k : Nat} (p : Partial k) (v : Incidence.Vertex k) :
    Sum (CWGeometry.Vertex p.expr) Unit → Incidence.Vertex k
  | .inl u => p.name u
  | .inr _ => v

private theorem names_inj {k : Nat} (p : Partial k) (v : Incidence.Vertex k)
    (new : ¬Seen p v) {x y} (eq : names p v x = names p v y) : x = y := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (p.inj eq)
    | inr b => exact False.elim (new ⟨a,eq⟩)
  | inr a =>
    cases y with
    | inl b => exact False.elim (new ⟨b,eq.symm⟩)
    | inr b => exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- Introduce one vertex whose neighbors already built are exactly the
selected old colors. The resulting graph is again induced on its names. -/
private theorem attach {k : Nat} (p : Partial k) (v : Incidence.Vertex k)
    (targets : List (Key k)) (freshness : fresh k ∉ targets)
    (neighbors : ∀ u, Incidence.adjacent (p.name u) v ↔ color (p.name u) ∈ targets) :
    ∃ s : Partial k, ∀ x, Seen s x ↔ Seen p x ∨ x = v := by
  classical
  by_cases already : Seen p v
  · exact ⟨p, fun x => ⟨Or.inl, fun h => h.elim id (fun eq => eq ▸ already)⟩⟩
  let base := CWExpr.union p.expr (.atom (fresh k))
  let X := CWGeometry.Vertex base
  let init := literal base (show WellFormed base from ⟨p.wf,trivial⟩)
  let result := recolor (addAll init (fresh k) targets freshness) (fresh k) (color v)
  have colors (x : X) :
      (if label base x = fresh k then color v else label base x) = color (names p v x) := by
    cases x with
    | inl u => change (if label p.expr u = fresh k then _ else _) = color (p.name u)
               simp [base,label,p.lab,not_fresh]
    | inr u => simp [base,label,names]
  have edges (x y : X) : staged (Adjacent base) (label base) (fresh k) targets x y ↔
      Incidence.adjacent (names p v x) (names p v y) := by
    cases x with
    | inl u =>
      cases y with
      | inl w =>
        simp [staged,base,Adjacent,label,names,p.lab,not_fresh,p.adj]
      | inr _ =>
        simp [staged,base,Adjacent,label,names,p.lab,not_fresh,neighbors]
    | inr u =>
      cases y with
      | inl w =>
        rw [Incidence.adjacent_symm]
        simp [staged,base,Adjacent,label,names,p.lab,not_fresh,neighbors]
      | inr w =>
        cases u; cases w
        simp [staged,base,Adjacent,names,Incidence.adjacent_irrefl]
  let s : Partial k := {
    expr := result.expr
    wf := result.wf
    name := fun u => names p v (result.g u)
    inj := fun {u w} eq => by
      have h := names_inj p v already eq
      simpa [result.fg] using congrArg result.f h
    lab := fun u => by
      have h := (result.lab (result.g u)).trans (colors (result.g u))
      simpa [result.fg] using h
    adj := fun u w => by
      have h := (result.adj (result.g u) (result.g w)).trans (edges (result.g u) (result.g w))
      simpa [result.fg] using h }
  refine ⟨s,fun x => ?_⟩
  constructor
  · rintro ⟨u,h⟩
    change names p v (result.g u) = x at h
    cases eq : result.g u with
    | inl w => exact Or.inl ⟨w, by simpa [eq,names] using h⟩
    | inr w => exact Or.inr (by simpa [eq,names] using h.symm)
  · rintro (⟨u,h⟩ | eq)
    · exact ⟨result.f (.inl u), by change names p v (result.g _) = x; simpa [result.gf,names] using h⟩
    · exact ⟨result.f (.inr ()), by change names p v (result.g _) = x; simpa [result.gf,names] using eq.symm⟩

private theorem add_elements {k : Nat} (ids : List (Fin k)) :
    ∃ p : Partial k, ∀ x, Seen p x ↔ x = .inr (emptySet k) ∨ ∃ i ∈ ids, x = .inl i := by
  induction ids with
  | nil =>
    refine ⟨seed k, fun x => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, or_false]
    exact ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨(),h.symm⟩⟩
  | cons i is ih =>
    obtain ⟨p,support⟩ := ih
    have hook (u : CWGeometry.Vertex p.expr) :
        Incidence.adjacent (p.name u) (.inl i) ↔ color (p.name u) ∈ [] := by
      have present := (support (p.name u)).mp ⟨u,rfl⟩
      rcases present with h | ⟨j,_,h⟩ <;> rw [h] <;> simp [Incidence.adjacent,emptySet]
    obtain ⟨s,adds⟩ := attach p (.inl i) [] (by simp) hook
    refine ⟨s,fun x => ?_⟩
    rw [adds,support]
    constructor
    · rintro ((h | ⟨j,hj,h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,h⟩
      · exact Or.inr ⟨i,List.mem_cons_self,h⟩
    · rintro (h | ⟨j,hj,h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hj with rfl | tail
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨j,tail,h⟩)

private def selected {k : Nat} (f : Incidence.Labeling k) : List (Key k) :=
  ((List.finRange k).filter f).map elemKey

private theorem selected_elem {k : Nat} (f : Incidence.Labeling k) (i : Fin k) :
    elemKey i ∈ selected f ↔ f i = true := by
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have ji : j = i := Fin.ext (congrArg (fun q : Key k => q.val) eq)
    exact ji ▸ (List.mem_filter.mp hj).2
  · intro h
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩,rfl⟩

private theorem selected_range {k : Nat} (f : Incidence.Labeling k) {q : Key k}
    (h : q ∈ selected f) : q.val < k := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact i.isLt

private theorem add_subsets {k : Nat} (p : Partial k) (fs : List (Incidence.Labeling k)) :
    ∃ s : Partial k, ∀ x, Seen s x ↔ Seen p x ∨ ∃ f ∈ fs, x = .inr f := by
  induction fs with
  | nil => exact ⟨p,fun _ => by simp⟩
  | cons f rest ih =>
    obtain ⟨s,old⟩ := ih
    have freshColor : fresh k ∉ selected f := fun h => (Nat.lt_irrefl k) (selected_range f h)
    have hook (u : CWGeometry.Vertex s.expr) :
        Incidence.adjacent (s.name u) (.inr f) ↔ color (s.name u) ∈ selected f := by
      cases s.name u with
      | inl i => exact (selected_elem f i).symm
      | inr g =>
        change False ↔ archive k ∈ selected f
        exact ⟨False.elim,fun h => by have bad : k+1 < k := selected_range f h; omega⟩
    obtain ⟨z,adds⟩ := attach s (.inr f) (selected f) freshColor hook
    refine ⟨z,fun x => ?_⟩
    rw [adds,old]
    constructor
    · rintro ((h | ⟨g,hg,h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,h⟩
      · exact Or.inr ⟨f,List.mem_cons_self,h⟩
    · rintro (h | ⟨g,hg,h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hg with rfl | tail
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨g,tail,h⟩)

/-- Every incidence graph on k elements and all their subsets has standard
clique-width at most k+2, on the original vertex type of the shattering proof. -/
theorem incidence_cliquewidth (k : Nat) :
    CliqueScheme.HasCliqueWidthAtMost (@Incidence.adjacent k) (k+2) := by
  classical
  obtain ⟨p,base⟩ := add_elements (List.finRange k)
  let subsetName : Incidence.Vertex k → Option (Incidence.Labeling k) := fun x =>
    match x with | .inl _ => none | .inr f => some f
  let sets := (Incidence.vertices k).filterMap subsetName
  have full (f : Incidence.Labeling k) : f ∈ sets :=
    List.mem_filterMap.mpr ⟨.inr f, Incidence.all_vertices _, rfl⟩
  obtain ⟨s,added⟩ := add_subsets p sets
  have covers (x : Incidence.Vertex k) : Seen s x := by
    apply (added x).mpr
    cases x with
    | inl i => exact Or.inl ((base _).mpr (Or.inr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
    | inr f => exact Or.inr ⟨f,full f,rfl⟩
  refine Or.inr ⟨s.expr, fun x => (covers x).choose, s.name, s.wf,
    fun x => (covers x).choose_spec, fun u => s.inj (covers (s.name u)).choose_spec, ?_⟩
  intro u v
  simpa only [(covers u).choose_spec,(covers v).choose_spec] using
    (s.adj (covers u).choose (covers v).choose).symm

end GraphBallCompression.IncidenceClique

#print axioms GraphBallCompression.IncidenceClique.incidence_cliquewidth
