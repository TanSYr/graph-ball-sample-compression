import NLC
import Locator
import Localized

/-! The address locator chooses both boundaries of an NLC expression from
three retained leaves. Singleton addresses use a single fixed-center row. -/

namespace GraphBallCompression.CliqueCharts

open NLCGeometry Locator Localization TwinGeometry SeparatorGeometry
variable {Q : Type}

def home : (e : Expr Q) → Vertex e → Address
  | .leaf _, _ => []
  | .join l _ _ _ _, .inl v => false :: home l v
  | .join _ r _ _ _, .inr v => true :: home r v

private theorem home_injective (e : Expr Q) {v w : Vertex e}
    (eq : home e v = home e w) : v = w := by
  induction e with
  | leaf _ => cases v; cases w; rfl
  | join l r f g link ihL ihR =>
    cases v <;> cases w <;> simp only [home, List.cons.injEq] at eq
    · exact congrArg Sum.inl (ihL eq.2)
    · cases eq.1
    · cases eq.1
    · exact congrArg Sum.inr (ihR eq.2)

def atPrefix : (e : Expr Q) → Address → Option (Subtree e)
  | e, [] => some ⟨e, .here e⟩
  | .leaf _, _ :: _ => none
  | .join l r f g rel, false :: rest =>
    (atPrefix l rest).map (fun ⟨s,p⟩ => ⟨s, .left p r f g rel⟩)
  | .join l r f g rel, true :: rest =>
    (atPrefix r rest).map (fun ⟨s,p⟩ => ⟨s, .right p l f g rel⟩)

def Contains (st : Option (Subtree e)) (x : Vertex e) : Prop :=
  match st with
  | some ⟨_,p⟩ => ∃ u, p.lift u = x
  | none => False

theorem contains_iff (e : Expr Q) (p : Address) (v : Vertex e) :
    Contains (atPrefix e p) v ↔ Below p (home e v) := by
  induction e generalizing p with
  | leaf x =>
    cases p <;> simp [atPrefix, Contains, Occurrence.lift, home, Below]
  | join l r f g link il ir =>
    cases p with
    | nil => simp [Contains, atPrefix, Occurrence.lift, Below]
    | cons bit rest =>
      cases bit with
      | false =>
        cases v with
        | inl u =>
          have h := il rest u
          cases z : atPrefix l rest with
          | none => simpa [Contains,atPrefix,z,home,Below,Occurrence.lift,Sum.inl.injEq,Sum.inr.injEq] using h
          | some st =>
            rcases st with ⟨s,occ⟩
            have sub : (∃ v, occ.lift v = u) ↔ Below rest (home l u) := by
              simpa [Contains,z] using h
            simp only [atPrefix, z, Option.map_some, Contains, Occurrence.lift, home]
            constructor
            · rintro ⟨v,eq⟩
              exact List.cons_prefix_cons.mpr ⟨rfl,sub.mp ⟨v,Sum.inl.inj eq⟩⟩
            · intro pref
              obtain ⟨v,eq⟩ := sub.mpr (List.cons_prefix_cons.mp pref).2
              exact ⟨v,congrArg Sum.inl eq⟩
        | inr w =>
          cases z : atPrefix l rest <;> simp [Contains,atPrefix,z,home,Below,Occurrence.lift]
      | true =>
        cases v with
        | inr w =>
          have h := ir rest w
          cases z : atPrefix r rest with
          | none => simpa [Contains,atPrefix,z,home,Below,Occurrence.lift,Sum.inl.injEq,Sum.inr.injEq] using h
          | some st =>
            rcases st with ⟨s,occ⟩
            have sub : (∃ v, occ.lift v = w) ↔ Below rest (home r w) := by
              simpa [Contains,z] using h
            simp only [atPrefix, z, Option.map_some, Contains, Occurrence.lift, home]
            constructor
            · rintro ⟨v,eq⟩
              exact List.cons_prefix_cons.mpr ⟨rfl,sub.mp ⟨v,Sum.inr.inj eq⟩⟩
            · intro pref
              obtain ⟨v,eq⟩ := sub.mpr (List.cons_prefix_cons.mp pref).2
              exact ⟨v,congrArg Sum.inr eq⟩
        | inl u =>
          cases z : atPrefix r rest <;> simp [Contains,atPrefix,z,home,Below,Occurrence.lift]

private theorem outside_first (e : Expr Q) (b : Option Address) (qs : List Q) (x : Vertex e) :
    (sampleCut e (b.bind (atPrefix e)) qs).near x ↔
      (match b with | none => True | some a => ¬Below a (home e x)) := by
  cases b with
  | none => rfl
  | some a =>
    have h := contains_iff e a x
    cases z : atPrefix e a with
    | none => simp [z, Contains] at h; simp [sampleCut,z,h]
    | some st =>
      rcases st with ⟨s,occ⟩
      simpa [sampleCut, z, Occurrence.cut, Occurrence.Outside, Contains] using not_congr h

private theorem outside_second (e : Expr Q) (q : Address) (qs : List Q)
    (valid : atPrefix e q ≠ none) (x : Vertex e) :
    (centerCut e (atPrefix e q) qs).near x ↔ ¬Below q (home e x) := by
  have h := contains_iff e q x
  cases z : atPrefix e q with
  | none => contradiction
  | some st =>
    rcases st with ⟨s,occ⟩
    simpa [centerCut, z, Occurrence.cut, Occurrence.Outside, Contains] using not_congr h

abbrev Ball (e : Expr Q) := Option (Vertex e × Nat)

def member (e : Expr Q) : Ball e → Vertex e → Prop
  | none, _ => False
  | some (c,r), x => InBall (NLCGeometry.Adjacent e) c r x

abbrev Indices (e : Expr Q) := Sum (Vertex e) (Sum Q Q)

noncomputable def singleCenters (e : Expr Q) (a : Address) : List (Vertex e) := by
  classical
  exact if h : ∃ v, home e v = a then [h.choose] else []

private theorem singleCenters_mem (e : Expr Q) (a : Address) (x : Vertex e) :
    x ∈ singleCenters e a ↔ home e x = a := by
  classical
  by_cases h : ∃ v, home e v = a
  · simp only [singleCenters, dif_pos h, List.mem_singleton]
    exact ⟨fun eq => eq ▸ h.choose_spec,fun eq => home_injective e (eq.trans h.choose_spec.symm)⟩
  · simp [singleCenters,h, show home e x ≠ a from fun hit => h ⟨x,hit⟩]

private theorem singleCenters_length (e : Expr Q) (a : Address) :
    (singleCenters e a).length ≤ 1 := by
  classical
  by_cases ex : ∃ v, home e v = a <;> simp [singleCenters,ex]

/-- Admissible-ball predicates narrow the decoder to genuine balls in every mode. -/
noncomputable def shapeChart (e : Expr Q) (qs : List Q) :
    Shape → Chart (Vertex e) (Indices e) (Ball e)
  | .singleton a =>
    ⟨fun _ => True, fun y => match y with
      | none => True | some (c,_) => home e c = a,
     (singleCenters e a).map Sum.inl, fun k x => match k with
      | .inl v => fixedRank (vertices e) (NLCGeometry.Adjacent e) v x | .inr _ => 0⟩
  | .region q b =>
    let l := sampleCut e (b.bind (atPrefix e)) qs
    let r := centerCut e (atPrefix e q) qs
    ⟨fun x => ¬l.near x ∨ r.near x, fun y => match y with
      | none => True | some (c,_) => l.near c ∧ ¬r.near c,
     (combinedRows l r).map Sum.inr, fun k x => match k with
      | .inr i => combinedRank (vertices e) (NLCGeometry.Adjacent e) l r i x | .inl _ => 0⟩

theorem represent (e : Expr Q) (qs : List Q) (all : ∀ q, q ∈ qs) (sh : Shape) :
    Represents (shapeChart e qs sh) (member e) := by
  intro y allow
  cases y with
  | none =>
    exact ⟨fun _ => 0, fun x _ => ⟨False.elim,fun ⟨_,_,bad⟩ => Nat.not_lt_zero _ bad⟩⟩
  | some pair =>
    obtain ⟨c,r⟩ := pair
    cases sh with
    | singleton a =>
      have hc := (singleCenters_mem e a c).mpr allow
      refine ⟨fun k => match k with
        | .inl v => cutoff (vertices e) (NLCGeometry.Adjacent e) c r v | .inr _ => 0, ?_⟩
      intro x _
      have h := single_bag_ball_rows (all_vertices e) (NLCGeometry.Adjacent e)
        (singleCenters e a) hc x r
      constructor
      · intro pos
        obtain ⟨s,hs,hit⟩ := h.mp pos
        exact ⟨.inl s,List.mem_map.mpr ⟨s,hs,rfl⟩,hit⟩
      · rintro ⟨i,mem,hit⟩
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
        exact h.mpr ⟨s,hs,hit⟩
    | region q b =>
      let l := sampleCut e (b.bind (atPrefix e)) qs
      let t := centerCut e (atPrefix e q) qs
      refine ⟨fun k => match k with
        | .inr i => combinedCutoff (vertices e) (NLCGeometry.Adjacent e) l t c r i
        | .inl _ => 0, ?_⟩
      intro x hx
      have h := nlc_two_cut_ball_rows e (b.bind (atPrefix e)) (atPrefix e q) qs all c x r allow hx
      constructor
      · intro positive
        obtain ⟨s,hs,hit⟩ := h.mp positive
        exact ⟨.inr s,List.mem_map.mpr ⟨s,hs,rfl⟩,hit⟩
      · rintro ⟨i,mem,hit⟩
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
        exact h.mpr ⟨s,hs,hit⟩

def frame (e : Expr Q) (bit : Bool) (s : Packet.Slots (Vertex e)) : Shape :=
  readShape (home e) bit s.first s.second s.third

theorem charts_locate (e : Expr Q) (qs : List Q) :
    Locates (fun bit s => shapeChart e qs (frame e bit s)) (member e) := by
  classical
  intro pos neg
  rintro ⟨y, fits⟩
  let anyLeaf : (e' : Expr Q) → Vertex e' := fun e' => by
    induction e' with
    | leaf _ => exact ()
    | join _ _ _ _ _ first _ => exact .inl first
  let center := match y with | none => anyLeaf e | some (c,_) => c
  let sample := fun v => pos v ∨ neg v
  let marked := fun a => ∃ v, sample v ∧ home e v = a
  obtain ⟨code,hm,fit⟩ := locate marked (home e center)
  obtain ⟨bit,a,b,c,rec,source⟩ := pack_slots (home e) sample code hm
  let s : Packet.Slots (Vertex e) := ⟨a,b,c⟩
  have sh : frame e bit s = code.decode := rec
  refine ⟨bit,s,y,fits,?_,source,?_⟩
  · change (shapeChart e qs (frame e bit s)).eligible y
    rw [sh]
    cases eq : code.decode with
    | singleton node =>
      rw [eq] at fit
      cases y with
      | none => trivial
      | some vr => exact (show node = home e center from fit).symm
    | region q excl =>
      rw [eq] at fit
      have incl := (show inside q excl (home e center) ∧ _ from fit).1
      have valid : atPrefix e q ≠ none := by
        intro miss
        have h := (contains_iff e q center).mpr incl.1
        simp [miss, Contains] at h
      cases y with
      | none => trivial
      | some vr =>
        exact ⟨(outside_first e excl qs center).mpr incl.2,
          fun h => ((outside_second e q qs valid center).mp h) incl.1⟩
  · intro x hx
    change (shapeChart e qs (frame e bit s)).domain x
    rw [sh]
    cases eq : code.decode with
    | singleton node => trivial
    | region q excl =>
      rw [eq] at fit
      change inside q excl (home e center) ∧ _ at fit
      have valid : atPrefix e q ≠ none := by
        intro miss
        have h := (contains_iff e q center).mpr fit.1.1
        simp [miss,Contains] at h
      have out := fit.2 (home e x) ⟨x,hx,rfl⟩
      by_cases top : Below q (home e x)
      · exact Or.inl fun h => out ⟨top,(outside_first e excl qs x).mp h⟩
      · exact Or.inr ((outside_second e q qs valid x).mpr top)

/-- End-to-end ordinary proper compression on the graph of an arbitrary NLC
expression. The color palette, the graph and the decoder are fixed in advance. -/
theorem nlc_ball_scheme (e : Expr Q) (qs : List Q) (all : ∀ q, q ∈ qs) :
    ∃ decoder : Packet.Wire (Vertex e) → Ball e,
      (∀ a b : Packet.Wire (Vertex e), (∀ p, p ∈ a.sample ↔ p ∈ b.sample) →
        a.bits = b.bits → decoder a = decoder b) ∧
      ∀ pos neg : Vertex e → Prop, (∃ y, Agrees (member e) pos neg y) →
        ∃ wire : Packet.Wire (Vertex e), wire.sample.length ≤ 4*qs.length+3 ∧
          wire.bits.length ≤ 18*qs.length+13 ∧ (wire.sample.map Prod.fst).Nodup ∧
          (∀ x b, (x,b) ∈ wire.sample → if b then pos x else neg x) ∧
          Agrees (member e) pos neg (decoder wire) := by
  classical
  let chart := fun bit s => shapeChart e qs (frame e bit s)
  have someColor : ∃ q, q ∈ qs := by
    induction e with
    | leaf q => exact ⟨q,all q⟩
    | join _ _ _ _ _ ih _ => exact ih
  obtain ⟨q, hq⟩ := someColor
  have positive : 0 < qs.length := List.length_pos_of_mem hq
  have count (bit : Bool) (s : Packet.Slots (Vertex e)) :
      (chart bit s).rows.length ≤ 2*qs.length := by
    change (shapeChart e qs (frame e bit s)).rows.length ≤ _
    cases frame e bit s with
    | singleton a =>
      simp only [shapeChart, List.length_map]
      have le := singleCenters_length e a
      omega
    | region q b =>
      simp only [shapeChart, List.length_map]
      exact nlc_row_count e (b.bind (atPrefix e)) (atPrefix e q) qs
  refine ⟨reconstruct (vertices e) none chart (member e),
    reconstruct_ext (vertices e) none chart (member e), ?_⟩
  intro pos neg h
  obtain ⟨w,plen,blen,nd,orig,correct⟩ := localized_scheme (vertices e) (all_vertices e)
    (vertices_nodup e) (member e) none chart (2*qs.length) count
    (fun bit s => represent e qs all (frame e bit s)) (charts_locate e qs) pos neg h
  exact ⟨w,by omega,by omega,nd,orig,correct⟩

end GraphBallCompression.CliqueCharts

#print axioms GraphBallCompression.CliqueCharts.nlc_ball_scheme
