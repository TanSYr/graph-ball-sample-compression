import Std

/-!
Private witnesses for unions of threshold sets.
Ziren TANG (HKUST(GZ)) and OpenAI Codex, research draft.
Lean 4.19.0, standard library only. A point is in row i at cutoff b when
its nonnegative rank is strictly less than b; zero disables the row.
The graph decompositions used in the accompanying note are external inputs.
-/

namespace GraphBallCompression

variable {I X : Type}

def Covers (rows : List I) (rank : I → X → Nat) (pos : X → Prop)
    (b : I → Nat) : Prop :=
  ∀ x, pos x → ∃ i ∈ rows, rank i x < b i

private theorem sum_mono (rows : List I) {a b : I → Nat} (h : ∀ i, a i ≤ b i) :
    (rows.map a).sum ≤ (rows.map b).sum := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h j) ih

private theorem sum_strict (rows : List I) {a b : I → Nat} (h : ∀ i, a i ≤ b i)
    {i : I} (hi : i ∈ rows) (hs : a i < b i) :
    (rows.map a).sum < (rows.map b).sum := by
  induction rows with
  | nil => simp at hi
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with eq | mem
    · subst j
      exact Nat.add_lt_add_of_lt_of_le hs (sum_mono js h)
    · exact Nat.add_lt_add_of_le_of_lt (h j) (ih mem)

private theorem least_cost {Y : Type} (ok : Y → Prop) (cost : Y → Nat)
    (y : Y) (hy : ok y) : ∃ z, ok z ∧ ∀ w, ok w → cost z ≤ cost w := by
  classical
  suffices step : ∀ k z, cost z = k → ok z → ∃ u, ok u ∧ ∀ w, ok w → cost u ≤ cost w by
    exact step (cost y) y rfl hy
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z hk hz
    by_cases cheaper : ∃ w, ok w ∧ cost w < k
    · obtain ⟨w, hw, lt⟩ := cheaper
      exact ih (cost w) lt w rfl hw
    · refine ⟨z, hz, fun w hw => ?_⟩
      apply Classical.byContradiction
      intro h
      exact cheaper ⟨w, hw, by omega⟩

/-- A positive example in the outer layer of its own row and outside all other rows. -/
def Private (rows : List I) (rank : I → X → Nat) (pos : X → Prop)
    (b : I → Nat) (i : I) (x : X) : Prop :=
  pos x ∧ rank i x + 1 = b i ∧ ∀ j ∈ rows, j ≠ i → b j ≤ rank j x

theorem shrink_to_private (rows : List I) (rank : I → X → Nat) (pos : X → Prop)
    (cap : I → Nat) (input : Covers rows rank pos cap) :
    ∃ b, (∀ j, b j ≤ cap j) ∧ Covers rows rank pos b ∧
      ∀ i ∈ rows, 0 < b i → ∃ x, Private rows rank pos b i x := by
  classical
  let ok := fun b : I → Nat => (∀ j, b j ≤ cap j) ∧ Covers rows rank pos b
  obtain ⟨b, hb, least⟩ := least_cost ok (fun a => (rows.map a).sum) cap
    ⟨fun _ => Nat.le_refl _, input⟩
  refine ⟨b, hb.1, hb.2, ?_⟩
  intro i hi active
  let smaller := fun j => if j = i then b j - 1 else b j
  have le : ∀ j, smaller j ≤ b j := by
    intro j
    simp only [smaller]
    split <;> omega
  have lt : smaller i < b i := by simp [smaller]; omega
  have fail : ¬ Covers rows rank pos smaller := by
    intro covers
    have lower := sum_strict rows le hi lt
    exact (Nat.not_le_of_lt lower) (least smaller ⟨fun j => Nat.le_trans (le j) (hb.1 j), covers⟩)
  by_cases counter : ∃ x, pos x ∧ ∀ j ∈ rows, smaller j ≤ rank j x
  · obtain ⟨x, hx, miss⟩ := counter
    obtain ⟨k, hk, hits⟩ := hb.2 x hx
    have same : k = i := by
      apply Classical.byContradiction
      intro ne
      have bad := miss k hk
      simp [smaller, ne] at bad
      omega
    subst k
    have edge := miss i hi
    simp only [smaller, if_pos rfl] at edge
    refine ⟨x, hx, by omega, ?_⟩
    intro j hj ne
    simpa [smaller, ne] using miss j hj
  · exfalso
    apply fail
    intro x hx
    apply Classical.byContradiction
    intro nohit
    apply counter
    refine ⟨x, hx, ?_⟩
    intro j hj
    apply Classical.byContradiction
    intro h
    exact nohit ⟨j, hj, by omega⟩

/-- W records an unordered collection of chosen positive points: every active row
has a witness in W and every element of W is a private witness of an active row.
Decoding requires only membership in W and the active-row mask. -/
theorem decode_private (rows : List I) (rank : I → X → Nat) (pos : X → Prop)
    (b : I → Nat) (W : X → Prop)
    (complete : ∀ i ∈ rows, 0 < b i → ∃ p, W p ∧ Private rows rank pos b i p)
    (sound : ∀ p, W p → ∃ j ∈ rows, 0 < b j ∧ Private rows rank pos b j p)
    {i : I} (hi : i ∈ rows) (active : 0 < b i) (x : X) :
    (rank i x < b i) ↔ (∀ p, W p → rank i x ≤ rank i p) := by
  constructor
  · intro hit p hp
    obtain ⟨j, _, _, _, edge, outside⟩ := sound p hp
    by_cases eq : i = j
    · subst j
      omega
    · have h := outside i hi eq
      omega
  · intro decoded
    obtain ⟨p, hp, _, edge, _⟩ := complete i hi active
    have h := decoded p hp
    omega

/-- Given at least one negative example, each row has a closest negative. -/
theorem negative_witness (rank : I → X → Nat) (neg : X → Prop)
    (nonempty : ∃ x, neg x) (i : I) :
    ∃ p, neg p ∧ ∀ x, neg x → rank i p ≤ rank i x := by
  obtain ⟨x, hx⟩ := nonempty
  exact least_cost neg (rank i) x hx

/-- Any row-union candidate avoiding the retained negative examples avoids every
negative. Only membership in the unordered union of representatives is needed. -/
theorem negatives_transfer (rows : List I) (rank : I → X → Nat) (neg W : X → Prop)
    (witnesses : ∀ i ∈ rows, ∀ x, neg x → ∃ p, W p ∧ rank i p ≤ rank i x)
    (cand : I → Nat) (avoids : ∀ p, W p → ∀ i ∈ rows, cand i ≤ rank i p) :
    ∀ x, neg x → ∀ i ∈ rows, cand i ≤ rank i x := by
  intro x hx i hi
  obtain ⟨p, hp, le⟩ := witnesses i hi x hx
  exact Nat.le_trans (avoids p hp i hi) le

private theorem collect (rows : List I) (R : I → X → Prop) :
    ∃ W : List X, W.length ≤ rows.length ∧
      (∀ i ∈ rows, (∃ x, R i x) → ∃ x ∈ W, R i x) ∧
      ∀ x ∈ W, ∃ i ∈ rows, R i x := by
  classical
  let pick := fun i => if h : ∃ x, R i x then some h.choose else none
  refine ⟨rows.filterMap pick, List.length_filterMap_le _ _, ?_, ?_⟩
  · intro i hi has
    exact ⟨has.choose, List.mem_filterMap.mpr ⟨i, hi, by simp [pick, has]⟩, has.choose_spec⟩
  · intro x hx
    obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp hx
    by_cases has : ∃ z, R i z
    · have e : has.choose = x := by simpa [pick, has] using eq
      exact ⟨i, hi, e ▸ has.choose_spec⟩
    · simp [pick, has] at eq

def RowUnion (rows : List I) (rank : I → X → Nat) (b : I → Nat) (x : X) : Prop :=
  ∃ i ∈ rows, rank i x < b i

/-- Decoder test. It uses only membership in each witness set and the active
mask on the publicly known rows. Its answer is invariant under reordering
and removal of duplicates from either witness list. -/
def Accept (rows : List I) (rank : I → X → Nat) (active : I → Prop)
    (P N : List X) (h : X → Prop) : Prop :=
  (∀ i ∈ rows, active i → ∀ x, (∀ p ∈ P, rank i x ≤ rank i p) → h x) ∧
  (∀ z ∈ N, ¬h z)

/-- For ANY subclass of unions of m fixed threshold rows, a proper decoder
can choose any class member passing Accept. At most m positive and m negative
samples suffice, with the activity mask restricted to the m rows. -/
theorem proper_certificate (rows : List I) (rank : I → X → Nat)
    (family : (X → Prop) → Prop)
    (rep : ∀ h, family h → ∃ b, ∀ x, h x ↔ RowUnion rows rank b x)
    (pos neg : X → Prop) (target : X → Prop) (hf : family target)
    (hp : ∀ x, pos x → target x) (hn : ∀ x, neg x → ¬target x) :
    ∃ (active : I → Prop) (P N : List X),
      P.length ≤ rows.length ∧ N.length ≤ rows.length ∧
      (∀ x ∈ P, pos x) ∧ (∀ x ∈ N, neg x) ∧
      Accept rows rank active P N target ∧
      ∀ f, family f → Accept rows rank active P N f →
        (∀ x, pos x → f x) ∧ (∀ x, neg x → ¬f x) := by
  classical
  obtain ⟨cap, hc⟩ := rep target hf
  obtain ⟨b, le, cov, priv⟩ :=
    shrink_to_private rows rank pos cap (fun x hx => (hc x).mp (hp x hx))
  obtain ⟨P, lenP, pc, ps⟩ := collect rows
    (fun i x => 0 < b i ∧ Private rows rank pos b i x)
  obtain ⟨N, lenN, nc, ns⟩ := collect rows
    (fun i z => neg z ∧ ∀ x, neg x → rank i z ≤ rank i x)
  have hasP : ∀ i ∈ rows, 0 < b i → ∃ p, p ∈ P ∧ Private rows rank pos b i p := by
    intro i hi ha
    obtain ⟨w, hw⟩ := priv i hi ha
    obtain ⟨p, hmem, _, hpriv⟩ := pc i hi ⟨w, ha, hw⟩
    exact ⟨p, hmem, hpriv⟩
  have recover (i : I) := decode_private rows rank pos b (fun x => x ∈ P) hasP ps (i := i)
  refine ⟨fun i => 0 < b i, P, N, lenP, lenN, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, _, privateX⟩ := ps x hx
    exact privateX.1
  · intro x hx
    obtain ⟨_, _, negX, _⟩ := ns x hx
    exact negX
  · constructor
    · intro i hi ai x inside
      have hit := (recover i hi ai x).mpr inside
      exact (hc x).mpr ⟨i, hi, Nat.lt_of_lt_of_le hit (le i)⟩
    · intro z hz
      obtain ⟨_, _, negZ, _⟩ := ns z hz
      exact hn z negZ
  · intro f fam accepted
    constructor
    · intro x hx
      obtain ⟨i, hi, hit⟩ := cov x hx
      have ai : 0 < b i := by omega
      exact accepted.1 i hi ai x ((recover i hi ai x).mp hit)
    · intro x hx bad
      obtain ⟨a, ha⟩ := rep f fam
      obtain ⟨i, hi, hit⟩ := (ha x).mp bad
      obtain ⟨p, mem, _, nearest⟩ := nc i hi (negative_witness rank neg ⟨x, hx⟩ i)
      exact accepted.2 p mem ((ha p).mpr ⟨i, hi, Nat.lt_of_le_of_lt (nearest x hx) hit⟩)

private theorem mask_entry (rows : List I) (on : I → Bool) (i : I) :
    (i, true) ∈ rows.zip (rows.map on) ↔ i ∈ rows ∧ on i = true := by
  induction rows with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨eq, lit⟩ | ⟨mem, lit⟩)
      · subst j
        exact ⟨Or.inl rfl, lit.symm⟩
      · exact ⟨Or.inr mem, lit⟩
    · rintro ⟨eq | mem, lit⟩
      · subst j
        exact Or.inl ⟨rfl, lit.symm⟩
      · exact Or.inr ⟨mem, lit⟩

/-- A concrete one-bit-per-row mask. Neither list order nor multiplicity can
be observed by Accept. A retained point's sample label determines its list. -/
theorem proper_bits (rows : List I) (rank : I → X → Nat)
    (family : (X → Prop) → Prop)
    (rep : ∀ h, family h → ∃ b, ∀ x, h x ↔ RowUnion rows rank b x)
    (pos neg target : X → Prop) (hf : family target)
    (hp : ∀ x, pos x → target x) (hn : ∀ x, neg x → ¬target x) :
    ∃ (bits : List Bool) (P N : List X),
      bits.length = rows.length ∧ P.length ≤ rows.length ∧ N.length ≤ rows.length ∧
      (∀ x ∈ P, pos x) ∧ (∀ x ∈ N, neg x) ∧
      let active := fun i => (i, true) ∈ rows.zip bits
      Accept rows rank active P N target ∧
      ∀ f, family f → Accept rows rank active P N f →
        (∀ x, pos x → f x) ∧ (∀ x, neg x → ¬f x) := by
  classical
  obtain ⟨a, P, N, lp, ln, sp, sn, valid, correct⟩ :=
    proper_certificate rows rank family rep pos neg target hf hp hn
  let on := fun i => decide (a i)
  let bits := rows.map on
  have eqv (i : I) (hi : i ∈ rows) : (i, true) ∈ rows.zip bits ↔ a i := by
    rw [show bits = rows.map on from rfl, mask_entry]
    simp [hi, on]
  refine ⟨bits, P, N, List.length_map on, lp, ln, sp, sn,
    ⟨fun i hi h => valid.1 i hi ((eqv i hi).mp h), valid.2⟩, ?_⟩
  intro f h accepted
  exact correct f h ⟨fun i hi ha => accepted.1 i hi ((eqv i hi).mpr ha), accepted.2⟩

end GraphBallCompression

#print axioms GraphBallCompression.shrink_to_private
#print axioms GraphBallCompression.decode_private
#print axioms GraphBallCompression.negative_witness
#print axioms GraphBallCompression.negatives_transfer

#print axioms GraphBallCompression.proper_certificate
#print axioms GraphBallCompression.proper_bits
