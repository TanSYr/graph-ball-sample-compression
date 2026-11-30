import NLC

/-!
A clique-width expression over a fixed palette compiles to a binary NLC
expression over the same palette. The compilation threads pending insertions
down the tree so that a cross-child edge can be decided at its unique join.
Outgoing relabelings are returned separately until the parent join uses them.
-/

namespace GraphBallCompression.CWGeometry

open GraphBallCompression.SeparatorGeometry

variable {Q : Type}

/-- Atom, disjoint union, relabeling, and insertion of every edge between
two label classes. A simultaneous relabeling includes the usual elementary
rename. Edge insertion keeps the graph loop-free. -/
inductive CWExpr (Q : Type) where
  | atom (q : Q)
  | union (l r : CWExpr Q)
  | rename (e : CWExpr Q) (f : Q → Q)
  | insert (e : CWExpr Q) (a b : Q)

/-- The standard clique-width syntax inside the more general compiler syntax.
A relabeling replaces one label and fixes every other label. An insertion
requires two distinct labels. Identity relabelings are harmless. -/
def WellFormed : CWExpr Q → Prop
  | .atom _ => True
  | .union l r => WellFormed l ∧ WellFormed r
  | .rename e f => WellFormed e ∧ ∃ a b, f a = b ∧ ∀ q, q ≠ a → f q = q
  | .insert e a b => WellFormed e ∧ a ≠ b

def Vertex : CWExpr Q → Type
  | .atom _ => Unit
  | .union l r => Sum (Vertex l) (Vertex r)
  | .rename e _ => Vertex e
  | .insert e _ _ => Vertex e

def label : (e : CWExpr Q) → Vertex e → Q
  | .atom q, _ => q
  | .union l _, .inl u => label l u
  | .union _ r, .inr u => label r u
  | .rename e f, u => f (label e u)
  | .insert e _ _, u => label e u

def pair (a b p q : Q) : Prop := (p = a ∧ q = b) ∨ (p = b ∧ q = a)

def Adjacent : (e : CWExpr Q) → Vertex e → Vertex e → Prop
  | .atom _, _, _ => False
  | .union l _, .inl u, .inl v => Adjacent l u v
  | .union _ r, .inr u, .inr v => Adjacent r u v
  | .union _ _, .inl _, .inr _ => False
  | .union _ _, .inr _, .inl _ => False
  | .rename e _, u, v => Adjacent e u v
  | .insert e a b, u, v => Adjacent e u v ∨ (u ≠ v ∧ pair a b (label e u) (label e v))

private structure Future (Q : Type) where
  edges : Q → Q → Prop
  flip : ∀ {p q}, edges p q → edges q p

private def nonePending : Future Q := ⟨fun _ _ => False, id⟩

private def pull (f : Q → Q) (later : Future Q) : Future Q :=
  ⟨fun p q => later.edges (f p) (f q), later.flip⟩

private def add (a b : Q) (later : Future Q) : Future Q where
  edges p q := pair a b p q ∨ later.edges p q
  flip := by
    rintro _ _ ((⟨h, k⟩ | ⟨h, k⟩) | h)
    · exact Or.inl (Or.inr ⟨k, h⟩)
    · exact Or.inl (Or.inl ⟨k, h⟩)
    · exact Or.inr (later.flip h)

private def finish : CWExpr Q → Q → Q
  | .atom _ => id
  | .union _ _ => id
  | .rename e f => f ∘ finish e
  | .insert e _ _ => finish e

private def build : CWExpr Q → Future Q → NLCGeometry.Expr Q
  | .atom q, _ => .leaf q
  | .union l r, later => .join (build l later) (build r later) (finish l) (finish r) later.edges
  | .rename e f, later => build e (pull f later)
  | .insert e a b, later => build e (add a b later)

private def into : (e : CWExpr Q) → (later : Future Q) → Vertex e → NLCGeometry.Vertex (build e later)
  | .atom _, _, _ => ()
  | .union l _, later, .inl u => Sum.inl (into l later u)
  | .union _ r, later, .inr u => Sum.inr (into r later u)
  | .rename e f, later, u => into e (pull f later) u
  | .insert e a b, later, u => into e (add a b later) u

private def out : (e : CWExpr Q) → (later : Future Q) → NLCGeometry.Vertex (build e later) → Vertex e
  | .atom _, _, _ => ()
  | .union l _, later, .inl u => Sum.inl (out l later u)
  | .union _ r, later, .inr u => Sum.inr (out r later u)
  | .rename e f, later, u => out e (pull f later) u
  | .insert e a b, later, u => out e (add a b later) u

private theorem out_into (e : CWExpr Q) (later : Future Q) (v : Vertex e) :
    out e later (into e later v) = v := by
  induction e generalizing later with
  | atom q => cases v; rfl
  | union l r il ir =>
    cases v with
    | inl x => exact congrArg Sum.inl (il later x)
    | inr x => exact congrArg Sum.inr (ir later x)
  | rename e f ih => exact ih (pull f later) v
  | insert e a b ih => exact ih (add a b later) v

private theorem into_out (e : CWExpr Q) (later : Future Q) (v : NLCGeometry.Vertex (build e later)) :
    into e later (out e later v) = v := by
  induction e generalizing later with
  | atom q => cases v; rfl
  | union l r il ir =>
    cases v with
    | inl x => exact congrArg Sum.inl (il later x)
    | inr x => exact congrArg Sum.inr (ir later x)
  | rename e f ih => exact ih (pull f later) v
  | insert e a b ih => exact ih (add a b later) v

private theorem compiled_label (e : CWExpr Q) (later : Future Q) (v : Vertex e) :
    finish e (NLCGeometry.label (build e later) (into e later v)) = label e v := by
  induction e generalizing later with
  | atom _ => rfl
  | union l r il ir =>
    cases v with
    | inl x => exact il later x
    | inr x => exact ir later x
  | rename e f ih => exact congrArg f (ih (pull f later) v)
  | insert e a b ih => exact ih (add a b later) v

private theorem compiled_edges (e : CWExpr Q) (later : Future Q) (u v : Vertex e) :
    NLCGeometry.Adjacent (build e later) (into e later u) (into e later v) ↔
      Adjacent e u v ∨ (u ≠ v ∧ later.edges (label e u) (label e v)) := by
  induction e generalizing later with
  | atom _ => cases u; cases v; simp [NLCGeometry.Adjacent, build, into, Adjacent]
  | union l r il ir =>
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        change NLCGeometry.Adjacent (build l later) (into l later u) (into l later v) ↔
          Adjacent l u v ∨ ((Sum.inl u : Sum (Vertex l) (Vertex r)) ≠ Sum.inl v ∧
            later.edges (label l u) (label l v))
        simpa only [ne_eq, Sum.inl.injEq] using il later u v
      | inr v =>
        change later.edges (finish l (NLCGeometry.label _ (into l later u)))
          (finish r (NLCGeometry.label _ (into r later v))) ↔
          False ∨ (Sum.inl u ≠ Sum.inr v ∧ later.edges (label l u) (label r v))
        simp [compiled_label]
    | inr u =>
      cases v with
      | inr v =>
        change NLCGeometry.Adjacent (build r later) (into r later u) (into r later v) ↔
          Adjacent r u v ∨ ((Sum.inr u : Sum (Vertex l) (Vertex r)) ≠ Sum.inr v ∧
            later.edges (label r u) (label r v))
        simpa only [ne_eq, Sum.inr.injEq] using ir later u v
      | inl v =>
        change later.edges (finish l (NLCGeometry.label _ (into l later v)))
          (finish r (NLCGeometry.label _ (into r later u))) ↔
          False ∨ (Sum.inr u ≠ Sum.inl v ∧ later.edges (label r u) (label l v))
        simp only [compiled_label, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_or]
        exact ⟨later.flip, later.flip⟩
  | rename e f ih => exact ih (pull f later) u v
  | insert e a b ih =>
    change NLCGeometry.Adjacent (build e (add a b later)) (into e (add a b later) u)
        (into e (add a b later) v) ↔ _
    rw [ih]
    simp only [add, Adjacent, label, and_or_left, or_assoc]

def compile (e : CWExpr Q) : NLCGeometry.Expr Q := build e nonePending

def toNLC (e : CWExpr Q) : Vertex e → NLCGeometry.Vertex (compile e) := into e nonePending

def fromNLC (e : CWExpr Q) : NLCGeometry.Vertex (compile e) → Vertex e := out e nonePending

theorem from_to (e : CWExpr Q) (v : Vertex e) : fromNLC e (toNLC e v) = v :=
  out_into e nonePending v

theorem to_from (e : CWExpr Q) (v : NLCGeometry.Vertex (compile e)) : toNLC e (fromNLC e v) = v :=
  into_out e nonePending v

theorem adjacent_iff (e : CWExpr Q) (u v : Vertex e) :
    NLCGeometry.Adjacent (compile e) (toNLC e u) (toNLC e v) ↔ Adjacent e u v := by
  simpa [compile, toNLC, nonePending] using compiled_edges e nonePending u v

private theorem map_walk {A B : Type} {p : A → A → Prop} {q : B → B → Prop} (f : A → B)
    (push : ∀ {u v}, p u v → q (f u) (f v)) {u v : A} {n : Nat} (w : Walk p u v n) :
    Walk q (f u) (f v) n := by
  induction w with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (push step) ih

theorem ball_iff_of_iso {A B : Type} {p : A → A → Prop} {q : B → B → Prop}
    (f : A → B) (g : B → A) (gf : ∀ u, g (f u) = u) (fg : ∀ v, f (g v) = v)
    (equiv : ∀ u v, p u v ↔ q (f u) (f v)) (c x : A) (r : Nat) :
    InBall p c r x ↔ InBall q (f c) r (f x) := by
  constructor
  · rintro ⟨n, walk, le⟩
    exact ⟨n, map_walk f (fun {u v} h => (equiv u v).mp h) walk, le⟩
  · rintro ⟨n, walk, le⟩
    have back {u v : B} (edge : q u v) : p (g u) (g v) := by
      apply (equiv _ _).mpr
      simpa [fg] using edge
    have source := map_walk g (fun h => back h) walk
    exact ⟨n, by simpa [gf] using source, le⟩

theorem ball_iff (e : CWExpr Q) (c x : Vertex e) (r : Nat) :
    InBall (Adjacent e) c r x ↔ InBall (NLCGeometry.Adjacent (compile e)) (toNLC e c) r (toNLC e x) :=
  ball_iff_of_iso (toNLC e) (fromNLC e) (from_to e) (to_from e)
    (fun u v => (adjacent_iff e u v).symm) c x r

end GraphBallCompression.CWGeometry

#print axioms GraphBallCompression.CWGeometry.adjacent_iff
#print axioms GraphBallCompression.CWGeometry.ball_iff
