import Mathlib

/-! Du Preez et al., Problem 6.9. The finite sets below count named color assignments for which the moved entries form a standard tableau. The recurrence constructs one column at a time and tracks the open colored paths.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace TableauColoring
/-- Read the highest, lowest, highest, ... remaining site. -/
def zigzag {X : Type*} : List X → List X
  | [] => []
  | x :: xs => x :: zigzag xs.reverse
termination_by xs => xs.length

/-- The optional return site is the lowest site, if eligible for a slash. -/
def parts {X : Type*} (occupiedToRight : Bool) (xs : List X) : List X × List X :=
  if occupiedToRight && 2 ≤ xs.length then
    (zigzag xs.dropLast, xs.getLast?.toList)
  else (zigzag xs, [])

/-- Literal inverse cycle: forward sites, then the suffix cycle before it
closes, then the return site of the current column. -/
def spiral {X : Type*} : List (List X) → List X
  | [] => []
  | xs :: xss =>
    let rest := spiral xss
    let p := parts (!rest.isEmpty) xs
    p.1 ++ rest ++ p.2

/-- What the arrow entering a site must deliver, and what it carries on. -/
abbrev Arrow (α : Type*) := α × α

/-- Linear arrow equations with prescribed incoming and outgoing labels.
An arrow into a site puts the input of the preceding site in its output. -/
def Flows {α : Type*} : α → α → List (Arrow α) → Prop
  | a, b, [] => a = b
  | a, b, x :: xs => x.2 = a ∧ Flows x.1 b xs

def Cyclic {α : Type*} (xs : List (Arrow α)) : Prop :=
  xs = [] ∨ ∃ a, Flows a a xs

inductive Segment (α : Type*) where
  | empty
  | trace (entry exit : α) (ok : Bool)
  deriving DecidableEq

namespace Segment
variable {α : Type*} [DecidableEq α]
def join : Segment α → Segment α → Segment α
  | .empty, t => t
  | s, .empty => s
  | .trace a b p, .trace c d q => .trace a d (p && decide (b = c) && q)

def closed : Segment α → Bool
  | .empty => true
  | .trace a b p => p && decide (a = b)

def active : Segment α → Bool
  | .empty => false
  | .trace .. => true

def ofList : List (Arrow α) → Segment α
  | [] => .empty
  | x :: xs => (.trace x.2 x.1 true : Segment α).join (ofList xs)
end Segment

abbrev Board (α : Type*) := List (List α)

def project {α β : Type*} (f : α → β) (t : Board α) : Board β := t.map (List.map f)

structure Site (n k : ℕ) where
  input : Fin n
  color : Fin k
  output : Fin n
  deriving DecidableEq, Fintype
variable {n k : ℕ}
def mark (x : Site n k) : Fin n × Fin k := (x.input, x.color)

def arrow (x : Site n k) : Arrow (Fin n) := (x.input, x.output)

def visits {X K : Type*} [DecidableEq K] (color : X → K) (c : K) (t : Board X) : List X :=
  spiral (t.map fun col => col.filter (fun x => decide (color x = c)))

def arrows (c : Fin k) (t : Board (Site n k)) := (visits Site.color c t).map arrow

def visible (t : Board (Site n k)) := project Site.output t

/-- Strict comparisons of corresponding sites in adjacent columns. -/
def across (l r : List (Fin n)) : Bool := (l.zip r).all (fun p => decide (p.1 < p.2))

def standard : Board (Fin n) → Bool
  | [] => true
  | col :: rest =>
    decide (col.Pairwise (· < ·)) && (rest.head?.all (across col)) && standard rest

/-- Independent source predicate. Each part has its own named color, including
all singleton parts. The inverse-arrow list has the prescribed length. -/
def Valid (d : Fin k → ℕ) (t : Board (Site n k)) : Prop :=
  standard (visible t) = true ∧
  ∀ c, (arrows c t).length = d c ∧ Cyclic (arrows c t)

def localArrows (c : Fin k) (col : List (Site n k)) :=
  (col.filter (fun x => decide (x.color = c))).map arrow

/-- The interface to the left of a processed suffix. A segment saves just the
two open endpoint labels and the validity of its internal arrow equations. -/
structure Frame (n k : ℕ) where
  nearest : Option (List (Fin n))
  ordered : Bool
  size : Fin k → ℕ
  strand : Fin k → Segment (Fin n)
  deriving DecidableEq

def base (n k : ℕ) : Frame n k := ⟨none, true, fun _ => 0, fun _ => .empty⟩

def advance (col : List (Site n k)) (s : Frame n k) : Frame n k :=
  let out := col.map Site.output
  { nearest := some out
    ordered := decide (out.Pairwise (· < ·)) && s.nearest.all (across out) && s.ordered
    size := fun c => (localArrows c col).length + s.size c
    strand := fun c =>
      let tail := s.strand c
      let p := parts tail.active (localArrows c col)
      ((Segment.ofList p.1).join tail).join (Segment.ofList p.2) }

/-- Accept exactly the requested lengths, standardness, and closure at every color. -/
def accept (d : Fin k → ℕ) (s : Frame n k) : Bool :=
  s.ordered && decide (∀ c, s.size c = d c ∧ (s.strand c).closed = true)

/-- Independent finite witness space for the specification. -/
def tuples {X : Type*} [DecidableEq X] : List (Finset X) → Finset (List X)
  | [] => {[]}
  | s :: ss => s.biUnion (fun x => (tuples ss).image (List.cons x))

def atSite (k : ℕ) (i : Fin n) : Finset (Site n k) :=
  Finset.univ.filter fun x => x.input = i

def columns (k : ℕ) (q : List (Fin n)) : Finset (List (Site n k)) := tuples (q.map (atSite k))

def boards (k : ℕ) (q : Board (Fin n)) : Finset (Board (Site n k)) := tuples (q.map (columns k))

/-- Transfer of a terminal weight. Each step ranges only over the next
column; its interface is independent of all other processed columns. -/
def transfer {M : Type*} [AddCommMonoid M] (k : ℕ) :
    Board (Fin n) → (Frame n k → M) → M
  | [], w => w (base n k)
  | col :: q, w => transfer k q (fun s => ∑ a ∈ columns k col, w (advance a s))

/-- Colorings are color assignments only. The witnessing standard tableau
and auxiliary interface labels are absent from each member of this set. -/
noncomputable def colorings (d : Fin k → ℕ) (q : Board (Fin n)) :
    Finset (Board (Fin n × Fin k)) := by
  classical
  exact ((boards k q).filter (Valid d)).image (project mark)

abbrev Box {w : ℕ} (h : Fin w → ℕ) := (j : Fin w) × Fin (h j)

def ordinaryColumns {n w : ℕ} {h : Fin w → ℕ} (Q : Box h ≃ Fin n) : Board (Fin n) :=
  List.ofFn (fun j => List.ofFn (fun i => Q ⟨j,i⟩))

/-- Fill ordinary columns consecutively from the input labels. -/
def fillColumns {X : Type*} : List ℕ → List X → Board X
  | [], _ => []
  | h :: hs, xs => xs.take h :: fillColumns hs (xs.drop h)

def canonical (h : List ℕ) : Board (Fin h.sum) := fillColumns h (List.finRange h.sum)
end TableauColoring

namespace OMA.S_du_preez_count_cycle_colorings_admissible_tableau
open TableauColoring

theorem main :
    (∀ (w n k : ℕ) (h : Fin w → ℕ) (Q : Box h ≃ Fin n) (d : Fin k → ℕ),
      (colorings d ((ordinaryColumns Q).map List.reverse)).card =
      transfer k ((ordinaryColumns Q).map List.reverse) (fun s => if accept d s then 1 else 0)) ∧
    (∀ (k : ℕ) (h : List ℕ) (d : Fin k → ℕ),
      (colorings d ((canonical h).map List.reverse)).card =
      transfer k ((canonical h).map List.reverse) (fun s => if accept d s then 1 else 0)) := by
  sorry

end OMA.S_du_preez_count_cycle_colorings_admissible_tableau
