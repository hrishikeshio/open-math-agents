import Mathlib

/-! Gábor V. Nagy, Lattice path enumeration and related topics, thesis summary,
Conjecture 2.20 (2014). The walks begin at zero. In each period the forbidden
visits are specified by safeBlock below. Both displayed counts are retained.
Formalized by Hrishikesh Huilgolkar, with AI assistance. -/

namespace OMA.S_nagy_odd_period_zero_avoidance
open Finset
open scoped Classical

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Block (k : ℕ) := Word (2*k+1) × Word (2*k+1)

def step (v : Bool) : ℤ := if v then 1 else -1

def ending : (m : ℕ) → Word m → ℤ
  | 0, _ => 0
  | m+1, w => step (w 0) + ending m (fun j => w j.succ)

/-- All sites of this suffix, including its two endpoints, avoid the origin. -/
def staysOff : (m : ℕ) → ℤ → Word m → Prop
  | 0, a, _ => a ≠ 0
  | m+1, a, w => a ≠ 0 ∧ staysOff m (a+step (w 0)) (fun j => w j.succ)

/-- Each half has 2k+1 unit steps. Requiring the entire second half to avoid
zero checks exactly the forbidden even positions 2k+2, 2k+4, …, 4k+2,
since a walk starting at zero cannot be at zero at an odd time. -/
def safeBlock {k : ℕ} (base : ℤ) (b : Block k) : Prop :=
  staysOff (2*k+1) (base + ending (2*k+1) b.1) b.2

def Walk (k : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => Walk k n × Block k

def endpoint (k : ℕ) : (n : ℕ) → Walk k n → ℤ
  | 0, _ => 0
  | n+1, (w,b) => endpoint k n w + ending (2*k+1) b.1 + ending (2*k+1) b.2

noncomputable def alive (k : ℕ) : (n : ℕ) → Finset (Walk k n)
  | 0 => {()}
  | n+1 => ((alive k n) ×ˢ (univ : Finset (Block k))).filter
      (fun z => safeBlock (endpoint k n z.1) z.2)

/-- Walks whose first forbidden zero occurs in period n+1. -/
noncomputable def firstFailure (k n : ℕ) : Finset (Walk k (n+1)) :=
  ((alive k n) ×ˢ (univ : Finset (Block k))).filter
    (fun z => ¬ safeBlock (endpoint k n z.1) z.2)

abbrev FreeTail (k n : ℕ) := Word (2*k*n) × Word (2*k*n)


theorem main :
    ∀ k n : ℕ,
    let a := ((firstFailure 0 n) ×ˢ (univ : Finset (FreeTail k (n+1)))).card
    let b := ((alive 0 n) ×ˢ (univ : Finset (FreeTail k n))).card
    ((firstFailure k n).card = a ∧ a = 4^(2*k*(n+1))*(2*catalan n)) ∧
    ((alive k n).card = b ∧ b = 4^(2*k*n)*n.centralBinom) := by
  sorry

end OMA.S_nagy_odd_period_zero_avoidance
