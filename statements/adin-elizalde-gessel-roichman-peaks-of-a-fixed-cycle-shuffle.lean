import Mathlib

/-! Adin, Elizalde, Gessel and Roichman (§5, November 2026) ask for an
equal-cycle peak-number analogue of their two-copy theorem. This precise
peak-set version is due to Hrishikesh Huilgolkar. The cycles use increasing
standardization, and peaks use the ordinary one-line word.
https://arxiv.org/html/2611.15723v1#S5 -/

namespace OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle
namespace CycleShufflePeaks

open Equiv Finset
open scoped Classical

def peaks (t : Finset ℕ) := t.filter (fun i => 1 < i ∧ i - 1 ∉ t)

def cuts (n : ℕ) := Finset.Ico 1 n

def entry {n : ℕ} (π : Perm (Fin n)) (k : ℕ) : ℕ := if h : k < n then π ⟨k,h⟩ else 0

def descents {n : ℕ} (π : Perm (Fin n)) :=
  (cuts n).filter (fun i => entry π i < entry π (i-1))

def isShuffle {n : ℕ} (u : Perm (Fin (n+n))) : Prop :=
  StrictMono (fun i : Fin n => u.symm (i.castAdd n)) ∧
  StrictMono (fun i : Fin n => u.symm (i.natAdd n))

def twoBlocks {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n+n)) :=
  (finSumFinEquiv.symm.trans (σ.sumCongr σ)).trans finSumFinEquiv

noncomputable def ordinary {n : ℕ} (σ : Perm (Fin n)) : Finset (Perm (Fin (n+n))) :=
  (univ.filter isShuffle).image fun u => u.trans (twoBlocks σ)

noncomputable def byCycle {n : ℕ} (σ : Perm (Fin n)) : Finset (Perm (Fin (n+n))) :=
  (univ.filter isShuffle).image fun u => (u.trans (twoBlocks σ)).trans u.symm

def TransitiveCycle {n : ℕ} (σ : Perm (Fin n)) := ∀ i j, ∃ k : ℕ, (σ^k) i = j

end CycleShufflePeaks
open CycleShufflePeaks

/-- The ordinary shuffle contains twice as many permutations with each
prescribed interior peak set as the shuffle-by-cycle of the same two copies. -/
theorem main : ∀ {n : ℕ}, 0 < n → ∀ σ : Equiv.Perm (Fin n),
    TransitiveCycle σ → ∀ p : Finset ℕ,
    2 * ((byCycle σ).filter (fun π => peaks (descents π) = p)).card =
        ((ordinary σ).filter (fun π => peaks (descents π) = p)).card := by
  sorry

end OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle
