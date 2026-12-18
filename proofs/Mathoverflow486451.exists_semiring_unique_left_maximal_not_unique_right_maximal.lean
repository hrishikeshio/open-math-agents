import FormalConjectures.Mathoverflow.«486451»

/-! Shorter proof of MO 486451 via direct maximal left ideal and inline right ideals. -/

namespace OMA

private abbrev MR := Option (ℕ × ℕ × ℕ)

private def mrAdd : MR → MR → MR
  | none, b => b
  | a, none => a
  | some (j, k, n), some (j', k', n') =>
      some (max j j', min (max j j' - j + k) (max j j' - j' + k'), n + n')

private def mrMul : MR → MR → MR
  | none, _ => none
  | _, none => none
  | some (j, k, n), some (j', k', n') => some (j' + (j - k'), k + (k' - j), n * n')

private lemma addA (a b c : MR) : mrAdd (mrAdd a b) c = mrAdd a (mrAdd b c) := by
  rcases a with _ | ⟨_,_,_⟩ <;> rcases b with _ | ⟨_,_,_⟩ <;> rcases c with _ | ⟨_,_,_⟩ <;> simp [mrAdd]; omega

private lemma addC (a b : MR) : mrAdd a b = mrAdd b a := by
  rcases a with _ | ⟨_,_,_⟩ <;> rcases b with _ | ⟨_,_,_⟩ <;> simp [mrAdd]; omega

private lemma mulA (a b c : MR) : mrMul (mrMul a b) c = mrMul a (mrMul b c) := by
  rcases a with _ | ⟨_,_,_⟩ <;> rcases b with _ | ⟨_,_,_⟩ <;> rcases c with _ | ⟨_,_,_⟩ <;> simp [mrMul, mul_assoc]; omega

private lemma lDist (a b c : MR) : mrMul a (mrAdd b c) = mrAdd (mrMul a b) (mrMul a c) := by
  rcases a with _ | ⟨_,_,_⟩ <;> rcases b with _ | ⟨_,_,_⟩ <;> rcases c with _ | ⟨_,_,_⟩ <;> simp [mrMul, mrAdd, mul_add]; omega

private lemma rDist (a b c : MR) : mrMul (mrAdd a b) c = mrAdd (mrMul a c) (mrMul b c) := by
  rcases a with _ | ⟨_,_,_⟩ <;> rcases b with _ | ⟨_,_,_⟩ <;> rcases c with _ | ⟨_,_,_⟩ <;> simp [mrMul, mrAdd, add_mul]; omega

private instance : Zero MR := ⟨none⟩
private instance : One MR := ⟨some (0, 0, 1)⟩
private instance : Add MR := ⟨mrAdd⟩
private instance : Mul MR := ⟨mrMul⟩

private instance : Semiring MR where
  add_assoc := addA
  zero_add := by rintro (_ | ⟨_,_,_⟩) <;> rfl
  add_zero := by rintro (_ | ⟨_,_,_⟩) <;> rfl
  add_comm := addC
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  left_distrib := lDist
  right_distrib := rDist
  zero_mul := by rintro (_ | ⟨_,_,_⟩) <;> rfl
  mul_zero := by rintro (_ | ⟨_,_,_⟩) <;> rfl
  mul_assoc := mulA
  one_mul := by rintro (_ | ⟨_,_,_⟩) <;> [rfl; (change mrMul (some (0, 0, 1)) _ = _; simp [mrMul])]
  mul_one := by rintro (_ | ⟨_,_,_⟩) <;> [rfl; (change mrMul _ (some (0, 0, 1)) = _; simp [mrMul])]

private def N : Ideal MR where
  carrier := {x | ∀ k, x ≠ some (0, k, 1)}
  zero_mem' _ h := by cases h
  add_mem' {a b} ha hb m h := by
    change mrAdd a b = some (0, m, 1) at h
    rcases a with _ | ⟨j, k, n⟩
    · exact hb m (by simpa [mrAdd] using h)
    rcases b with _ | ⟨j', k', n'⟩
    · exact ha m (by simpa [mrAdd] using h)
    simp only [mrAdd, Option.some.injEq, Prod.mk.injEq] at h
    rcases Nat.add_eq_one_iff.mp h.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb k' (by congr 2; omega)
    · exact ha k (by congr 2; omega)
  smul_mem' c {x} hx m h := by
    change mrMul c x = some (0, m, 1) at h
    rcases c with _ | ⟨a, b, r⟩ <;> rcases x with _ | ⟨j, k, n⟩ <;> simp only [mrMul] at h
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hn : n = 1 := Nat.eq_one_of_mul_eq_one_left h.2.2
      exact hx k (by simp [hn, show j = 0 by omega])

end OMA

open OMA in
theorem OMA.solution : type_of% @Mathoverflow486451.exists_semiring_unique_left_maximal_not_unique_right_maximal := by
  have hNtop : N ≠ ⊤ := fun h => (show (1 : MR) ∈ N from h ▸ Submodule.mem_top) 0 rfl
  have hle : ∀ I : Ideal MR, I ≠ ⊤ → I ≤ N := by
    intro I hI x hx k he
    subst he
    apply hI
    rw [Ideal.eq_top_iff_one]
    have hm : (some (k, 0, 1) : MR) * some (0, k, 1) = 1 := by
      change mrMul (some (k, 0, 1)) (some (0, k, 1)) = some (0, 0, 1)
      simp [mrMul]
    exact hm ▸ I.mul_mem_left _ hx
  refine ⟨MR, inferInstance, ⟨N, ⟨⟨hNtop, fun J hJ => by_contra fun hJt => hJ.not_ge (hle J hJt)⟩⟩,
    fun I hI => hI.eq_of_le hNtop (hle I hI.ne_top)⟩, ?_⟩
  let x : MRᵐᵒᵖ := MulOpposite.op (some (0, 1, 1))
  let y : MRᵐᵒᵖ := MulOpposite.op (some (0, 0, 0))
  have hsp : ∀ z : MRᵐᵒᵖ, (∀ r : MR, z.unop * r ≠ 1) → Ideal.span {z} ≠ ⊤ := fun z hz h => by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at h
    obtain ⟨s, hs⟩ := h
    exact hz s.unop (by simpa using congrArg MulOpposite.unop hs)
  obtain ⟨I, hI, hxI⟩ := Ideal.exists_le_maximal _ (hsp x (by
    rintro (_ | ⟨a, b, c⟩) h
    · cases h
    · change mrMul (some (0, 1, 1)) (some (a, b, c)) = some (0, 0, 1) at h
      simp [mrMul] at h))
  obtain ⟨J, hJ, hyJ⟩ := Ideal.exists_le_maximal _ (hsp y (by
    rintro (_ | ⟨a, b, c⟩) h
    · cases h
    · change mrMul (some (0, 0, 0)) (some (a, b, c)) = some (0, 0, 1) at h
      simp [mrMul] at h))
  refine ⟨I, J, hI, hJ, ?_⟩
  rintro rfl
  have hxy : x + y = 1 := rfl
  exact hI.ne_top ((Ideal.eq_top_iff_one _).2 (hxy ▸ I.add_mem (hxI (Ideal.subset_span rfl)) (hyJ (Ideal.subset_span rfl))))
