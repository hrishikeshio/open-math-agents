import OMAStatements.S_cellini_cyclic_descent_support_rotation
import Mathlib

/-! Hrishikesh Huilgolkar. See README.md for the question, sources and prior work. -/

/-! ## CycleCoordinates -/
section

/-! Orbit coordinates that order an arbitrary conjugacy class representative.
The height of a point is its forward distance to the selected point of its own cycle. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm
variable {α : Type*}

def mark (p : Perm α) (x : α) : α := (Quotient.mk (SameCycle.setoid p) x).out

theorem same_mark {p : Perm α} {x y : α} (h : p.SameCycle x y) : mark p x = mark p y :=
  congrArg Quotient.out (Quotient.sound (s:=SameCycle.setoid p) h)

theorem cycle_mark (p : Perm α) (x : α) : p.SameCycle x (mark p x) :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid p) x)).symm :
    (SameCycle.setoid p).r x (mark p x))

@[simp] theorem mark_apply (p : Perm α) (x : α) : mark p (p x)=mark p x :=
  same_mark (sameCycle_apply_left.mpr SameCycle.rfl)

@[simp] theorem mark_mark (p : Perm α) (x : α) : mark p (mark p x)=mark p x :=
  same_mark (cycle_mark p x).symm

variable [Fintype α] [LinearOrder α]

def distance (p : Perm α) (x : α) : ℕ := Nat.find (cycle_mark p x).exists_nat_pow_eq

theorem hit (p : Perm α) (x : α) : (p^distance p x) x = mark p x :=
  Nat.find_spec (cycle_mark p x).exists_nat_pow_eq

theorem distance_eq_zero {p : Perm α} {x : α} : distance p x=0 ↔ x=mark p x := by
  constructor
  · intro h; simpa only [h,pow_zero,one_apply] using hit p x
  · intro h
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' _ (show (p^0) x=mark p x by simpa using h)

theorem distance_step {p : Perm α} {x : α} (h : x≠mark p x) :
    distance p (p x)+1=distance p x := by
  have hd : distance p x≠0 := fun he => h (distance_eq_zero.mp he)
  have hs : (p^(distance p (p x)+1)) x=mark p x := by
    rw [pow_succ,mul_apply,hit,mark_apply]
  have hle : distance p x ≤ distance p (p x)+1 := Nat.find_min' _ hs
  have hb : (p^(distance p x-1)) (p x)=mark p (p x) := by
    rw [←mul_apply,←pow_succ,show distance p x-1+1=distance p x by omega,hit,mark_apply]
  have hle' : distance p (p x) ≤ distance p x-1 := Nat.find_min' _ hb
  omega

theorem mark_of_fixed {p : Perm α} {x : α} (h : p x=x) : x=mark p x := by
  rw [←hit p x]; exact (pow_apply_eq_self_of_apply_eq_self h _).symm

theorem recover_point {p : Perm α} {x y : α} (hm : mark p x=mark p y)
    (hd : distance p x=distance p y) : x=y := by
  apply (p^distance p x).injective
  conv_rhs => rw [hd,hit]
  rw [hit,hm]

private def priority (p : Perm α) (reverse : Bool) (x : α) : ℤ :=
  if reverse then -(distance p (p (mark p x)) : ℤ) else (distance p (p (mark p x)) : ℤ)

private def cycleKey (p : Perm α) (reverse : Bool) (x : α) : ℤ ×ₗ α :=
  toLex (priority p reverse x,mark p x)

def labelKey (p : Perm α) (reverse : Bool) (x : α) : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) :=
  toLex ((if p x=x then 0 else 1),toLex (-(distance p x : ℤ),cycleKey p reverse x))

private theorem cycleKey_apply (p : Perm α) (r : Bool) (x : α) :
    cycleKey p r (p x)=cycleKey p r x := by simp [cycleKey,priority]

theorem labelKey_injective (p : Perm α) (r : Bool) : Function.Injective (labelKey p r) := by
  intro x y he
  have h := congrArg (fun v : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) => (ofLex (ofLex (ofLex v).2).2).2) he
  have hd := congrArg (fun v : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) => (ofLex (ofLex v).2).1) he
  change mark p x=mark p y at h
  change -(distance p x : ℤ) = -(distance p y : ℤ) at hd
  exact recover_point h (by omega)

/-- The fixed points and the unmarked moving points form an increasing sequence
when labels are read in the new order. -/
theorem ordered_prefix {p : Perm α} {r : Bool} {x y : α}
    (hx : p x=x ∨ x≠mark p x) (hy : p y=y ∨ y≠mark p y)
    (h : labelKey p r x < labelKey p r y) : labelKey p r (p x) < labelKey p r (p y) := by
  by_cases hfx : p x=x <;> by_cases hfy : p y=y
  · simpa only [hfx,hfy] using h
  · have hfy' : p (p y)≠p y := fun he => hfy (p.injective he)
    simp [labelKey,hfx,hfy',Prod.Lex.toLex_lt_toLex]
  · simp [labelKey,hfx,hfy,Prod.Lex.toLex_lt_toLex] at h
  · have hfx' : p (p x)≠p x := fun he => hfx (p.injective he)
    have hfy' : p (p y)≠p y := fun he => hfy (p.injective he)
    have ha := distance_step (hx.resolve_left hfx)
    have hb := distance_step (hy.resolve_left hfy)
    simp [labelKey,hfx,hfy,hfx',hfy',Prod.Lex.toLex_lt_toLex,cycleKey_apply] at h ⊢
    rcases h with h | ⟨h,hkey⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,hkey⟩

theorem ordered_marks {p : Perm α} {x y : α} (hx : p x≠x) (hy : p y≠y)
    (hmx : x=mark p x) (hmy : y=mark p y) (h : labelKey p true x < labelKey p true y) :
    labelKey p true (p x) < labelKey p true (p y) := by
  have hx' : p (p x)≠p x := fun he => hx (p.injective he)
  have hy' : p (p y)≠p y := fun he => hy (p.injective he)
  have hd := distance_eq_zero.mpr hmx
  have he := distance_eq_zero.mpr hmy
  simp [labelKey,hx,hy,hd,he,Prod.Lex.toLex_lt_toLex] at h
  simp [labelKey,hx',hy',Prod.Lex.toLex_lt_toLex,cycleKey_apply]
  have h' := h
  simp [cycleKey,priority,←hmx,←hmy,Prod.Lex.toLex_lt_toLex] at h'
  rcases h' with hh|⟨hh,_⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,h⟩


def isMark (p : Perm α) (x : α) : Prop := p x≠x ∧ x=mark p x
noncomputable def marks (p : Perm α) : Finset α := by
  classical exact Finset.univ.filter (isMark p)
omit [LinearOrder α] in
@[simp] theorem mem_marks {p : Perm α} {x : α} : x∈marks p ↔ isMark p x := by
  classical simp [marks]

theorem card_marks (p : Perm α) : (marks p).card=p.cycleFactorsFinset.card := by
  classical
  let g : marks p → p.cycleFactorsFinset := fun x =>
    ⟨p.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (mem_marks.mp x.prop).1)⟩
  have hginj : Function.Injective g := by
    intro x y h
    have he : p.cycleOf x = p.cycleOf y := congrArg Subtype.val h
    have hx := mem_marks.mp x.prop
    have hy := mem_marks.mp y.prop
    have hs := (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx.1) (mem_support.mpr hy.1)).2 he
    exact Subtype.ext (hx.2.trans ((same_mark hs).trans hy.2.symm))
  have hgonto : Function.Surjective g := by
    intro c
    obtain ⟨w,hw⟩ := (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have he := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.prop w).2 hw
    have ht : p.cycleOf (mark p w)=c := (cycle_mark p w).cycleOf_eq.symm.trans he.symm
    have hmf : mark p w∈p.support := cycleOf_mem_cycleFactorsFinset_iff.mp (ht ▸ c.prop)
    refine ⟨⟨mark p w,mem_marks.mpr ⟨mem_support.mp hmf,(mark_mark _ _).symm⟩⟩,Subtype.ext ht⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective g ⟨hginj,hgonto⟩)

theorem before_mark (p : Perm α) (r : Bool) {x y : α} (hx : x∉marks p) (hy : y∈marks p) :
    labelKey p r x < labelKey p r y := by
  obtain ⟨hfy,hmy⟩ := mem_marks.mp hy
  have hdy := distance_eq_zero.mpr hmy
  by_cases hfx : p x=x
  · simp [labelKey,hfx,hfy,Prod.Lex.toLex_lt_toLex]
  · have hdx : distance p x≠0 := fun h => hx (mem_marks.mpr ⟨hfx,distance_eq_zero.mp h⟩)
    simp [labelKey,hfx,hfy,hdy,Prod.Lex.toLex_lt_toLex]
    omega

variable {n : ℕ}

private def keyRangeIso (p : Perm (Fin n)) (r : Bool) : Fin n ≃o Set.range (labelKey p r) :=
  monoEquivOfFin _ (by
    rw [Fintype.card_congr (Equiv.ofInjective _ (labelKey_injective p r)).symm,Fintype.card_fin])

def relabel (p : Perm (Fin n)) (r : Bool) : Perm (Fin n) :=
  (Equiv.ofInjective _ (labelKey_injective p r)).trans (keyRangeIso p r).symm.toEquiv

theorem relabel_lt (p : Perm (Fin n)) (r : Bool) {x y : Fin n} :
    relabel p r x < relabel p r y ↔ labelKey p r x < labelKey p r y :=
  (keyRangeIso p r).symm.lt_iff_lt

theorem relabel_position (p : Perm (Fin n)) (r : Bool) (x : Fin n) :
    (relabel p r x).val < n-p.cycleFactorsFinset.card ↔ x∉marks p := by
  classical
  let e := relabel p r
  let U := (marks p)ᶜ.map e.toEmbedding
  have hU (y : Fin n) : e y ∈ U ↔ y∉marks p := by simp [U]
  have hcard : U.card=n-p.cycleFactorsFinset.card := by simp only [U,Finset.card_map,Finset.card_compl,Fintype.card_fin,card_marks]
  have hcut (a b : Fin n) (ha : a∈U) (hb : b∉U) : a<b := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    apply (relabel_lt p r).2 (before_mark p r ((hU a).mp ha) _)
    by_contra h; exact hb ((hU b).2 h)
  change (e x).val < n-p.cycleFactorsFinset.card ↔ _
  rw [←hcard,←hU]
  by_cases hx : e x∈U
  · have hs : Finset.Iic (e x) ⊆ U := by
      intro y hy; by_contra hn; exact (hcut _ _ hx hn).not_ge (Finset.mem_Iic.mp hy)
    have h := Finset.card_le_card hs
    rw [Fin.card_Iic] at h
    exact ⟨fun _ => hx,fun _ => by omega⟩
  · have hs : U ⊆ Finset.Iio (e x) := fun a ha => Finset.mem_Iio.mpr (hcut a _ ha hx)
    have h := Finset.card_le_card hs
    rw [Fin.card_Iio] at h
    exact iff_of_false (by omega) hx

def canonical (p : Perm (Fin n)) (r : Bool) : Perm (Fin n) := (relabel p r).permCongr p
theorem canonical_conjugate (p : Perm (Fin n)) (r : Bool) : IsConj p (canonical p r) :=
  isConj_iff.mpr ⟨relabel p r,rfl⟩
@[simp] theorem canonical_apply (p : Perm (Fin n)) (r : Bool) (x : Fin n) :
    canonical p r (relabel p r x)=relabel p r (p x) := by simp [canonical]
theorem canonical_prefix (p : Perm (Fin n)) (r : Bool) :
    StrictMonoOn (canonical p r) {i : Fin n | i.val < n-p.cycleFactorsFinset.card} := by
  rintro a ha b hb hab
  obtain ⟨x,rfl⟩ := (relabel p r).surjective a
  obtain ⟨y,rfl⟩ := (relabel p r).surjective b
  rw [canonical_apply,canonical_apply,relabel_lt]
  have h {z : Fin n} (hz : z∉marks p) : p z=z ∨ z≠mark p z := by
    by_cases h : p z=z
    · exact Or.inl h
    · exact Or.inr (fun hh => hz (mem_marks.mpr ⟨h,hh⟩))
  exact ordered_prefix (h ((relabel_position p r _).1 ha)) (h ((relabel_position p r _).1 hb))
    ((relabel_lt p r).1 hab)

theorem canonical_suffix (p : Perm (Fin n)) :
    StrictMonoOn (canonical p true) {i : Fin n | n-p.cycleFactorsFinset.card ≤ i.val} := by
  rintro a ha b hb hab
  obtain ⟨x,rfl⟩ := (relabel p true).surjective a
  obtain ⟨y,rfl⟩ := (relabel p true).surjective b
  have h {z : Fin n} (h : n-p.cycleFactorsFinset.card≤(relabel p true z).val) : isMark p z := by
    apply mem_marks.mp
    by_contra hh
    exact h.not_gt ((relabel_position p true z).2 hh)
  rw [canonical_apply,canonical_apply,relabel_lt]
  exact ordered_marks (h ha).1 (h hb).1 (h ha).2 (h hb).2 ((relabel_lt p true).1 hab)


/-- Without a fixed point, the last image precedes the first image in the
canonical ordering that puts a longest cycle's mark last. -/
theorem canonical_seam {k : ℕ} (p : Perm (Fin (k+1))) (hf : ∀ x, p x≠x) :
    canonical p false (Fin.last k) < canonical p false 0 := by
  let e := relabel p false
  let a := e.symm 0
  let b := e.symm (Fin.last k)
  let c := p.symm a
  have ha : e a=0 := e.apply_symm_apply _
  have hb : e b=Fin.last k := e.apply_symm_apply _
  have hc : p c=a := p.apply_symm_apply _
  have hmin (x : Fin (k+1)) : ¬labelKey p false x < labelKey p false a := by
    intro h; have hh : e x<e a := (relabel_lt _ _).2 h
    rw [ha] at hh; exact (Fin.not_lt_zero _ hh)
  have hmax (x : Fin (k+1)) : ¬labelKey p false b < labelKey p false x := by
    intro h; have hh : e b<e x := (relabel_lt _ _).2 h
    rw [hb] at hh; exact (Fin.le_last _).not_gt hh
  have hlt {x y : Fin (k+1)} (hd : distance p y < distance p x) :
      labelKey p false x < labelKey p false y := by
    simp [labelKey,hf,Prod.Lex.toLex_lt_toLex]
    exact Or.inl hd
  have hcm : c=mark p c := by
    by_contra hn
    have hd := distance_step hn
    rw [hc] at hd
    exact hmin c (hlt (by omega))
  have hbm : b=mark p b := by
    by_contra hn
    exact hmax c (before_mark _ _ (fun h => hn (mem_marks.mp h).2) (mem_marks.mpr ⟨hf c,hcm⟩))
  have hab : distance p a ≤ distance p (p b) := by
    by_contra! hn
    apply hmax c
    have hb' := distance_eq_zero.mpr hbm
    have hc' := distance_eq_zero.mpr hcm
    simp [labelKey,hf,hb',hc',Prod.Lex.toLex_lt_toLex,cycleKey,priority,←hbm,←hcm]
    exact Or.inl (by simpa only [hc] using hn)
  have ham : a≠mark p a := by
    intro h
    have h' : p c=c := by calc
      p c = mark p (p c) := by simpa only [hc] using h
      _ = mark p c := mark_apply p c
      _ = c := hcm.symm
    exact hf c h'
  have hd := distance_step ham
  rw [←ha,←hb]
  change canonical p false (relabel p false b)<canonical p false (relabel p false a)
  rw [canonical_apply,canonical_apply,relabel_lt]
  exact hlt (by omega)

end CyclicDescents

end
end

/-! ## CyclicDescents -/
section

/-! Classical cyclic descent sets of a conjugacy class. Hrishikesh Huilgolkar.
The obstruction below uses the actual disjoint cycles of a permutation. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset
variable {α : Type*} [Fintype α] [LinearOrder α]

theorem omitted_in_cycle {p c : Perm α} (hc : c ∈ p.cycleFactorsFinset)
    {S : Finset α} (hS : StrictMonoOn p S) : ∃ x ∈ c.support, x ∉ S := by
  by_contra! h
  obtain ⟨hcycle,hcp⟩ := mem_cycleFactorsFinset_iff.mp hc
  let f : c.support → c.support := fun x => ⟨c x,apply_mem_support.mpr x.prop⟩
  have hf : StrictMono f := by
    intro x y hxy
    change c x < c y
    rw [hcp x x.prop,hcp y y.prop]
    exact hS (h _ x.prop) (h _ y.prop) hxy
  obtain ⟨x,hx⟩ := hcycle.nonempty_support
  have he := congrFun hf.eq_id (⟨x,hx⟩ : c.support)
  exact mem_support.mp hx (congrArg Subtype.val he)

private def missing {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (c : p.cycleFactorsFinset) : (Sᶜ : Finset α) :=
  ⟨(omitted_in_cycle c.prop hS).choose,mem_compl.mpr (omitted_in_cycle c.prop hS).choose_spec.2⟩

private theorem missing_mem {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (c : p.cycleFactorsFinset) : (missing hS c : α) ∈ (c : Perm α).support :=
  (omitted_in_cycle c.prop hS).choose_spec.1

private theorem missing_injective {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S) :
    Function.Injective (missing hS) := by
  intro c d he
  have h := congrArg Subtype.val he
  apply Subtype.ext
  exact ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.prop _).2 (missing_mem hS c)).trans
    (by rw [h]; exact ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff d d.prop _).2 (missing_mem hS d)).symm)

/-- An increasing sequence omits at least one position in every moving cycle. -/
theorem increasing_length_bound {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S) :
    S.card + p.cycleFactorsFinset.card ≤ Fintype.card α := by
  have h := Finset.card_le_card_of_injective (missing_injective hS)
  rw [card_compl] at h
  have h' := Finset.card_le_univ S
  omega

private theorem missing_onto {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) : Function.Surjective (missing hS) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨missing_injective hS,?_⟩).2
  simp only [Fintype.card_coe,card_compl]
  omega

theorem fixed_in_maximum {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {j : α} (hj : p j=j) : j∈S := by
  by_contra hn
  obtain ⟨c,hc⟩ := missing_onto hS he (⟨j,mem_compl.mpr hn⟩ : (Sᶜ : Finset α))
  have hh := missing_mem hS c
  have hj' : (missing hS c : α) = j := congrArg Subtype.val hc
  rw [hj'] at hh
  exact mem_support.mp hh (((mem_cycleFactorsFinset_iff.mp c.prop).2 j hh).trans hj)

theorem unique_missing_in_maximum {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {c : Perm α} (hc : c∈p.cycleFactorsFinset)
    {x y : α} (hx : x∈c.support) (hy : y∈c.support) (hx' : x∉S) (hy' : y∉S) : x=y := by
  have point {z : α} (hz : z∈c.support) (hz' : z∉S) : (missing hS ⟨c,hc⟩ : α) = z := by
    obtain ⟨d,hd⟩ := missing_onto hS he (⟨z,mem_compl.mpr hz'⟩ : (Sᶜ : Finset α))
    have hd' : (missing hS d : α) = z := congrArg Subtype.val hd
    have hz'' := missing_mem hS d
    rw [hd'] at hz''
    have heq : d = ⟨c,hc⟩ := Subtype.ext (((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ d.prop _).2 hz'').trans
      ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ hc _).2 hz).symm)
    simpa only [←heq] using hd'
  exact (point hx hx').symm.trans (point hy hy')

/-- Each transition out of a finite subset has a transition back into it. -/
private theorem return_crossing (c : Perm α) (T : Finset α) {x : α} (hx : x∈T) (hx' : c x∉T) :
    ∃ y ∉ T, c y∈T := by
  by_contra! h
  have ht (z : T) : c.symm z ∈ T := by
    by_contra hz
    exact h _ hz (by simp)
  let g : T → T := fun z => ⟨c.symm z, ht z⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (c.symm.injective (congrArg Subtype.val he))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hg (⟨x,hx⟩ : T)
  have hh : c.symm z = x := congrArg Subtype.val hz
  exact hx' (by rw [←hh,c.apply_symm_apply]; exact z.prop)

/-- A maximum increasing sequence containing a fixed point forces every image
to stay on the same side of that fixed point. -/
theorem fixed_point_separates {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {j : α} (hj : p j=j)
    (x : α) : p x < j ↔ x < j := by
  have hjS := fixed_in_maximum hS he hj
  let T : Finset α := univ.filter (· < j)
  have hT (u : α) : u ∈ T ↔ u < j := by simp [T]
  have forwards (u : α) (hu : u<j) : p u < j := by
    by_contra! hh
    have hmu : p u ≠ u := by intro h; rw [h] at hh; exact hu.not_ge hh
    let c := p.cycleOf u
    have hc : c ∈ p.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hmu)
    have hcu : c u=p u := cycleOf_apply_self p u
    obtain ⟨v,hv,hv'⟩ := return_crossing c T ((hT u).2 hu) (by rw [hcu,hT]; exact hh.not_gt)
    have hvj : j ≤ v := le_of_not_gt (fun h => hv ((hT v).2 h))
    have hcvj := (hT (c v)).1 hv'
    have huv : u∈c.support := mem_support.mpr (by rwa [hcu])
    have hvv : v∈c.support := mem_support.mpr (by intro h; rw [h] at hcvj; exact hvj.not_gt hcvj)
    have hpvc := (mem_cycleFactorsFinset_iff.mp hc).2 v hvv
    have hu' : u ∉ S := fun h => hh.not_gt (by simpa only [hj] using hS h hjS hu)
    have hv' : v ∉ S := by
      intro h
      have ha := hS.monotoneOn hjS h hvj
      rw [hj,←hpvc] at ha; exact hcvj.not_ge ha
    have heq := unique_missing_in_maximum hS he hc huv hvv hu' hv'
    exact hu.not_ge (heq ▸ hvj)
  refine ⟨?_,forwards x⟩
  intro hx
  by_contra hn
  obtain ⟨u,hu,hu'⟩ := return_crossing p.symm T ((hT _).2 hx) (by simpa [hT] using hn)
  have hless := forwards _ ((hT _).1 hu')
  exact hu ((hT _).2 (by simpa using hless))

end CyclicDescents

end
end

/-! ## CyclicClassification -/
section

/-! Rotation of Cellini's cyclic descent sets. The permutation class is the
actual conjugacy class in the symmetric group. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset

def next {k : ℕ} (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val+1 < k+1 then ⟨i.val+1,h⟩ else 0
@[simp] theorem next_last (k : ℕ) : next (Fin.last k)=0 := by simp [next]
theorem next_val {k : ℕ} {i : Fin (k+1)} (h : i.val < k) :
    (next i).val=i.val+1 := by simp [next,show i.val+1 < k+1 by omega]
theorem next_ne {k : ℕ} (hk : 0 < k) (i : Fin (k+1)) : next i≠i := by
  by_cases h : i.val < k
  · intro he; have := next_val h; rw [he] at this; omega
  · have he : i=Fin.last k := Fin.ext (by simp; omega)
    rw [he,next_last]; intro h'; have := congrArg Fin.val h'; simp at this; omega

def cdes {k : ℕ} (p : Perm (Fin (k+1))) : Finset (Fin (k+1)) :=
  univ.filter fun i => p (next i) < p i
@[simp] theorem mem_cdes {k : ℕ} (p : Perm (Fin (k+1))) (i : Fin (k+1)) :
    i∈cdes p ↔ p (next i) < p i := by simp [cdes]

/-- Shifting every descent of any representative one place clockwise produces
the descents of another representative of the same conjugacy class. -/
def rotationsClosed {k : ℕ} (p : Perm (Fin (k+1))) : Prop :=
  ∀ q, IsConj p q → ∃ t, IsConj p t ∧ ∀ i, next i∈cdes t ↔ i∈cdes q

theorem transfer {k : ℕ} (hk : 0 < k) {q t : Perm (Fin (k+1))}
    (hh : ∀ i, next i∈cdes t ↔ i∈cdes q) {i : Fin (k+1)} (hi : q i < q (next i)) :
    t (next i) < t (next (next i)) := by
  have hn : ¬t (next (next i)) < t (next i) := by
    intro he
    exact hi.not_gt ((mem_cdes _ _).mp ((hh _).mp ((mem_cdes _ _).mpr he)))
  exact lt_of_le_of_ne (le_of_not_gt hn) (fun h => next_ne hk _ (t.injective h.symm))

theorem interval_rise {k a b : ℕ} (p : Perm (Fin (k+1)))
    (hs : ∀ i : Fin (k+1), a ≤ i.val → i.val+1 < b → i.val < k → p i < p (next i))
    (x y : Fin (k+1)) (hxy : x.val < y.val) (ha : a ≤ x.val) (hb : y.val < b) :
    p x < p y := by
  let z : Fin (k+1) := ⟨y.val-1,by omega⟩
  have hzy : z.val+1=y.val := by dsimp [z]; omega
  have hzk : z.val < k := by omega
  have hz : next z=y := Fin.ext ((next_val hzk).trans hzy)
  have hstep := hs z (by omega) (by omega) hzk
  rw [hz] at hstep
  by_cases he : x=z
  · simpa only [he] using hstep
  · exact (interval_rise p hs x z (by have := Fin.val_ne_of_ne he; omega) ha (by omega)).trans hstep
termination_by y.val
decreasing_by omega

private theorem same_cycle_count {n : ℕ} {p t : Perm (Fin n)} (h : IsConj p t) :
    p.cycleFactorsFinset.card=t.cycleFactorsFinset.card := by
  have he := congrArg Multiset.card (isConj_iff_cycleType_eq.mp h)
  simpa only [Finset.card,cycleType_def,Multiset.card_map] using he

private theorem move_exists {k : ℕ} (p : Perm (Fin (k+1))) (hf : ∀ x, p x≠x) :
    0 < p.cycleFactorsFinset.card := Finset.card_pos.mpr ⟨_,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hf 0))⟩

/-- For every fixed-point-free cycle type, one rotation of the canonical
representative would force a longer increasing subsequence than its cycles allow. -/
theorem not_closed_without_fixed_points {k : ℕ} (hk : 0 < k) (p : Perm (Fin (k+1)))
    (hf : ∀ x, p x≠x) : ¬rotationsClosed p := by
  intro h
  let q := canonical p false
  obtain ⟨t,ht,hh⟩ := h q (canonical_conjugate _ _)
  let L := k+1-p.cycleFactorsFinset.card
  have hc := move_exists p hf
  have hcard : p.cycleFactorsFinset.card ≤ k+1 := by
    rw [←card_marks]; simpa using Finset.card_le_univ (marks p)
  have hL : L ≤ k := by dsimp [L]; omega
  let last : Fin (k+1) := ⟨L,by omega⟩
  have hstep (i : Fin (k+1)) (_ : 0 ≤ i.val) (his : i.val+1 < L+1) (hik : i.val < k) :
      t i < t (next i) := by
    by_cases hi : i=0
    · subst i
      simpa only [next_last] using transfer hk hh (i:=Fin.last k) (by simpa [q] using canonical_seam p hf)
    · let z : Fin (k+1) := ⟨i.val-1,by omega⟩
      have hip : i.val≠0 := fun he => hi (Fin.ext he)
      have hz : z.val+1=i.val := by dsimp [z]; omega
      have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
      have hu : q z < q (next z) := by
        rw [he]
        exact canonical_prefix p false (show z.val < L by omega) (show i.val < L by omega)
          (show z.val < i.val by omega)
      simpa only [he] using transfer hk hh hu
  have hinc : StrictMonoOn t (Finset.Iic last) := by
    intro x hx y hy hxy
    have hy' : y.val ≤ L := (Finset.mem_Iic.mp hy : y ≤ last)
    exact interval_rise t hstep x y hxy (Nat.zero_le _) (by omega)
  have hb := increasing_length_bound hinc
  rw [Fin.card_Iic,Fintype.card_fin,←same_cycle_count ht] at hb
  change L+1+p.cycleFactorsFinset.card ≤ k+1 at hb
  dsimp [L] at hb; omega


private theorem conj_fixed {n : ℕ} {p t : Perm (Fin n)} (h : IsConj p t) {w : Fin n}
    (hw : p w=w) : ∃ j, t j=j := by
  obtain ⟨e,rfl⟩ := isConj_iff.mp h
  exact ⟨e w,by simp [mul_apply,hw]⟩

/-- With at least two moving cycles, rotating the canonical representative
would require an ascent across a fixed point that separates every cycle. -/
theorem not_closed_with_fixed_point_and_two_cycles {k : ℕ} (hk : 0 < k)
    (p : Perm (Fin (k+1))) {w : Fin (k+1)} (hw : p w=w)
    (hcycles : 2 ≤ p.cycleFactorsFinset.card) : ¬rotationsClosed p := by
  intro H
  let q := canonical p true
  obtain ⟨t,ht,hh⟩ := H q (canonical_conjugate _ _)
  obtain ⟨j,hj⟩ := conj_fixed ht hw
  have hmw : w∉marks p := fun h => (mem_marks.mp h).1 hw
  have hproper : marks p ⊂ univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨w,mem_univ _,hmw⟩
  have hcard := Finset.card_lt_card hproper
  rw [card_marks,card_univ,Fintype.card_fin] at hcard
  let L := k+1-p.cycleFactorsFinset.card
  have hL : 1 ≤ L ∧ L < k := by dsimp [L]; omega
  let lo : Fin (k+1) := ⟨1,by omega⟩
  let hi : Fin (k+1) := ⟨L,by omega⟩
  let S := Finset.Icc lo hi
  have hcardS : S.card+t.cycleFactorsFinset.card=Fintype.card (Fin (k+1)) := by
    simp only [S,Fin.card_Icc,lo,hi,Fintype.card_fin,←same_cycle_count ht]; dsimp [L]; omega
  have hstep (i : Fin (k+1)) (hil : 1 ≤ i.val) (hih : i.val+1 < L+1) (hik : i.val < k) :
      t i<t (next i) := by
    let z : Fin (k+1) := ⟨i.val-1,by omega⟩
    have hz : z.val+1=i.val := by dsimp [z]; omega
    have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
    have hu : q z<q (next z) := by
      rw [he]
      exact canonical_prefix p true (show z.val < L by omega) (show i.val < L by omega)
        (show z.val < i.val by omega)
    simpa only [he] using transfer hk hh hu
  have hinc : StrictMonoOn t S := by
    intro x hx y hy hxy
    have ha : lo ≤ x := (Finset.mem_Icc.mp hx).1
    have hb : y ≤ hi := (Finset.mem_Icc.mp hy).2
    exact interval_rise (a:=1) (b:=L+1) t hstep x y hxy (show 1 ≤ x.val from ha)
      (by change y.val ≤ L at hb; omega)
  have hjS := fixed_in_maximum hinc hcardS hj
  obtain ⟨jlo,jhi⟩ := Finset.mem_Icc.mp hjS
  change 1 ≤ j.val at jlo
  change j.val ≤ L at jhi
  have hz : (0 : Fin (k+1)) < j := by change 0 < j.val; omega
  have hl : ¬Fin.last k < j := (Fin.le_last _).not_gt
  have h₁ := (fixed_point_separates hinc hcardS hj 0).2 hz
  have h₂ : ¬t (Fin.last k) < j := fun h => hl ((fixed_point_separates hinc hcardS hj _).1 h)
  let a : Fin (k+1) := ⟨k-1,by omega⟩
  have hav : a.val=k-1 := rfl
  have hal : next a=Fin.last k := Fin.ext (by rw [next_val (by omega),hav]; simp; omega)
  have hbefore : q a < q (next a) := by
    rw [hal]
    exact canonical_suffix p (show L ≤ a.val by omega) (show L ≤ k by omega)
      (show a.val < k by omega)
  have hseam := transfer hk hh hbefore
  rw [hal,next_last] at hseam
  exact h₂ (hseam.trans h₁)

theorem not_closed_two_cycles {k : ℕ} (hk : 0 < k) (p : Perm (Fin (k+1)))
    (hcycles : 2 ≤ p.cycleFactorsFinset.card) : ¬rotationsClosed p := by
  by_cases h : ∃ w, p w=w
  · obtain ⟨w,hw⟩ := h
    exact not_closed_with_fixed_point_and_two_cycles hk p hw hcycles
  · exact not_closed_without_fixed_points hk p (fun w hw => h ⟨w,hw⟩)


theorem identity_not_closed {k : ℕ} (hk : 0 < k) :
    ¬rotationsClosed (1 : Perm (Fin (k+1))) := by
  intro H
  obtain ⟨t,ht,hh⟩ := H 1 (IsConj.refl 1)
  obtain ⟨e,he⟩ := isConj_iff.mp ht
  have he' : t=1 := by simpa using he.symm
  rw [he'] at hh
  have hlast : Fin.last k ∈ cdes (1 : Perm (Fin (k+1))) := by
    rw [mem_cdes,next_last]; exact hk
  have hz := (hh (Fin.last k)).2 hlast
  rw [next_last,mem_cdes] at hz
  exact (Fin.not_lt_zero _ hz)

private theorem fixed_pair_conjugate {k : ℕ} {p t : Perm (Fin (k+1))} (ht : IsConj p t)
    {x y : Fin (k+1)} (hx : p x=x) (hy : p y=y) (hne : x≠y) :
    ∃ u v, t u=u ∧ t v=v ∧ u≠v := by
  obtain ⟨e,rfl⟩ := isConj_iff.mp ht
  exact ⟨e x,e y,by simp [mul_apply,hx],by simp [mul_apply,hy],e.injective.ne hne⟩

/-- The previously known single moving cycle case with at least two fixed points.
The rotated increasing tail cannot keep more than one position fixed. -/
theorem one_cycle_two_fixed {k : ℕ} (hk : 2 ≤ k) (p : Perm (Fin (k+1)))
    (hcount : p.cycleFactorsFinset.card=1) {x y : Fin (k+1)} (hx : p x=x) (hy : p y=y)
    (hne : x≠y) : ¬rotationsClosed p := by
  intro H
  let q := canonical p true
  obtain ⟨t,ht,h₁⟩ := H q (canonical_conjugate _ _)
  obtain ⟨u,hu,h₂⟩ := H t ht
  have hk' : 0 < k := by omega
  have step (i : Fin (k+1)) (hi : 2 ≤ i.val) : u i<u (next i) := by
    let a : Fin (k+1) := ⟨i.val-2,by omega⟩
    have hav : a.val+2=i.val := by dsimp [a]; omega
    have hak : a.val < k := by omega
    have hbv := next_val hak
    have hbk : (next a).val < k := by omega
    have he : next (next a)=i := Fin.ext ((next_val hbk).trans (by omega))
    have hh : q a < q (next a) := by
      apply canonical_prefix p true
      · change a.val < k+1-p.cycleFactorsFinset.card; omega
      · change (next a).val < k+1-p.cycleFactorsFinset.card; omega
      · change a.val < (next a).val; omega
    simpa only [he] using transfer hk' h₂ (transfer hk' h₁ hh)
  have hseam : u (Fin.last k) < u 0 := by simpa using step (Fin.last k) hk
  have only (z : Fin (k+1)) (hz : u z=z) : z.val=1 := by
    by_cases h0 : z=0
    · subst z; rw [hz] at hseam; exact (Fin.not_lt_zero _ hseam).elim
    by_contra hn
    have h1 : 2 ≤ z.val := by
      have hn0 : z.val ≠ 0 := fun he => h0 (Fin.ext he)
      omega
    let S := Finset.Ici z
    have hmon : MonotoneOn u S := by
      apply StrictMonoOn.monotoneOn
      intro a ha b hb hab
      have hza : z ≤ a := Finset.mem_Ici.mp ha
      exact interval_rise (a:=2) (b:=k+1) u (fun i hi _ _ => step i hi) a b hab
        (by change z.val ≤ a.val at hza; omega) b.isLt
    have hzS : z∈S := Finset.mem_Ici.mpr le_rfl
    have imageS (w : S) : u w∈S := Finset.mem_Ici.mpr (by
      rw [←hz]; exact hmon hzS w.prop (Finset.mem_Ici.mp w.prop))
    let f : S → S := fun w => ⟨u w,imageS w⟩
    have hsurj := Finite.surjective_of_injective
      (show Function.Injective f from fun a b he => Subtype.ext (u.injective (congrArg Subtype.val he)))
    have hlS : Fin.last k∈S := Finset.mem_Ici.mpr (Fin.le_last _)
    have hmem : u 0∈S := Finset.mem_Ici.mpr ((Finset.mem_Ici.mp (imageS ⟨_,hlS⟩)).trans hseam.le)
    obtain ⟨w,hw⟩ := hsurj ⟨u 0,hmem⟩
    have hw0 : (w:Fin (k+1))=0 := u.injective (congrArg Subtype.val hw)
    have hw' : z ≤ (w:Fin (k+1)) := Finset.mem_Ici.mp w.prop
    rw [hw0] at hw'; change z.val ≤ 0 at hw'; omega
  obtain ⟨a,b,ha,hb,hab⟩ := fixed_pair_conjugate hu hx hy hne
  exact hab (Fin.ext ((only _ ha).trans (only _ hb).symm))

end CyclicDescents

end
end

/-! ## LastCycle -/
section

/-! The single long cycle case follows Adin, Hegedüs and Roichman, Proposition 7.11. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset

private def rotateTail (a : ℕ) : Perm (Fin (a+4+1)) :=
  (finRotate (a+4)).extendDomain (finSuccAboveEquiv 0)
private theorem rotateTail_type (a : ℕ) : (rotateTail a).cycleType={a+4} := by
  rw [rotateTail,cycleType_extendDomain,(isCycle_finRotate_of_le (show 2 ≤ a+4 by omega)).cycleType,
    support_finRotate_of_le (by omega),card_univ,Fintype.card_fin]

private theorem rotateTail_val (a : ℕ) (i : Fin (a+4+1)) :
    (rotateTail a i).val=if i.val=0 then 0 else if i.val=a+4 then 1 else i.val+1 := by
  induction i using Fin.cases with
  | zero =>
    have h := Equiv.Perm.extendDomain_apply_not_subtype (finRotate (a+4)) (finSuccAboveEquiv 0)
      (show ¬(0 : Fin (a+4+1))≠0 by simp)
    simp [rotateTail,h]
  | succ j =>
    have he := Equiv.Perm.extendDomain_apply_image (finRotate (a+4)) (finSuccAboveEquiv 0) j
    have he' : rotateTail a j.succ = (finRotate (a+4) j).succ := by
      simpa [rotateTail,finSuccAboveEquiv_apply] using he
    rw [he']; simp only [Fin.val_succ]
    by_cases hh : j=Fin.last (a+3)
    · subst j; simp
    · have hn : j.val ≠ a+3 := fun h => hh (Fin.ext h)
      rw [coe_finRotate_of_ne_last hh]; simp [hn]

private def tailSwap (a : ℕ) : Perm (Fin (a+4+1)) :=
  swap ⟨a+2,by omega⟩ ⟨a+3,by omega⟩
private def tailWord (a : ℕ) : Perm (Fin (a+4+1)) :=
  (tailSwap a).permCongr (rotateTail a)
private theorem tailWord_type (a : ℕ) : (tailWord a).cycleType={a+4} := by
  have h : IsConj (rotateTail a) (tailWord a) := isConj_iff.mpr ⟨tailSwap a,rfl⟩
  exact (isConj_iff_cycleType_eq.mp h).symm.trans (rotateTail_type a)

private def swapNat (a i : ℕ) := if i=a+2 then a+3 else if i=a+3 then a+2 else i
private theorem swapVal (a : ℕ) (i : Fin (a+4+1)) : (tailSwap a i).val=swapNat a i.val := by
  simp only [tailSwap,swap_apply_def,Fin.ext_iff,swapNat]
  split_ifs <;> rfl

private def wordVal (a i : ℕ) : ℕ :=
  if i=0 then 0 else if i<a+1 then i+1 else if i=a+1 then a+3 else if i=a+2 then a+4
    else if i=a+3 then a+2 else 1
private theorem word_val (a : ℕ) (i : Fin (a+4+1)) : (tailWord a i).val=wordVal a i.val := by
  have his : (tailSwap a).symm i=tailSwap a i := by simp [tailSwap]
  change (tailSwap a (rotateTail a ((tailSwap a).symm i))).val=_
  rw [his,swapVal,rotateTail_val]
  generalize hsi : ((tailSwap a) i).val=s
  rw [swapVal] at hsi
  have hi := i.isLt
  generalize i.val=z at *
  simp only [swapNat,wordVal] at hsi ⊢
  split_ifs at * <;> first | contradiction | omega

private theorem tail_rises (a : ℕ) (i : Fin (a+4+1)) (hi : i.val<a+2) :
    tailWord a i < tailWord a (next i) := by
  change (tailWord a i).val < (tailWord a (next i)).val
  simp only [word_val,next_val (show i.val < a+4 by omega),wordVal]
  split_ifs <;> first | contradiction | omega

private theorem initial_criterion {k : ℕ} {T : Finset (Fin (k+1))}
    (h : ∀ x y, x ≤ y → y∈T → x∈T) (x : Fin (k+1)) : x∈T ↔ x.val<T.card := by
  by_cases hx : x∈T
  · have hs : Iic x ⊆ T := fun a ha => h a x (mem_Iic.mp ha) hx
    have hh := card_le_card hs
    rw [Fin.card_Iic] at hh
    exact iff_of_true hx (by omega)
  · have hs : T ⊆ Iio x := by
      intro y hy; apply mem_Iio.mpr; by_contra! hxy; exact hx (h x y hxy hy)
    have hh := card_le_card hs
    rw [Fin.card_Iio] at hh
    exact iff_of_false hx (by omega)

private theorem forbidden {a : ℕ} (t : Perm (Fin (a+4+1))) (hcycle : t.IsCycle)
    (ha : t ⟨1,by omega⟩ < t 0) (hb : t 0 < t (Fin.last (a+4)))
    (hc : t (Fin.last (a+4)) < t ⟨a+3,by omega⟩)
    (hinc : StrictMonoOn t {i : Fin (a+4+1) | 1 ≤ i.val ∧ i.val ≤ a+3}) : False := by
  let k := a+4
  let A := t 0
  have hA : (0 : Fin (a+4+1)) < A := (Fin.zero_le _).trans_lt ha
  have hB : A < Fin.last (a+4) := hb.trans_le (Fin.le_last _)
  have hm0 : t 0≠0 := hA.ne'
  have hml : t (Fin.last (a+4))≠Fin.last (a+4) := (hc.trans_le (Fin.le_last _)).ne
  let I := (Iio A).map t.symm.toEmbedding
  have memI (u : Fin (a+4+1)) : u∈I ↔ t u<A := by
    constructor
    · rintro hu; obtain ⟨v,hv,hvu⟩ := Finset.mem_map.mp hu
      change t.symm v=u at hvu
      rw [←hvu,t.apply_symm_apply]; exact mem_Iio.mp hv
    · intro hu; exact Finset.mem_map.mpr ⟨t u,mem_Iio.mpr hu,t.symm_apply_apply _⟩
  let T := insert 0 I
  have memT (u : Fin (a+4+1)) : u∈T ↔ u=0 ∨ t u<A := by simp only [T,mem_insert,memI]
  have hT : T.card=A.val+1 := by
    have hn : 0∉I := fun h => (lt_irrefl A) ((memI _).1 h)
    simp only [T,card_insert_of_notMem hn,I,card_map,Fin.card_Iio]
  have hdown (x y : Fin (a+4+1)) (hxy : x ≤ y) (hy : y∈T) : x∈T := by
    apply (memT _).2
    by_cases hx : x=0
    · exact Or.inl hx
    · right
      obtain he|he := (memT _).1 hy
      · exact (hx (le_antisymm (he ▸ hxy) (Fin.zero_le _))).elim
      · have hy' : y≠Fin.last (a+4) := fun h => hb.not_gt (h ▸ he)
        have h1 : 1 ≤ x.val := by have hn : x.val≠0 := fun hh => hx (Fin.ext hh); omega
        have h2 : y.val ≤ a+3 := by
          have hn : y.val≠a+4 := fun hh => hy' (Fin.ext hh)
          omega
        have xy : x.val ≤ y.val := hxy
        exact (hinc.monotoneOn (show 1 ≤ x.val ∧ x.val ≤ a+3 from ⟨h1,by omega⟩)
          (show 1 ≤ y.val ∧ y.val ≤ a+3 from ⟨by omega,h2⟩) hxy).trans_lt he
  have proper (x : Fin (a+4+1)) : x∈T ↔ x ≤ A := by
    rw [initial_criterion hdown,hT]; exact Nat.lt_succ_iff
  have stable (x : Fin (a+4+1)) (hx : x ≤ A) : t x ≤ A := by
    obtain he|he := (memT _).1 ((proper _).2 hx)
    · simpa only [he] using (le_refl A)
    · exact he.le
  obtain ⟨n,hn⟩ := hcycle.exists_pow_eq hm0 hml
  have stays (d : ℕ) : (t^d) 0 ≤ A := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ',mul_apply]; exact stable _ ih
  exact hB.not_ge (hn ▸ stays n)

theorem single_long_cycle_not_closed (a : ℕ) (p : Perm (Fin (a+4+1)))
    (hp : p.cycleType={a+4}) : ¬rotationsClosed p := by
  intro H
  let q := tailWord a
  obtain ⟨t,ht,hh⟩ := H q (isConj_iff_cycleType_eq.mpr (hp.trans (tailWord_type a).symm))
  have hc : t.IsCycle := card_cycleType_eq_one.mp (by rw [←isConj_iff_cycleType_eq.mp ht,hp]; simp)
  let A : Fin (a+4+1) := ⟨a+2,by omega⟩
  let B : Fin (a+4+1) := ⟨a+3,by omega⟩
  let C := Fin.last (a+4)
  have hab : next A=B := Fin.ext (next_val (by change a+2 < a+4; omega))
  have hbc : next B=C := Fin.ext (next_val (by change a+3 < a+4; omega))
  have hcz : next C = 0 := next_last _
  have hone : next (0:Fin (a+4+1)) = ⟨1,by omega⟩ := Fin.ext (next_val (by change 0 < a+4; omega))
  have hq (u v : Fin (a+4+1)) : q u<q v ↔ wordVal a u.val<wordVal a v.val := by
    change (tailWord a u).val < (tailWord a v).val ↔ _
    rw [word_val,word_val]
  have hfirst : t (next (next C)) < t (next C) := (mem_cdes _ _).mp ((hh C).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hcz]; simp [C,wordVal]))))
  have hsecond : t (next (next B)) < t (next B) := (mem_cdes _ _).mp ((hh B).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hbc]; simp [C,B,wordVal]))))
  have hthird : t (next (next A)) < t (next A) := (mem_cdes _ _).mp ((hh A).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hab]; simp [B,A,wordVal]))))
  rw [hcz,hone] at hfirst
  rw [hbc,hcz] at hsecond
  rw [hab,hbc] at hthird
  apply forbidden t hc hfirst hsecond hthird
  intro x hx y hy hxy
  apply interval_rise (a:=1) (b:=a+4) t _ x y hxy hx.1 (by have := hy.2; omega)
  intro i hi hj _
  let z : Fin (a+4+1) := ⟨i.val-1,by omega⟩
  have hz : z.val+1=i.val := by dsimp [z]; omega
  have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
  have hs := transfer (by omega : 0<a+4) hh (tail_rises a z (by omega))
  simpa only [he] using hs

end CyclicDescents

end
end

/-! ## Classification -/
section

/-! The two exceptional small classes and the full classification. -/
namespace CyclicDescents
open Equiv Equiv.Perm Finset

private def smallClosure (k : ℕ) : Prop :=
  ∀ q : Perm (Fin (k+1)), q.support.card=k →
    ∃ t : Perm (Fin (k+1)), t.support.card=k ∧
      ∀ i, t (next (next i)) < t (next i) ↔ q (next i) < q i

private instance (k : ℕ) : Decidable (smallClosure k) := by
  letI : Fintype (Perm (Fin (k+1))) := fintypePerm
  unfold smallClosure
  infer_instance

set_option maxRecDepth 10000 in
private theorem closure_two : smallClosure 2 := by decide +kernel

set_option maxRecDepth 16000 in
private theorem closure_three : smallClosure 3 := by decide +kernel

private theorem exceptional_closed {k : ℕ} (p : Perm (Fin (k+1)))
    (hk : k=2 ∨ k=3) (hp : p.cycleType={k}) : rotationsClosed p := by
  have hs : smallClosure k := hk.elim (fun h => h ▸ closure_two) (fun h => h ▸ closure_three)
  intro q hq
  have htype := (isConj_iff_cycleType_eq.mp hq).symm.trans hp
  have hcard : q.support.card=k := by rw [←sum_cycleType,htype,Multiset.sum_singleton]
  obtain ⟨t,ht,hr⟩ := hs q hcard
  have htc : t.cycleType={k} := by
    obtain rfl|rfl := hk
    · rw [(card_support_eq_two.mp ht).isCycle.cycleType,ht]
    · exact (card_support_eq_three_iff.mp ht).cycleType
  exact ⟨t,isConj_iff_cycleType_eq.mpr (hp.trans htc.symm),by simpa only [mem_cdes] using hr⟩

/-- Adin–Hegedüs–Roichman Conjecture 7.12, for symmetric groups on at least two points. -/
theorem rotation_classification {k : ℕ} (hk : 0<k) (p : Perm (Fin (k+1))) :
    rotationsClosed p ↔ (k=2 ∨ k=3) ∧ p.cycleType={k} := by
  constructor
  · intro H
    have hne : p≠1 := fun he => identity_not_closed hk (he ▸ H)
    have hpos := card_cycleType_pos.mpr hne
    have htwo : ¬ 2 ≤ p.cycleFactorsFinset.card := fun h => not_closed_two_cycles hk p h H
    have hsize : p.cycleType.card=p.cycleFactorsFinset.card := by
      simp only [Finset.card,cycleType_def,Multiset.card_map]
    have hone : p.cycleFactorsFinset.card=1 := by omega
    have hc : p.IsCycle := card_cycleType_eq_one.mp (hsize.trans hone)
    obtain ⟨w,hw⟩ : ∃ w, p w=w := by
      by_contra! hf
      exact not_closed_without_fixed_points hk p hf H
    have hsup := hc.two_le_card_support
    have hsub : p.support.card < k+1 := by
      have hproper : p.support ⊂ univ := ssubset_univ_iff.mpr (fun h =>
        (mem_support.mp (show w∈p.support from h ▸ mem_univ w)) hw)
      have h := card_lt_card hproper
      simpa only [card_univ,Fintype.card_fin] using h
    have huk : 2≤k := by omega
    have hu (y : Fin (k+1)) (hy : p y=y) : y=w := by
      by_contra h
      exact one_cycle_two_fixed huk p hone hy hw h H
    have hfc : Fintype.card (Function.fixedPoints p)=1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨w,hw⟩,fun y => Subtype.ext (hu y.val y.prop)⟩
    rw [card_fixedPoints,Fintype.card_fin,sum_cycleType] at hfc
    have he : p.support.card=k := by omega
    have ht : p.cycleType={k} := hc.cycleType.trans (by rw [he])
    refine ⟨?_,ht⟩
    by_contra! h
    obtain ⟨a,ha⟩ : ∃ a, k=a+4 := ⟨k-4,by omega⟩
    subst k
    exact single_long_cycle_not_closed a p ht H
  · rintro ⟨h,hp⟩
    exact exceptional_closed p h hp

end CyclicDescents

end

theorem OMA.solution : type_of% @OMA.S_cellini_cyclic_descent_support_rotation.main := by
  intro k hk p
  exact CyclicDescents.rotation_classification hk p
