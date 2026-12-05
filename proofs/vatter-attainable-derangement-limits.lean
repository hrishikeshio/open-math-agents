import OMAStatements.S_vatter_attainable_derangement_limits
import Mathlib /-! Hrishikesh Huilgolkar, with AI assistance. Lean formalization of the
attainable-range follow-up of Vincent Vatter, printed p. 18. The double-ended
fork is due to Albert, Brignall and Vatter, arXiv:1212.3346, Section 2.
This proof counts actual permutations and recovers the limit of their
derangement proportions from the critical weights of their skew factors. -/

/-! Exact rational limits for classical permutation classes.
Hrishikesh Huilgolkar, following the explicit two-block construction
in derangement-proportions/rational-limits.md. -/

noncomputable section
namespace VatterRange

open Filter
open scoped Topology
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Classical permutation pattern containment on actual permutations. -/
def Contains {m n : ℕ} (σ : Perm m) (π : Perm n) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

def IsClass (C : (n : ℕ) → Set (Perm n)) : Prop :=
  ∀ {m n σ π}, π ∈ C n → Contains σ π → σ ∈ C m

def isDer {n : ℕ} (π : Perm n) := ∀ i, π i ≠ i

def proportion (C : (n : ℕ) → Set (Perm n)) (n : ℕ) : ℝ :=
  (Nat.card {π : Perm n // π ∈ C n ∧ isDer π} : ℝ) / Nat.card (C n)

private def blockVal (a b c i : ℕ) : ℕ :=
  if i < a then i else if i < a+b then i+c else i-b

def blockPerm (n a b : ℕ) (h : a+b ≤ n) : Perm n where
  toFun i := ⟨blockVal a b (n-a-b) i, by
    have := i.isLt
    simp only [blockVal]
    split_ifs <;> omega⟩
  invFun i := ⟨blockVal a (n-a-b) b i, by
    have := i.isLt
    simp only [blockVal]
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [blockVal]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [blockVal]
    split_ifs <;> omega

private theorem blockValEq (n a b) (h : a+b ≤ n) (i : Fin n) :
    ((blockPerm n a b h i) : ℕ) = blockVal a b (n-a-b) i := rfl

private theorem blockInv {n a b} (h : a+b ≤ n) {i j : Fin n} (hij : i<j) :
    blockPerm n a b h j < blockPerm n a b h i ↔
    a ≤ i.val ∧ i.val<a+b ∧ a+b ≤ j.val := by
  change blockVal a b (n-a-b) j < blockVal a b (n-a-b) i ↔ _
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  simp only [blockVal]
  split_ifs <;> omega

private theorem perm_eq_of_inv {n} {σ π : Perm n}
    (h : ∀ i j, i<j → (σ j<σ i ↔ π j<π i)) : σ=π := by
  have hlt : ∀ i j, σ i<σ j ↔ π i<π j := by
    intro i j
    rcases lt_trichotomy i j with ij | rfl | ji
    · have hs := σ.injective.ne ij.ne
      have hp := π.injective.ne ij.ne
      have := h i j ij
      grind
    · simp
    · exact h _ _ ji
  have mono : StrictMono (fun x => π (σ.symm x)) := by
    intro x y xy
    exact (hlt _ _).mp (by simpa using xy)
  have hid := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun hid (σ i)).symm

def small {m n} (f : Fin m ↪o Fin n) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => (f x).val < k)

theorem cut_spec {m n} (f : Fin m ↪o Fin n) (k) (i : Fin m) :
    i.val < (small f k).card ↔ (f i).val < k := by
  constructor
  · intro h
    by_contra hn
    have sub : small f k ⊆ Finset.Iio i := by
      intro j hj
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Iio.mpr (f.lt_iff_lt.mp (by change (f j).val < (f i).val; omega))
    have le := Finset.card_le_card sub
    simp at le
    omega
  · intro h
    have sub : Finset.Iic i ⊆ small f k := by
      intro j hj
      have hj' := f.monotone (Finset.mem_Iic.mp hj)
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and]
      change (f j).val  ≤  (f i).val at hj'
      omega
    have le := Finset.card_le_card sub
    simpa using le

theorem cut_bounds {m n} (f : Fin m ↪o Fin n) (a b) :
    (small f a).card  ≤  a ∧ (small f (a+b)).card  ≤  (small f a).card+b ∧
    (small f a).card  ≤  (small f (a+b)).card ∧ (small f (a+b)).card  ≤  m := by
  have sub : small f a ⊆ small f (a+b) := by
    intro i h
    simp [small] at h ⊢
    omega
  have h₁ : ((small f a).image (fun i => (f i).val)) ⊆ Finset.range a := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa [small] using hi
  have h₂ : (((small f (a+b)) \ (small f a)).image (fun i => (f i).val)) ⊆
      Finset.Ico a (a+b) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa [small, and_comm] using hi
  have inj : Function.Injective (fun i : Fin m => (f i).val) := Fin.val_injective.comp f.injective
  have e₁ := Finset.card_le_card h₁
  have e₂ := Finset.card_le_card h₂
  simp only [Finset.card_image_of_injective _ inj, Finset.card_range] at e₁
  simp only [Finset.card_image_of_injective _ inj, Nat.card_Ico, Finset.card_sdiff_of_subset sub] at e₂
  have e₃ := Finset.card_le_card sub
  have e₄ := Finset.card_le_univ (small f (a+b))
  simp only [Fintype.card_fin] at e₄
  omega

private theorem blockRestrict {m n a b} (h : a+b ≤ n) {σ : Perm m}
    (hh : Contains σ (blockPerm n a b h)) :
    ∃ u v, u ≤ a ∧ v ≤ b ∧ ∃ h' : u+v ≤ m, σ=blockPerm m u v h' := by
  obtain ⟨f,hf⟩ := hh
  obtain ⟨ha,hb,hle,hm⟩ := cut_bounds f a b
  let u := (small f a).card
  let t := (small f (a+b)).card
  have hut : u ≤ t := hle
  have ht : u+(t-u)=t := by omega
  refine ⟨u,t-u,ha,by dsimp [t,u]; omega,by omega, ?_⟩
  apply perm_eq_of_inv
  intro i j hij
  rw [hf, blockInv h (f.strictMono hij), blockInv _ hij, ht]
  have hi := cut_spec f a i
  have hi' := cut_spec f (a+b) i
  have hj := cut_spec f (a+b) j
  dsimp [u,t]
  omega

private theorem sub_id {m n} {σ : Perm m} (h : Contains σ (Equiv.refl (Fin n))) :
    σ=Equiv.refl _ := by
  obtain ⟨f,hf⟩ := h
  apply perm_eq_of_inv
  intro i j _hij
  simpa using hf j i

private theorem block_id {n a b} (h : a+b ≤ n) (hz : b=0 ∨ a+b=n) :
    blockPerm n a b h=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change blockVal a b (n-a-b) i=i.val
  have := i.isLt
  rcases hz with rfl | he <;> simp only [blockVal] <;> split_ifs <;> omega

/-- Keep the identity and two adjacent decreasingly ordered increasing blocks,
with an optional fixed prefix. -/
def family (p h n : ℕ) : Set (Perm n) :=
  {π | π=Equiv.refl _ ∨ ∃ a b, 0<b ∧ ((a=0 ∧ b ≤ p) ∨ (a ≤ h ∧ b=1)) ∧
      ∃ hh : a+b<n, π=blockPerm n a b hh.le}

theorem family_closed (p h : ℕ) : IsClass (family p h) := by
  rintro m n σ π hπ hc
  rcases hπ with rfl | ⟨a,b,hb,hab,hh,rfl⟩
  · exact Or.inl (sub_id hc)
  obtain ⟨u,v,hu,hv,hm,rfl⟩ := blockRestrict hh.le hc
  by_cases h₀ : v=0 ∨ u+v=m
  · exact Or.inl (block_id hm h₀)
  right
  refine ⟨u,v,by omega,?_,by omega,rfl⟩
  rcases hab with ⟨rfl,hp⟩ | ⟨hah,rfl⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem fixed_iff {n a b} (h : a+b<n) (hb : 0<b) (i : Fin n) :
    blockPerm n a b h.le i=i ↔ i.val<a := by
  rw [Fin.ext_iff,blockValEq]
  simp only [blockVal]
  split_ifs <;> omega

private theorem neq_id {n a b} (h : a+b<n) (hb : 0<b) :
    blockPerm n a b h.le≠Equiv.refl _ := by
  intro he
  let i : Fin n := ⟨a,by omega⟩
  have hh : blockPerm n a b h.le i=i := congrArg (fun π : Perm n => π i) he
  exact (lt_irrefl a) ((fixed_iff h hb i).mp hh)

private theorem block_inj {n a b c d} (h : a+b<n) (hb : 0<b)
    (h' : c+d<n) (hd : 0<d) (he : blockPerm n a b h.le=blockPerm n c d h'.le) :
    a=c ∧ b=d := by
  have fixed : ∀ i : Fin n, i.val<a ↔ i.val<c := by
    intro i
    rw [←fixed_iff h hb, he, fixed_iff h' hd]
  have h₁ := fixed ⟨a,by omega⟩
  have h₂ := fixed ⟨c,by omega⟩
  dsimp at h₁ h₂
  let j : Fin n := ⟨n-1,by omega⟩
  have hj := congrArg (fun π : Perm n => (π j).val) he
  change blockVal a b (n-a-b) (n-1)=blockVal c d (n-c-d) (n-1) at hj
  simp only [blockVal] at hj
  split_ifs at hj <;> omega

abbrev Index (p h : ℕ) := Option (Fin p ⊕ Fin h)

private def entry (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) : Index p h → Perm n
  | none => Equiv.refl _
  | some (.inl j) => blockPerm n 0 (j.val+1) (by have := j.isLt; omega)
  | some (.inr j) => blockPerm n (j.val+1) 1 (by have := j.isLt; omega)

private theorem entry_inj (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) : Function.Injective (entry p h n hn) := by
  intro i j he
  obtain _ | (i | i) := i <;> obtain _ | (j | j) := j
  all_goals simp only [entry] at he
  · rfl
  all_goals try first
    | exact ((neq_id (by omega) (by omega)) he.symm).elim
    | exact ((neq_id (by omega) (by omega)) he).elim
  all_goals have hh := block_inj (by omega) (by omega) (by omega) (by omega) he
  all_goals congr 3
  all_goals omega

private theorem entry_mem (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) (i : Index p h) :
    entry p h n hn i ∈ family p h n := by
  obtain _ | (j | j) := i
  · exact Or.inl rfl
  · exact Or.inr ⟨0,j.val+1,by omega,Or.inl ⟨rfl,by omega⟩,by omega,rfl⟩
  · exact Or.inr ⟨j.val+1,1,by omega,Or.inr ⟨by omega,rfl⟩,by omega,rfl⟩

private theorem entry_surj (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) (hp : 0<p) (π : Perm n)
    (hπ : π ∈ family p h n) : ∃ i, entry p h n hn i=π := by
  rcases hπ with rfl | ⟨a,b,hb,hab,hh,rfl⟩
  · exact ⟨none,rfl⟩
  by_cases ha : a=0
  · subst a
    have hb' : b ≤ p := by rcases hab with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    refine ⟨some (.inl ⟨b-1,by omega⟩),?_⟩
    simp [entry, Nat.sub_add_cancel (show 1 ≤ b by omega)]
  · have hab' : a ≤ h ∧ b=1 := hab.resolve_left (by simp [ha])
    obtain ⟨_,rfl⟩ := hab'
    refine ⟨some (.inr ⟨a-1,by omega⟩),?_⟩
    simp [entry, Nat.sub_add_cancel (show 1 ≤ a by omega)]

theorem family_card {p h n : ℕ} (hp : 0<p) (hn : p+1 ≤ n ∧ h+2 ≤ n) :
    Nat.card (family p h n)=p+h+1 := by
  let E : Index p h → family p h n := fun i => ⟨entry p h n hn i,entry_mem _ _ _ hn i⟩
  have hi : Function.Injective E := fun i j hij =>
    entry_inj p h n hn (congrArg Subtype.val hij)
  have hs : Function.Surjective E := by
    intro π
    obtain ⟨i,hi⟩ := entry_surj p h n hn hp π π.property
    exact ⟨i,Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨hi,hs⟩)]
  simp [Index, Nat.card_eq_fintype_card]

theorem family_der_card {p h n : ℕ} (hp : 0<p) (hn : p+1 ≤ n ∧ h+2 ≤ n) :
    Nat.card {π : Perm n // π ∈ family p h n ∧ isDer π}=p := by
  let E : Fin p → {π : Perm n // π ∈ family p h n ∧ isDer π} := fun i =>
    ⟨entry p h n hn (some (.inl i)),entry_mem _ _ _ hn _,by
      intro j hj
      have hh : 0+(i.val+1)<n := by omega
      exact (Nat.not_lt_zero j.val) ((fixed_iff hh (by omega) j).mp hj)⟩
  have hi : Function.Injective E := by
    intro i j hij
    have he := @entry_inj p h n hn (some (.inl i)) (some (.inl j)) (congrArg Subtype.val hij)
    simpa using he
  have hs : Function.Surjective E := by
    intro π
    obtain ⟨ix,hix⟩ := entry_surj p h n hn hp π π.property.1
    have hder := π.property.2
    rw [←hix] at hder
    obtain _ | (i | i) := ix
    · exact (hder ⟨0,by omega⟩ rfl).elim
    · exact ⟨i,Subtype.ext hix⟩
    · let j : Fin n := ⟨0,by omega⟩
      have hh : i.val+1+1<n := by omega
      exact (hder j ((fixed_iff hh (by decide) j).mpr (by dsimp [j]; omega))).elim
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨hi,hs⟩)]
  simp

/-- Every proper rational probability has a downward-closed witness whose
number of permutations and number of derangements are eventually exactly q and p. -/
theorem rational_attainment {p q : ℕ} (hp : 0<p) (hq : p<q) :
    ∃ C, IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      (∀ᶠ n in atTop, Nat.card (C n)=q ∧ Nat.card {π : Perm n // π ∈ C n ∧ isDer π}=p) ∧
      Tendsto (proportion C) atTop (𝓝 ((p:ℝ)/q)) := by
  let h := q-p-1
  have hsum : p+h+1=q := by dsimp [h]; omega
  have hev : ∀ᶠ n in atTop, Nat.card (family p h n)=q ∧
      Nat.card {π : Perm n // π ∈ family p h n ∧ isDer π}=p := by
    filter_upwards [eventually_ge_atTop (p+h+2)] with n hn
    exact ⟨(family_card hp (by constructor <;> omega)).trans hsum,family_der_card hp (by constructor <;> omega)⟩
  refine ⟨family p h,family_closed _ _,fun n => ⟨Equiv.refl _,Or.inl rfl⟩,hev,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  simp [proportion,hn.1,hn.2]

def rotations (n : ℕ) : Set (Perm n) := {π | ∃ p, π ∈ family p 0 n}

theorem rotations_closed : IsClass rotations := by
  rintro m n σ π ⟨p,hπ⟩ hc
  exact ⟨p,family_closed p 0 hπ hc⟩

private theorem rotations_eq (n : ℕ) : rotations n = family (n-1) 0 n := by
  ext π
  constructor
  · rintro ⟨p,hπ⟩
    rcases hπ with hid | ⟨a,b,hb,hab,hh,rfl⟩
    · exact Or.inl hid
    · have ha : a=0 := by rcases hab with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      exact Or.inr ⟨a,b,hb,Or.inl ⟨ha,by omega⟩,hh,rfl⟩
  · exact fun h => ⟨n-1,h⟩

theorem rotations_counts (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (rotations n)=n ∧ Nat.card {π : Perm n // π ∈ rotations n ∧ isDer π}=n-1 := by
  rw [rotations_eq]
  have hp : 0<n-1 := by omega
  have he : n-1+1 ≤ n ∧ 0+2 ≤ n := by omega
  exact ⟨(family_card hp he).trans (by omega),family_der_card hp he⟩

theorem limit_one : Tendsto (proportion rotations) atTop (𝓝 1) := by
  have h' : Tendsto (fun n : ℕ => (1:ℝ)-1/(n:ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hu,hv⟩ := rotations_counts n hn
  rw [proportion,hu,hv,Nat.cast_sub (show 1≤n by omega)]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  push_cast
  field_simp

def identities (n : ℕ) : Set (Perm n) := {Equiv.refl _}

theorem identities_closed : IsClass identities := by
  rintro m n σ π h hc
  obtain rfl : π=Equiv.refl (Fin n) := h
  exact sub_id hc

theorem limit_zero : Tendsto (proportion identities) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : IsEmpty {π : Perm n // π ∈ identities n ∧ isDer π} := ⟨fun π => by
    have he : π.1=Equiv.refl _ := π.2.1
    exact π.2.2 ⟨0,by omega⟩ (by rw [he]; rfl)⟩
  simp [proportion]

end VatterRange
end

/-! Numerical transfer used by the construction of permutation classes for
Vatter's question. The digit lemma gives all real weights, including both
endpoints, for any overlapping geometric alphabet. -/

noncomputable section
namespace VatterWeight

open Filter
open scoped Topology BigOperators

private def digit (M : ℕ) (x : ℝ) : ℕ := min M ⌊x⌋₊

private theorem step {M : ℕ} {z x : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (hx : 0 ≤ x ∧ x ≤ (M:ℝ)/(1-z)) :
    0 ≤ (x-digit M x)/z ∧ (x-digit M x)/z ≤ (M:ℝ)/(1-z) := by
  have hfloor := Nat.floor_le hx.1
  have hM : (digit M x:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast min_le_right M ⌊x⌋₊
  refine ⟨div_nonneg (by linarith) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  by_cases h : M ≤ ⌊x⌋₊
  · rw [digit,min_eq_left h]
    have he : (M:ℝ)/(1-z) - M = ((M:ℝ)/(1-z))*z := by
      field_simp [sub_ne_zero.mpr hz'.ne']
      ring
    linarith [hx.2]
  · rw [digit,min_eq_right (by omega)]
    have hh := Nat.lt_floor_add_one x
    linarith

/-- All values in the closed digit interval occur as convergent noninteger-base expansions. -/
theorem geometric_digits {M : ℕ} {z x : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (hx : x ∈ Set.Icc 0 ((M:ℝ)/(1-z))) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ M) ∧ HasSum (fun n => (d n:ℝ)*z^n) x := by
  let r : ℕ → ℝ := Nat.rec x (fun _ y => (y-digit M y)/z)
  have hrec (n : ℕ) : r (n+1)=(r n-digit M (r n))/z := rfl
  have hr (n : ℕ) : 0 ≤ r n ∧ r n ≤ (M:ℝ)/(1-z) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact step hz hz' hover ih
  refine ⟨fun n => digit M (r n),fun _ => min_le_left _ _,?_⟩
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, (digit M (r i):ℝ)*z^i) = x-z^n*r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,hrec]
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => z^n*r n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (pow_nonneg hz.le n) (hr n).1)
      (fun n => mul_le_mul_of_nonneg_left (hr n).2 (pow_nonneg hz.le n))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz').mul_const ((M:ℝ)/(1-z))
  have hs : Summable (fun i => (digit M (r i):ℝ)*z^i) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_geometric_of_lt_one hz.le hz').mul_left (M:ℝ))
    intro i
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le i)
    exact_mod_cast (min_le_left M ⌊r i⌋₊)
  have ht := (tendsto_const_nhds (x:=x)).sub hlim
  rw [sub_zero] at ht
  have ht' : Tendsto (fun n => ∑ i ∈ Finset.range n, (digit M (r i):ℝ)*z^i) atTop (𝓝 x) := by
    simpa only [hsum] using ht
  exact hs.hasSum_iff_tendsto_nat.mpr ht'

/-- Summing the limiting contributions of fixed left-component sizes is
justified by a single summable majorant, even when short decompositions
have collisions. The two sequences can be total counts and derangement
counts divided by the same exponential factor. -/
theorem transfer {a good : ℕ → ℝ} {total moving : ℕ → ℕ → ℝ} {bound : ℕ → ℝ}
    (hs : Summable bound)
    (ht : ∀ k, Tendsto (fun n => total n k) atTop (𝓝 (a k)))
    (hm : ∀ k, Tendsto (fun n => moving n k) atTop (𝓝 (good k)))
    (bt : ∀ᶠ n in atTop, ∀ k, ‖total n k‖ ≤ bound k)
    (bm : ∀ᶠ n in atTop, ∀ k, ‖moving n k‖ ≤ bound k)
    (hpos : (∑' k, a k) ≠ 0) :
    Tendsto (fun n => (∑' k, moving n k)/(∑' k, total n k)) atTop
      (𝓝 ((∑' k, good k)/(∑' k, a k))) :=
  (tendsto_tsum_of_dominated_convergence hs hm bm).div
    (tendsto_tsum_of_dominated_convergence hs ht bt) hpos

/-- A tunable set of left components exhausts all weights above the initial
baseline if finitely many arbitrary components fill the gaps between
successive cutoffs, and the remaining geometric digits overlap. -/
theorem tune {M : ℕ} {z : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (B : ℕ → ℝ) (supply : ℕ → ℕ)
    (next : ∀ n, B (n+1) = B n+(supply n:ℝ)*z^n)
    (unbounded : Tendsto B atTop atTop) {x : ℝ} (hx : B 0 ≤ x) :
    ∃ n k : ℕ, k ≤ supply n ∧ ∃ d : ℕ → ℕ, (∀ i, d i ≤ M) ∧
      x = B n + (k:ℝ)*z^n + ∑' i, (d i:ℝ)*z^(n+1+i) := by
  have hex : ∃ n : ℕ, x<B n := ((unbounded.eventually_gt_atTop x).exists)
  have hn : 0<Nat.find hex := by
    by_contra! he
    have heq : Nat.find hex=0 := by omega
    have h := Nat.find_spec hex
    rw [heq] at h
    linarith
  let n := Nat.find hex-1
  have hn1 : n+1=Nat.find hex := by dsimp [n]; omega
  have hlo : B n ≤ x := le_of_not_gt (Nat.find_min hex (show n<Nat.find hex by omega))
  have hhi : x < B (n+1) := hn1 ▸ Nat.find_spec hex
  let y := (x-B n)/z^n
  have zp : 0<z^n := pow_pos hz _
  have yn : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) zp.le
  have yu : y < supply n := by
    rw [next] at hhi
    exact (div_lt_iff₀ zp).mpr (by linarith)
  let k := ⌊y⌋₊
  have hk : (k:ℝ) ≤ y := Nat.floor_le yn
  have hk' : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : (y-k)/z ∈ Set.Icc 0 ((M:ℝ)/(1-z)) := by
    refine ⟨div_nonneg (by linarith) hz.le, (div_le_iff₀ hz).mpr ?_⟩
    linarith
  obtain ⟨d,hd,hs⟩ := geometric_digits hz hz' hover hM
  refine ⟨n,k,?_,d,hd,?_⟩
  · exact_mod_cast (show (k:ℝ) ≤ supply n by linarith)
  · have hpow : (∑' i, (d i:ℝ)*z^(n+1+i)) = (∑' i, (d i:ℝ)*z^i)*z^(n+1) := by
      rw [← tsum_mul_right]
      congr 1
      funext i
      rw [pow_add]
      ring
    rw [hpow,hs.tsum_eq,pow_succ]
    dsimp [y]
    field_simp
    ring

end VatterWeight
end

/-! Real asymptotics of bounded direct-sum alphabets. A convex recurrence
with strictly positive coefficients contracts the range of every window. -/

noncomputable section
namespace VatterRenewal

open Filter
open scoped Topology BigOperators

private theorem window_propagates {M : ℕ} (_hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    (n : ℕ) (L U : ℝ) (initial : ∀ i<M, u (n+i) ∈ Set.Icc L U) :
    ∀ j, u (n+j) ∈ Set.Icc L U := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j<M
    · exact initial j hj
    have eq : n+j=(n+(j-M))+M := by omega
    rw [eq,rec]
    have prev (i : Fin M) : u ((n+(j-M))+i.val) ∈ Set.Icc L U := by
      rw [Nat.add_assoc]
      exact ih _ (by have := i.isLt; omega)
    constructor
    · calc L = ∑ i, w i*L := by rw [←Finset.sum_mul,hs,one_mul]
           _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (prev i).1 (hw i))
    · calc _ ≤ ∑ i, w i*U := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (prev i).2 (hw i))
           _ = U := by rw [←Finset.sum_mul,hs,one_mul]

private theorem shrink_window {M : ℕ} (hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    {p : ℝ} (hp : 0≤p) (hw : ∀ i, p≤w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    (n : ℕ) (L U : ℝ) (hold : ∀ j, u (n+j) ∈ Set.Icc L U) :
    ∃ A B : ℝ, B-A=(1-p)*(U-L) ∧ ∀ j, u (n+M+j) ∈ Set.Icc A B := by
  let x := u (n+(M-1))
  refine ⟨L+p*(x-L),U-p*(U-x),by ring,?_⟩
  apply window_propagates hM u w (fun i => hp.trans (hw i)) hs rec
  intro j hj
  let k : Fin M := ⟨M-1-j,by omega⟩
  have hk : n+j+k.val=n+(M-1) := by dsimp [k]; omega
  have hd (i : Fin M) := hold (j+i.val)
  simp only [←Nat.add_assoc] at hd
  have hlow : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0≤w i*(u (n+j+i.val)-L) := by
    intro i _
    exact mul_nonneg (hp.trans (hw i)) (sub_nonneg.mpr (hd i).1)
  have hupper : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0≤w i*(U-u (n+j+i.val)) := by
    intro i _
    exact mul_nonneg (hp.trans (hw i)) (sub_nonneg.mpr (hd i).2)
  have h₁ := Finset.single_le_sum hlow (Finset.mem_univ k)
  have h₂ := Finset.single_le_sum hupper (Finset.mem_univ k)
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul,←rec,hk] at h₁ h₂
  have hx := hold (M-1)
  have lo := mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr hx.1)
  have hi := mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr hx.2)
  change _ ≤ _ ∧ _ ≤ _
  rw [show n+M+j=n+j+M by omega]
  dsimp [x]
  constructor <;> nlinarith

/-- Strictly positive consecutive block weights suffice for convergence.
No unproved dominant-root or transfer theorem is assumed. -/
theorem renewal_limit {M : ℕ} (hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    {L U : ℝ} (hL : 0<L) (init : ∀ i<M, u i ∈ Set.Icc L U) :
    ∃ c : ℝ, 0<c ∧ Tendsto u atTop (𝓝 c) := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let p := Finset.univ.inf' Finset.univ_nonempty w
  have hp : 0<p := (Finset.lt_inf'_iff _).mpr (fun i _ => hw i)
  have pw (i : Fin M) : p≤w i := Finset.inf'_le w (Finset.mem_univ i)
  have hp1 : p≤1 := by
    let k : Fin M := ⟨0,hM⟩
    calc p ≤ w k := pw k
         _ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ k)
         _ = 1 := hs
  have base : ∀ j, u j ∈ Set.Icc L U := by
    simpa using window_propagates hM u w (fun i => (hw i).le) hs rec 0 L U (by simpa using init)
  have intervals (k : ℕ) : ∃ n A B, B-A=(1-p)^k*(U-L) ∧ ∀ j, u (n+j) ∈ Set.Icc A B := by
    induction k with
    | zero => exact ⟨0,L,U,by simp,by simpa using base⟩
    | succ k ih =>
      obtain ⟨n,A,B,hab,hall⟩ := ih
      obtain ⟨A',B',hab',hall'⟩ := shrink_window hM u w hp.le pw hs rec n A B hall
      exact ⟨n+M,A',B',by rw [hab',hab,pow_succ]; ring,hall'⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1)
    (show 1-p<1 by linarith)).mul_const (U-L)
  rw [zero_mul] at hpow
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := (hpow.eventually_lt_const hε).exists
    obtain ⟨n,A,B,hab,hall⟩ := intervals k
    refine ⟨n,?_⟩
    intro a ha b hb
    have va := hall (a-n)
    have vb := hall (b-n)
    rw [Nat.add_sub_of_le ha] at va
    rw [Nat.add_sub_of_le hb] at vb
    rw [Real.dist_eq, abs_lt]
    obtain ⟨va,vA⟩ := va
    obtain ⟨vb,vB⟩ := vb
    exact ⟨by linarith,by linarith⟩
  obtain ⟨c,hc'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨c,hL.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds hc' (fun n => (base n).1)),hc'⟩

end VatterRenewal
end

/-! A finite diagram in two injective coordinates and its standardized
permutation. The score construction in ForkAntichain uses integer ranks. -/

namespace VatterFork
open VatterRange
noncomputable section

def sortedRank {n : ℕ} (x : Fin n → ℤ) (hinj : Function.Injective x) : Fin n ≃ Fin n :=
  let S := Finset.univ.image x
  let e : Fin n ≃ ↥S := Equiv.ofBijective (fun i => ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ he => hinj (congrArg Subtype.val he),fun y => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i,Subtype.ext hi⟩⟩
  e.trans (S.orderIsoOfFin (by simp [S,Finset.card_image_of_injective _ hinj])).symm.toEquiv

theorem sortedRank_lt {n : ℕ} (x : Fin n → ℤ) (hinj : Function.Injective x) (i j : Fin n) :
    sortedRank x hinj i<sortedRank x hinj j ↔ x i<x j := by
  unfold sortedRank
  dsimp only
  change (Finset.orderIsoOfFin _ _).symm _ < (Finset.orderIsoOfFin _ _).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

def draw {n : ℕ} (x y : Fin n → ℤ) (hx : Function.Injective x) (hy : Function.Injective y) : Perm n :=
  (sortedRank x hx).symm.trans (sortedRank y hy)

def Discord {α β : Type*} [LT β] (x y : α → β) (i j : α) : Prop :=
  (x i<x j ∧ y j<y i) ∨ (x j<x i ∧ y i<y j)

theorem transport {m n : ℕ} {x y : Fin m → ℤ} {X Y : Fin n → ℤ}
    {hx : Function.Injective x} {hy : Function.Injective y}
    {hX : Function.Injective X} {hY : Function.Injective Y}
    (h : Contains (draw x y hx hy) (draw X Y hX hY)) :
    ∃ F : Fin m ↪ Fin n, (∀ i j, x i<x j ↔ X (F i)<X (F j)) ∧
      ∀ i j, y i<y j ↔ Y (F i)<Y (F j) := by
  obtain ⟨g,hg⟩ := h
  let F := (sortedRank x hx).toEmbedding.trans (g.toEmbedding.trans (sortedRank X hX).symm.toEmbedding)
  refine ⟨F,?_,?_⟩
  · intro i j
    rw [←sortedRank_lt x hx, ←sortedRank_lt X hX]
    simp [F]
  · intro i j
    rw [←sortedRank_lt y hy, ←sortedRank_lt Y hY]
    simpa [F,draw] using hg (sortedRank x hx i) (sortedRank x hx j)

end
end VatterFork

/-! An exponential bound on the entire hereditary class of permutations that
are covered by two increasing subsequences. Encoding the colors in position
and in value order gives at most four to the n permutations. -/
namespace VatterFork
open VatterRange
noncomputable section

def IncreasingColors {n : ℕ} (π : Perm n) (c : Fin n → Bool) : Prop :=
  ∀ i j, c i=c j → (π i<π j ↔ i<j)

def twoChains (n : ℕ) : Set (Perm n) := {π | ∃ c, IncreasingColors π c}

theorem twoChains_closed : IsClass twoChains := by
  rintro m n σ π ⟨c,hc⟩ ⟨f,hf⟩
  exact ⟨c ∘ f,fun i j he => (hf i j).trans ((hc _ _ he).trans f.lt_iff_lt)⟩

private theorem two_codes_determine {n : ℕ} {π τ : Perm n} {c : Fin n → Bool}
    (hπ : IncreasingColors π c) (hτ : IncreasingColors τ c)
    (he : ∀ k, c (π.symm k)=c (τ.symm k)) : π=τ := by
  have fixColor (i : Fin n) : c (τ.symm (π i))=c i := by simpa using (he (π i)).symm
  apply Equiv.ext
  intro i
  let A := {k : Fin n // c k=c i}
  let f : A → A := fun k => ⟨τ.symm (π k), (fixColor k).trans k.property⟩
  have hm : StrictMono f := by
    intro x y hxy
    have hc : c x.val=c y.val := x.property.trans y.property.symm
    change τ.symm (π x.val)<τ.symm (π y.val)
    apply (hτ _ _ ((fixColor x).trans (hc.trans (fixColor y).symm))).mp
    simpa using (hπ _ _ hc).mpr hxy
  have hi := congrArg Subtype.val (congrFun hm.eq_id (⟨i,rfl⟩:A))
  change τ.symm (π i)=i at hi
  exact (τ.symm_apply_eq).mp hi

theorem twoChains_card (n : ℕ) : Nat.card (twoChains n) ≤ 4^n := by
  classical
  let c (π : twoChains n) : Fin n → Bool := π.property.choose
  let code (π : twoChains n) := (c π, fun k => c π (π.val.symm k))
  have hi : Function.Injective code := by
    intro π τ he
    have h := congrArg Prod.fst he
    change c π=c τ at h
    have hr := congrArg Prod.snd he
    have hπ : IncreasingColors π.val (c π) := π.property.choose_spec
    have hτ : IncreasingColors τ.val (c π) := h ▸ τ.property.choose_spec
    apply Subtype.ext
    apply two_codes_determine hπ hτ
    intro k
    have hrk : c π (π.val.symm k)=c τ (τ.val.symm k) := congrFun hr k
    simpa only [h] using hrk
  have hc := Nat.card_le_card_of_injective code hi
  simpa [Nat.card_prod,Nat.card_fun, ←mul_pow] using hc

theorem draw_twoChains {n : ℕ} (x y : Fin n → ℤ) (hx : Function.Injective x)
    (hy : Function.Injective y) (col : Fin n → Bool)
    (hc : ∀ i j, col i=col j → (x i<x j ↔ y i<y j)) :
    draw x y hx hy ∈ twoChains n := by
  refine ⟨fun i => col ((sortedRank x hx).symm i),?_⟩
  intro i j he
  obtain ⟨i,rfl⟩ := (sortedRank x hx).surjective i
  obtain ⟨j,rfl⟩ := (sortedRank x hx).surjective j
  simpa [draw,sortedRank_lt] using (hc i j (by simpa using he)).symm

end
end VatterFork

/-! The Albert--Brignall--Vatter double-ended fork, with isolated
singleton summands on the two sides to supply multiple digits per length. -/
namespace VatterFork
noncomputable section

/-- The first and last groups of the path are duplicated. The j preceding
groups are singleton summands, as are the labels following the path. -/
def group (j m k : ℕ) : ℕ :=
  if k ≤ j then k else if k ≤ j+m+1 then k-1 else k-2

def active (j m k : ℕ) : Prop := j ≤ group j m k ∧ group j m k ≤ j+m
instance (j m k : ℕ) : Decidable (active j m k) := inferInstanceAs (Decidable (_ ∧ _))

private def offset (j m k : ℕ) : ℤ :=
  if active j m k then (if (group j m k-j)%2=0 then -8 else 8) else 0

def X (j m k : ℕ) : ℤ := 10*(group j m k:ℤ)+(k-group j m k:ℕ)+offset j m k
def Y (j m k : ℕ) : ℤ := 10*(group j m k:ℤ)+(k-group j m k:ℕ)-offset j m k

def edge (j m a b : ℕ) : Prop :=
  active j m a ∧ active j m b ∧ (group j m a+1=group j m b ∨ group j m b+1=group j m a)

private theorem group_le (j m k : ℕ) : group j m k ≤ k ∧ k-group j m k ≤ 2 := by
  unfold group
  split_ifs <;> omega

private theorem ordered_groups {j m a b : ℕ} (h : a < b) :
    group j m a ≤ group j m b ∧ a-group j m a ≤ b-group j m b := by
  simp only [group]
  split_ifs <;> omega

private theorem sorted_scores {j m a b : ℕ} (hab : a < b) :
    (edge j m a b → Discord (X j m) (Y j m) a b) ∧
    (¬edge j m a b → X j m a < X j m b ∧ Y j m a < Y j m b) := by
  have h₁ := group_le j m a
  have h₂ := group_le j m b
  have h₃ := ordered_groups (j:=j) (m:=m) hab
  unfold edge Discord X Y offset active
  split_ifs <;> omega

private theorem coord_ne {j m a b : ℕ} (hab : a < b) :
    X j m a≠X j m b ∧ Y j m a≠Y j m b := by
  obtain ⟨hp,hn⟩ := sorted_scores (j:=j) (m:=m) hab
  by_cases he : edge j m a b
  · rcases hp he with ⟨h,k⟩ | ⟨h,k⟩ <;> omega
  · obtain ⟨h,k⟩ := hn he
    exact ⟨h.ne,k.ne⟩

private theorem X_inj (j m : ℕ) : Function.Injective (X j m) := by
  intro a b h
  rcases lt_trichotomy a b with hab | h' | hba
  · exact ((coord_ne hab).1 h).elim
  · exact h'
  · exact ((coord_ne hba).1 h.symm).elim

private theorem Y_inj (j m : ℕ) : Function.Injective (Y j m) := by
  intro a b h
  rcases lt_trichotomy a b with hab | h' | hba
  · exact ((coord_ne hab).2 h).elim
  · exact h'
  · exact ((coord_ne hba).2 h.symm).elim

private theorem discord_iff (j m a b : ℕ) : Discord (X j m) (Y j m) a b ↔ edge j m a b := by
  by_cases he : edge j m a b
  · refine iff_of_true ?_ he
    have hn : a≠b := by intro eq; subst b; simp [edge] at he
    rcases lt_or_gt_of_ne hn with h | h
    · exact (sorted_scores h).1 he
    · have ee : edge j m b a := ⟨he.2.1,he.1,he.2.2.symm⟩
      exact ((sorted_scores h).1 ee).symm
  · refine iff_of_false ?_ he
    rcases lt_trichotomy a b with h | rfl | h
    · obtain ⟨hx,hy⟩ := (sorted_scores h).2 he
      unfold Discord
      omega
    · simp [Discord]
    · have ee : ¬edge j m b a := fun e => he ⟨e.2.1,e.1,e.2.2.symm⟩
      obtain ⟨hx,hy⟩ := (sorted_scores h).2 ee
      unfold Discord
      omega

/-- Padding total J is fixed. All J+1 allocations use the same fork. -/
def fork (J j m : ℕ) : VatterRange.Perm (J+m+3) :=
  draw (fun k => X j m k.val) (fun k => Y j m k.val)
    ((X_inj j m).comp Fin.val_injective) ((Y_inj j m).comp Fin.val_injective)

private theorem repeat_group {j m a b : ℕ} (h : group j m a=group j m b) (hne : a≠b) :
    group j m a=j ∨ group j m a=j+m := by
  simp only [group] at h ⊢
  split_ifs at * <;> omega

/-- Only the two branching vertices can have three distinct neighbors. -/
private theorem three_neighbors {j m v a b c : ℕ} (ha : edge j m v a)
    (hb : edge j m v b) (hc : edge j m v c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    group j m v=j+1 ∨ group j m v+1=j+m := by
  have repab := fun h : group j m a=group j m b => repeat_group h hab
  have repac := fun h : group j m a=group j m c => repeat_group h hac
  have repbc := fun h : group j m b=group j m c => repeat_group h hbc
  unfold edge active at ha hb hc
  omega

private theorem spine_group {j m q : ℕ} (hq : q ≤ m) : group j m (j+1+q)=j+q := by
  unfold group
  split_ifs <;> omega

private theorem spine_edge {j m q : ℕ} (hq : q < m) : edge j m (j+1+q) (j+1+(q+1)) := by
  unfold edge active
  rw [spine_group (by omega),spine_group (by omega)]
  omega

private theorem backbone_bound {J j t m M : ℕ} (hj : j ≤ J) (hm : 4 ≤ m) (hM : 4 ≤ M)
    (F : ℕ → ℕ) (hi : ∀ a < J+m+3, ∀ b < J+m+3, F a=F b → a=b)
    (he : ∀ a < J+m+3, ∀ b < J+m+3, edge j m a b → edge t M (F a) (F b)) : M ≤ m := by
  let p (q : ℕ) := group t M (F (j+1+q))
  have moves (q : ℕ) (hq : q < m) : p q+1=p (q+1) ∨ p (q+1)+1=p q :=
    (he _ (by omega) _ (by omega) (spine_edge hq)).2.2
  have reach (q : ℕ) (hq : q ≤ m-2) : p (1+q) ≤ p 1+q ∧ p 1 ≤ p (1+q)+q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have old := ih (by omega)
      have now := moves (1+q) (by omega)
      rw [show 1+(q+1)=(1+q)+1 by omega]
      omega
  have lo : p 1=t+1 ∨ p 1+1=t+M := by
    have a : edge j m (j+1+1) j := by simp only [edge,active,group]; split_ifs <;> omega
    have b : edge j m (j+1+1) (j+1) := by simp only [edge,active,group]; split_ifs <;> omega
    have c := spine_edge (j:=j) (m:=m) (q:=1) (by omega)
    apply three_neighbors (he _ (by omega) _ (by omega) a) (he _ (by omega) _ (by omega) b)
      (he _ (by omega) _ (by omega) c)
    all_goals intro bad; have := hi _ (by omega) _ (by omega) bad; omega
  have high : p (m-1)=t+1 ∨ p (m-1)+1=t+M := by
    let v := j+1+(m-1)
    have a : edge j m v (j+m-1) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    have b : edge j m v (j+m+1) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    have c : edge j m v (j+m+2) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    apply three_neighbors (he _ (by dsimp [v]; omega) _ (by omega) a)
      (he _ (by dsimp [v]; omega) _ (by omega) b)
      (he _ (by dsimp [v]; omega) _ (by omega) c)
    all_goals intro bad; have := hi _ (by omega) _ (by omega) bad; omega
  have hdiff : p 1≠p (m-1) := by
    intro bad
    have hn : F (j+1+1)≠F (j+1+(m-1)) := by
      intro hf
      have := hi _ (by omega) _ (by omega) hf
      omega
    have dup := repeat_group (j:=t) (m:=M) bad hn
    change p 1=t ∨ p 1=t+M at dup
    omega
  have both := reach (m-2) (by omega)
  rw [show 1+(m-2)=m-1 by omega] at both
  omega

private theorem forkTransport {J j t m M : ℕ} (h : VatterRange.Contains (fork J j m) (fork J t M)) :
    ∃ F : Fin (J+m+3) ↪ Fin (J+M+3),
      (∀ i k, X j m i.val < X j m k.val ↔ X t M (F i).val < X t M (F k).val) ∧
      ∀ i k, edge j m i.val k.val ↔ edge t M (F i).val (F k).val := by
  obtain ⟨F,hx,hy⟩ := transport h
  refine ⟨F,hx,?_⟩
  intro i k
  rw [←discord_iff,←discord_iff]
  unfold Discord
  exact or_congr (and_congr (hx i k) (hy k i)) (and_congr (hx k i) (hy i k))

theorem backbone_eq {J j t m M : ℕ} (hj : j ≤ J) (hm : 4 ≤ m) (hM : 4 ≤ M)
    (h : VatterRange.Contains (fork J j m) (fork J t M)) : m=M := by
  obtain ⟨F,_,he⟩ := forkTransport h
  have hlen := Fintype.card_le_of_injective F F.injective
  simp only [Fintype.card_fin] at hlen
  let f (k : ℕ) : ℕ := if hk : k < J+m+3 then (F ⟨k,hk⟩).val else 0
  apply le_antisymm (by omega)
  apply backbone_bound hj hm hM f
  · intro a ha b hb hh
    simp only [f,dif_pos ha,dif_pos hb] at hh
    exact congrArg Fin.val (F.injective (Fin.ext hh))
  · intro a ha b hb hE
    simp only [f,dif_pos ha,dif_pos hb]
    exact (he ⟨a,ha⟩ ⟨b,hb⟩).mp hE

private theorem start_edge (j m : ℕ) (hm : 4 ≤ m) : edge j m j (j+2) := by
  unfold edge active group
  split_ifs <;> omega

private theorem pre_start {j m k : ℕ} : X j m k < X j m j ↔ k < j := by
  by_cases h : k < j
  · have hn : ¬edge j m k j := by
      have hle := (group_le j m k).1
      simp only [edge,active]
      omega
    exact iff_of_true ((sorted_scores h).2 hn).1 h
  · have gk := group_le j m k
    have gj : group j m j=j := by simp [group]
    have gg : j ≤ group j m k := by unfold group; split_ifs <;> omega
    have off : -8 ≤ offset j m k := by unfold offset; split_ifs <;> omega
    have atj : X j m j=10*(j:ℤ)-8 := by simp [X,offset,active,gj]; ring
    rw [atj]
    unfold X
    exact iff_of_false (by omega) h

private theorem padding_le {J j t m : ℕ} (_hj : j ≤ J) (ht : t ≤ J) (hm : 4 ≤ m)
    (h : VatterRange.Contains (fork J j m) (fork J t m)) : j ≤ t := by
  obtain ⟨F,hx,he⟩ := forkTransport h
  let v : Fin (J+m+3) := ⟨t,by omega⟩
  let w : Fin (J+m+3) := ⟨t+2,by omega⟩
  have hs := Finite.surjective_of_injective F.injective
  obtain ⟨v',hv⟩ := hs v
  obtain ⟨w',hw⟩ := hs w
  have e : edge j m v'.val w'.val := (he v' w').mpr (by rw [hv,hw]; exact start_edge t m hm)
  have jv : j ≤ v'.val := e.1.1.trans (group_le _ _ _).1
  let lift (i : Fin j) : Fin (J+m+3) := ⟨i.val,by have := i.isLt; omega⟩
  have below (i : Fin j) : (F (lift i)).val < t := by
    have hi : i.val < v'.val := i.isLt.trans_le jv
    have no : ¬edge j m i.val v'.val := by
      have := (group_le j m i.val).1
      have := i.isLt
      simp only [edge,active]
      omega
    have before := (sorted_scores hi).2 no
    have ht' := (hx (lift i) v').mp before.1
    rw [hv] at ht'
    exact pre_start.mp ht'
  let f (i : Fin j) : Fin t := ⟨(F (lift i)).val,below i⟩
  have hf : Function.Injective f := by
    intro a b ab
    have hF : F (lift a)=F (lift b) := Fin.ext (congrArg (fun x : Fin t => x.val) ab)
    exact Fin.ext (congrArg (fun x : Fin (J+m+3) => x.val) (F.injective hF))
  simpa using Fintype.card_le_of_injective f hf

theorem fork_injective (J m : ℕ) (hm : 4 ≤ m) :
    Function.Injective (fun j : Fin (J+1) => fork J j.val m) := by
  intro x y he
  have refl (π : VatterRange.Perm (J+m+3)) : VatterRange.Contains π π :=
    ⟨(OrderIso.refl _).toOrderEmbedding,fun _ _ => Iff.rfl⟩
  change fork J x.val m = fork J y.val m at he
  have xy : VatterRange.Contains (fork J x.val m) (fork J y.val m) := by rw [he]; exact refl _
  have yx : VatterRange.Contains (fork J y.val m) (fork J x.val m) := by rw [he]; exact refl _
  exact Fin.ext (le_antisymm (padding_le (by omega) (by omega) hm xy)
    (padding_le (by omega) (by omega) hm yx))

theorem fork_twoChains (J j m : ℕ) : fork J j m ∈ twoChains (J+m+3) := by
  apply draw_twoChains _ _ _ _ (fun k => decide (group j m k.val%2=0))
  intro i k he
  have no : ¬edge j m i.val k.val := by
    unfold edge
    by_cases hi : group j m i.val%2=0 <;> by_cases hk : group j m k.val%2=0
    all_goals simp [hi,hk] at he
    all_goals omega
  rcases lt_trichotomy i.val k.val with h | h | h
  · have z := (sorted_scores h).2 no
    exact iff_of_true z.1 z.2
  · simp [h]
  · have no' : ¬edge j m k.val i.val := fun ee => no ⟨ee.2.1,ee.1,ee.2.2.symm⟩
    have z := (sorted_scores h).2 no'
    exact iff_of_false z.1.not_gt z.2.not_gt

end
end VatterFork

/-! Independently selectable fork permutations and the pattern class of their
proper subpatterns. Any allowed digit sequence is realized by an actual class. -/
noncomputable section
namespace VatterFork
open VatterRange

theorem contains_refl {n} (π : Perm n) : Contains π π :=
  ⟨(OrderIso.refl _).toOrderEmbedding,fun _ _ => Iff.rfl⟩

theorem contains_trans {k m n} {α : Perm k} {β : Perm m} {γ : Perm n}
    (a : Contains α β) (b : Contains β γ) : Contains α γ := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  exact ⟨f.trans g,fun i j => (hf i j).trans (hg (f i) (f j))⟩

theorem contains_length {m n} {σ : Perm m} {π : Perm n} (h : Contains σ π) : m ≤ n := by
  obtain ⟨f,_⟩ := h
  simpa using Fintype.card_le_of_injective f f.injective

theorem contains_same {n} {σ π : Perm n} (h : Contains σ π) : σ=π := by
  obtain ⟨f,hf⟩ := h
  have e := f.strictMono.eq_id
  have mono : StrictMono (fun i => π (σ.symm i)) := by
    intro i j ij
    have h := (hf (σ.symm i) (σ.symm j)).mp (by simpa using ij)
    simpa only [congrFun e, id_eq] using h
  apply Equiv.ext
  intro i
  simpa using (congrFun mono.eq_id (σ i)).symm

def base (J n : ℕ) : Set (Perm n) :=
  {π | π ∈ twoChains n ∧ ¬∃ (m : ℕ) (j : Fin (J+1)), 4 ≤ m ∧ Contains (fork J j.val m) π}

theorem base_closed (J : ℕ) : IsClass (base J) := by
  rintro m n σ π ⟨hp,hno⟩ hc
  refine ⟨twoChains_closed hp hc,?_⟩
  rintro ⟨s,j,hs,hj⟩
  exact hno ⟨s,j,hs,contains_trans hj hc⟩

theorem base_card (J n : ℕ) : Nat.card (base J n) ≤ 4^n :=
  (Nat.card_le_card_of_injective (fun x : base J n => (⟨x.val,x.property.1⟩ : twoChains n))
    (fun _ _ h => Subtype.ext (congrArg (fun x : twoChains n => x.val) h))).trans (twoChains_card n)

theorem proper_pattern {n J j m : ℕ} (hm : 4 ≤ m) {π : Perm n}
    (hn : n < J+m+3) (hc : Contains π (fork J j m)) : π ∈ base J n := by
  refine ⟨twoChains_closed (fork_twoChains J j m) hc,?_⟩
  rintro ⟨s,t,hs,ht⟩
  have he := backbone_eq (by omega) hs hm (contains_trans ht hc)
  have hl := contains_length ht
  omega

theorem not_base {J m : ℕ} (j : Fin (J+1)) (hm : 4 ≤ m) :
    fork J j.val m ∉ base J (J+m+3) :=
  fun h => h.2 ⟨m,j,hm,contains_refl _⟩

/-- Transport across a size equality, keeping the underlying order unchanged. -/
def castPerm {m n} (h : m=n) (π : Perm m) : Perm n := h ▸ π

def candidate {J n} (h : J+7 ≤ n) (j : Fin (J+1)) : Perm n :=
  castPerm (show J+(n-J-3)+3=n by omega) (fork J j.val (n-J-3))

theorem candidate_facts {J n} (h : J+7 ≤ n) :
    Function.Injective (candidate h) ∧ (∀ j, candidate h j ∉ base J n) ∧
    (∀ j {m} {σ : Perm m}, m < n → Contains σ (candidate h j) → σ ∈ base J m) := by
  obtain ⟨v,hv⟩ : ∃ v, n=J+(v+4)+3 := ⟨n-J-7,by omega⟩
  subst n
  have hred (j : Fin (J+1)) : candidate h j=fork J j.val (v+4) := by
    have cast_fork {k l : ℕ} (e : k=l) :
        castPerm (congrArg (fun t => J+t+3) e) (fork J j.val k) = fork J j.val l := by
      subst l
      rfl
    exact cast_fork (by omega)
  have hf : candidate h = fun j => fork J j.val (v+4) := funext hred
  rw [hf]
  exact ⟨fork_injective J _ (by omega),fun j => not_base j (by omega),
    fun j _ _ hn hc => proper_pattern (by omega) hn hc⟩

/-- The selectable digit class, on top of the common base, is closed under
arbitrary patterns. At each eligible size it adds exactly d(n) permutations. -/
def digitClass (J : ℕ) (d : ℕ → ℕ) (n : ℕ) : Set (Perm n) :=
  base J n ∪ {π | ∃ (h : J+7 ≤ n) (j : Fin (J+1)), j.val < d n ∧ π=candidate h j}

theorem digitClass_closed (J : ℕ) (d : ℕ → ℕ) : IsClass (digitClass J d) := by
  intro m n σ π hπ hc
  rcases hπ with hπ | ⟨hn,j,_,rfl⟩
  · exact Or.inl (base_closed J hπ hc)
  · rcases (contains_length hc).eq_or_lt with rfl | hlt
    · rw [contains_same hc]
      exact Or.inr ⟨hn,j,by assumption,rfl⟩
    · exact Or.inl ((candidate_facts hn).2.2 j hlt hc)

theorem digitClass_card {J n : ℕ} (d : ℕ → ℕ) (hn : J+7 ≤ n) (hd : d n ≤ J+1) :
    Nat.card (digitClass J d n)=Nat.card (base J n)+d n := by
  let f : base J n ⊕ Fin (d n) → digitClass J d n
    | .inl x => ⟨x.val,Or.inl x.property⟩
    | .inr j => ⟨candidate hn ⟨j.val,j.isLt.trans_le hd⟩,
        Or.inr ⟨hn,⟨j.val,j.isLt.trans_le hd⟩,j.isLt,rfl⟩⟩
  obtain ⟨inj,dis,_⟩ := candidate_facts hn
  have fi : Function.Injective f := by
    rintro (a|a) (b|b) he
    all_goals have hv := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact (dis _ (hv ▸ a.property)).elim
    · exact (dis _ (hv.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun t : Fin (J+1) => t.val) (inj hv)))
  have fs : Function.Surjective f := by
    intro π
    rcases π.property with h | ⟨_,j,hj,hπ⟩
    · exact ⟨.inl ⟨π.val,h⟩,rfl⟩
    · exact ⟨.inr ⟨j.val,hj⟩,Subtype.ext hπ.symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)]
  simp

/-- A continuum of distinct evaluation weights on bona fide hereditary
classes. Equality here concerns the normalized size-series tail, before
the skew-sum construction produces derangement proportions. -/
theorem continuum_weights (J : ℕ) {z x : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hover : 1  ≤  z*(((J+1:ℕ):ℝ)/(1-z)))
    (hx : x ∈ Set.Icc 0 (((J+1:ℕ):ℝ)/(1-z))) :
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧
      (∀ n, base J n ⊆ C n) ∧
      HasSum (fun i : ℕ => ((Nat.card (C (J+7+i)):ℝ) - Nat.card (base J (J+7+i)))*z^i) x := by
  obtain ⟨d,hd,hs⟩ := VatterWeight.geometric_digits hz hz' hover hx
  let digits (n : ℕ) := d (n-(J+7))
  refine ⟨digitClass J digits,digitClass_closed J digits,fun _ _ h => Or.inl h,?_⟩
  convert hs using 1
  funext i
  have he := digitClass_card (J:=J) digits (n:=J+7+i) (by omega) (hd _)
  rw [he,Nat.cast_add]
  simp [digits]

end VatterFork
end

/-! Direct sums, first invariant cuts, and bounded-component permutation classes. -/
noncomputable section
namespace VatterBlocks
open VatterRange

def Cut {n : ℕ} (p : Perm n) (a : ℕ) := ∀ i : Fin n, i.val < a ↔ (p i).val < a

theorem cut_zero {n} (p : Perm n) : Cut p 0 := by intro i; simp
theorem cut_end {n} (p : Perm n) : Cut p n := fun i => iff_of_true i.isLt (p i).isLt

def atom {n} (p : Perm n) := ∀ a, 0 < a → a < n → ¬Cut p a

/-- Every position is bracketed by invariant cuts whose distance is at most L. -/
def bounded (L n : ℕ) : Set (Perm n) := {p | ∀ i : Fin n, ∃ a b,
    a ≤ i.val ∧ i.val < b ∧ b ≤ n ∧ b ≤ a+L ∧ Cut p a ∧ Cut p b}

private def imageSelector {n k} {σ : Perm k} {π : Perm n} (f : Fin k ↪o Fin n)
    (hf : ∀ i j, σ i < σ j ↔ π (f i) < π (f j)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => π (f (σ.symm i))) (by
    intro i j hij
    exact (hf _ _).mp (by simpa using hij))

theorem cut_select {n k} {σ : Perm k} {π : Perm n} (f : Fin k ↪o Fin n)
    (hf : ∀ i j, σ i < σ j ↔ π (f i) < π (f j)) (a : ℕ) (ha : Cut π a) :
    Cut σ (small f a).card := by
  let g := imageSelector f hf
  have hdiag (i : Fin k) : g (σ i)=π (f i) := by change π (f (σ.symm (σ i))) = _; rw [σ.symm_apply_apply]
  have eq : (small f a).card=(small g a).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      simpa [small,hdiag,←(ha (f i))] using hi
    · intro i _ j _ e
      exact σ.injective e
    · intro i hi
      refine ⟨σ.symm i,?_,σ.apply_symm_apply i⟩
      have h := (ha (f (σ.symm i))).mpr
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,h (by change (g i).val < a; simpa [small] using hi)⟩
  intro i
  calc i.val < (small f a).card ↔ (f i).val < a := cut_spec _ _ _
       _ ↔ (g (σ i)).val < a := by rw [hdiag]; exact ha _
       _ ↔ (σ i).val < (small f a).card := by rw [eq]; exact (cut_spec _ _ _).symm

theorem bounded_closed (L : ℕ) : IsClass (bounded L) := by
  rintro k n σ π hp ⟨f,hf⟩ i
  obtain ⟨a,b,hai,hib,_,hw,ha,hb⟩ := hp (f i)
  have hab : a+(b-a)=b := by omega
  have h₁ := cut_spec f a i
  have h₂ := cut_spec f b i
  obtain ⟨_,hb',_,h₃⟩ := cut_bounds f a (b-a)
  rw [hab] at hb' h₃
  exact ⟨(small f a).card,(small f b).card,by omega,by omega,h₃,by omega,
    cut_select f hf a ha,cut_select f hf b hb⟩

theorem bounded_displacement {L n : ℕ} {π : Perm n} (hp : π ∈ bounded L n) (i : Fin n) :
    (π i).val  <  i.val+L ∧ i.val  <  (π i).val+L := by
  obtain ⟨a,b,hai,hib,_,hw,ha,hb⟩ := hp i
  have aa := ha i
  have bb := hb i
  omega

/-- The direct sum encoded using an actual common index n, with the first
block having length a and the second n-a. -/
def splitIndex {n a : ℕ} (ha : a ≤ n) : Fin n ≃ (Fin a ⊕ Fin (n-a)) where
  toFun i := if h : i.val < a then .inl ⟨i.val,h⟩ else .inr ⟨i.val-a,by have := i.isLt; omega⟩
  invFun
    | .inl i => ⟨i.val,i.isLt.trans_le ha⟩
    | .inr i => ⟨a+i.val,by have := i.isLt; omega⟩
  left_inv i := by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dif_neg h]
      apply Fin.ext
      dsimp
      omega
  right_inv := by
    rintro (x|x)
    · simp [x.isLt]
    · simp

def join {n a : ℕ} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Perm n :=
  (splitIndex ha).trans ((Equiv.sumCongr p q).trans (splitIndex ha).symm)

theorem join_left {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : i.val < a) :
    ((join ha p q) i).val=(p ⟨i.val,hi⟩).val := by simp [join,splitIndex,hi]

theorem join_right {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : a ≤ i.val) :
    ((join ha p q) i).val=a+(q ⟨i.val-a,by have := i.isLt; omega⟩).val := by simp [join,splitIndex,hi.not_gt]

theorem cut_join {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Cut (join ha p q) a := by
  intro i
  by_cases h : i.val < a
  · rw [join_left _ _ _ _ h]
    exact iff_of_true h (p _).isLt
  · rw [join_right _ _ _ _ (by omega)]
    omega

theorem cut_symm {n a} {p : Perm n} (h : Cut p a) : Cut p.symm a := by
  intro i
  simpa using (h (p.symm i)).symm

def leftPart {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) : Perm a where
  toFun i := ⟨(p ⟨i.val,i.isLt.trans_le ha⟩).val,(h _).mp i.isLt⟩
  invFun i := ⟨(p.symm ⟨i.val,i.isLt.trans_le ha⟩).val,(cut_symm h _).mp i.isLt⟩
  left_inv i := by simp
  right_inv i := by simp

def rightIndex {n a : ℕ} (ha : a ≤ n) : Fin (n-a) ≃ {i : Fin n // a ≤ i.val} where
  toFun i := ⟨⟨a+i.val,by have := i.isLt; omega⟩,by simp⟩
  invFun x := ⟨x.val.val-a,by have := x.val.isLt; have := x.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; apply Fin.ext; dsimp; have := i.property; omega

def rightPart {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) : Perm (n-a) :=
  (rightIndex ha).trans ((p.subtypePerm (p:=fun i : Fin n => a ≤ i.val) (by
    intro i; have e := h i; simpa only [← Nat.not_lt] using e.not.symm)).trans (rightIndex ha).symm)

theorem join_parts {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) :
    join ha (leftPart ha p h) (rightPart ha p h)=p := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  by_cases hi : i.val < a
  · rw [join_left _ _ _ _ hi]
    rfl
  · rw [join_right _ _ _ _ (by omega)]
    have hpi := h i
    have eq : (⟨a+(i.val-a),by have := i.isLt; omega⟩ : Fin n)=i := Fin.ext (by dsimp; omega)
    change a+((p ⟨a+(i.val-a),_⟩).val-a)=(p i).val
    rw [eq]
    omega

theorem join_left_cut {n a k} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (hk : k ≤ a) :
    Cut (join ha p q) k ↔ Cut p k := by
  constructor
  · intro h i
    let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
    have e := h v
    simpa only [join_left _ _ _ _ (show v.val < a from i.isLt)] using e
  · intro h i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      exact h ⟨i.val,hi⟩
    · rw [join_right _ _ _ _ (by omega)]
      omega

theorem join_suffix_cut {n a k} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) :
    Cut (join ha p q) (a+k) ↔ Cut q k := by
  constructor
  · intro h i
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    have e := h v
    rw [join_right _ _ _ _ (by dsimp [v]; omega)] at e
    simpa [v] using e
  · intro h i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      have := (p ⟨i.val,hi⟩).isLt
      omega
    · rw [join_right _ _ _ _ (by omega)]
      have e := h ⟨i.val-a,by have := i.isLt; omega⟩
      dsimp at e
      omega

theorem join_bounded {n a L} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a))
    (haL : a ≤ L) (hq : q ∈ bounded L (n-a)) : join ha p q ∈ bounded L n := by
  intro i
  by_cases hi : i.val < a
  · exact ⟨0,a,Nat.zero_le _,hi,ha,by omega,cut_zero _,cut_join _ _ _⟩
  · let v : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
    obtain ⟨u,w,hu,hw,hwn,huw,hcu,hcw⟩ := hq v
    dsimp [v] at hu hw
    exact ⟨a+u,a+w,by omega,by omega,by omega,by omega,(join_suffix_cut _ _ _).mpr hcu,
      (join_suffix_cut _ _ _).mpr hcw⟩

theorem suffix_pattern {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Contains q (join ha p q) := by
  let f (x : Fin (n-a)) : Fin n := ⟨a+x.val,by have := x.isLt; omega⟩
  have hf : StrictMono f := by intro i j hij; exact Nat.add_lt_add_iff_left.mpr hij
  refine ⟨OrderEmbedding.ofStrictMono f hf,?_⟩
  intro i j
  change (q i).val < (q j).val ↔ ((join ha p q) (f i)).val < ((join ha p q) (f j)).val
  rw [join_right _ _ _ _ (by dsimp [f]; omega),join_right _ _ _ _ (by dsimp [f]; omega)]
  simp [f]

def first {n : ℕ} (hn : 0 < n) (p : Perm n) : ℕ :=
  by classical exact Nat.find (show ∃ a, 0 < a ∧ Cut p a from ⟨n,hn,cut_end _⟩)

theorem first_spec {n : ℕ} (hn : 0 < n) (p : Perm n) :
    0 < first hn p ∧ Cut p (first hn p) := by classical exact Nat.find_spec (show ∃ a, 0<a ∧ Cut p a from ⟨n,hn,cut_end _⟩)

theorem first_le {n : ℕ} (hn : 0 < n) (p : Perm n) {k} (hk : 0 < k) (hc : Cut p k) :
    first hn p ≤ k := by classical exact Nat.find_min' (show ∃ a, 0<a ∧ Cut p a from ⟨n,hn,cut_end _⟩) ⟨hk,hc⟩

theorem first_le_bound {n L : ℕ} (hn : 0 < n) {p : Perm n} (hp : p ∈ bounded L n) :
    first hn p ≤ L := by
  obtain ⟨a,b,ha,hb,_,hd,_,hcut⟩ := hp ⟨0,hn⟩
  exact (first_le hn p hb hcut).trans (by dsimp at ha; omega)

theorem first_join {n a} (hn : 0 < n) (ha : a ≤ n) (hpos : 0 < a) (p : Perm a) (q : Perm (n-a))
    (hap : atom p) : first hn (join ha p q)=a := by
  let i := first hn (join ha p q)
  have hi : i ≤ a := first_le hn _ hpos (cut_join _ _ _)
  obtain ⟨hp,hc⟩ := first_spec hn (join ha p q)
  change 0 < i at hp
  change Cut _ i at hc
  rcases hi.eq_or_lt with he | he
  · exact he
  · exact (hap i hp he ((join_left_cut _ _ _ hi).mp hc)).elim

theorem join_injective {n a : ℕ} (ha : a ≤ n) {p p' : Perm a} {q q' : Perm (n-a)}
    (he : join ha p q=join ha p' q') : p=p' ∧ q=q' := by
  constructor
  · apply Equiv.ext
    intro i
    let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
    have e := congrArg (fun π : Perm n => (π v).val) he
    simpa only [join_left _ _ _ _ (show v.val < a from i.isLt), Fin.ext_iff] using e
  · apply Equiv.ext
    intro i
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    have e := congrArg (fun π : Perm n => (π v).val) he
    rw [join_right _ _ _ _ (by dsimp [v]; omega),join_right _ _ _ _ (by dsimp [v]; omega)] at e
    apply Fin.ext
    simpa [v] using e

private theorem factor {n L : ℕ} (hn : 0 < n) {π : Perm n} (hπ : π ∈ bounded L n) :
    ∃ k : Fin L, ∃ hk : k.val+1 ≤ n, ∃ p : Perm (k.val+1),
      ∃ q : Perm (n-(k.val+1)), atom p ∧ q ∈ bounded L _ ∧ join hk p q=π := by
  let a := first hn π
  have ha := (first_spec hn π).1
  have hc := (first_spec hn π).2
  have haL := first_le_bound hn hπ
  have han := first_le hn π hn (cut_end π)
  change 0 < a at ha
  change a ≤ L at haL
  change a ≤ n at han
  let k : Fin L := ⟨a-1,by omega⟩
  have hka : k.val+1=a := by dsimp [k]; omega
  let Good (s : ℕ) := ∃ hs : s ≤ n, ∃ p : Perm s, ∃ q : Perm (n-s),
    atom p ∧ q ∈ bounded L _ ∧ join hs p q=π
  have hgood : Good a := by
    let p := leftPart han π hc
    let q := rightPart han π hc
    have he : join han p q=π := join_parts _ _ _
    refine ⟨han,p,q,?_,bounded_closed L hπ (he ▸ suffix_pattern han p q),he⟩
    intro j hj hja hcut
    have e := (join_left_cut han p q hja.le).mpr hcut
    rw [he] at e
    have hmin := first_le hn π hj e
    change a ≤ j at hmin
    omega
  exact ⟨k, Eq.mpr (congrArg Good hka) hgood⟩

def headTail (L n : ℕ) := (k : Fin L) × ({p : Perm (k.val+1) // atom p} × bounded L (n-(k.val+1)))

private def assemble {L n : ℕ} (h : L ≤ n) (s : headTail L n) : bounded L n :=
  let i := s.fst
  ⟨join (show i.val+1 ≤ n by have := i.isLt; omega) s.snd.1.val s.snd.2.val,
   join_bounded _ _ _ (by have := i.isLt; omega) s.snd.2.property⟩

def factorEquiv {L n : ℕ} (hL : 0 < L) (h : L ≤ n) : headTail L n ≃ bounded L n :=
  Equiv.ofBijective (assemble h) ⟨by
    rintro ⟨i,p,q⟩ ⟨j,p',q'⟩ he
    have hv := congrArg Subtype.val he
    change join _ p.val q.val=join _ p'.val q'.val at hv
    have ei := congrArg (first (hL.trans_le h)) hv
    rw [first_join _ _ (by omega) _ _ p.property, first_join _ _ (by omega) _ _ p'.property] at ei
    obtain rfl : i=j := Fin.ext (by omega)
    obtain ⟨h₁,h₂⟩ := join_injective _ hv
    congr 2 <;> exact Subtype.ext (by assumption),by
    intro π
    obtain ⟨i,hle,p,q,hp,hq,he⟩ := factor (hL.trans_le h) π.property
    exact ⟨⟨i,⟨p,hp⟩,⟨q,hq⟩⟩,Subtype.ext he⟩⟩

def atomCount (k : ℕ) := Nat.card {p : Perm k // atom p}
def blockCount (L n : ℕ) := Nat.card (bounded L n)

theorem block_count_rec {L n : ℕ} (hL : 0 < L) (h : L ≤ n) :
    blockCount L n = ∑ k : Fin L, atomCount (k.val+1)*blockCount L (n-(k.val+1)) := by
  classical
  rw [blockCount, ←Nat.card_congr (factorEquiv hL h)]
  simp [headTail,atomCount,blockCount]

end VatterBlocks
end

/-! Counting the large right component by its indecomposable alphabet. -/
namespace VatterBlocks
open VatterRange Filter
open scoped Topology BigOperators
noncomputable section

def avoidShift {n : ℕ} (r : ℕ) (π : Perm n) := ∀ i, (π i).val≠r+i.val

theorem avoid_join {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (r : ℕ) :
    avoidShift r (join ha p q) ↔ avoidShift r p ∧ avoidShift r q := by
  constructor
  · intro h
    constructor
    · intro i
      let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
      have e := h v
      rwa [join_left _ _ _ _ (show v.val < a from i.isLt)] at e
    · intro i eq
      let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
      have e := h v
      rw [join_right _ _ _ _ (by dsimp [v]; omega)] at e
      simp only [v,Nat.add_sub_cancel_left] at e
      change a+(q i).val ≠ r+(a+i.val) at e
      omega
  · rintro ⟨hp,hq⟩ i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      exact hp ⟨i.val,hi⟩
    · let j : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
      rw [join_right _ _ _ _ (by omega)]
      have e := hq j
      change (q j).val≠r+(i.val-a) at e
      change a+(q j).val≠r+i.val
      omega

abbrev SafeAtoms (r n : ℕ) := {π : Perm n // atom π ∧ avoidShift r π}
abbrev SafeBlocks (L r n : ℕ) := {π : Perm n // π∈bounded L n ∧ avoidShift r π}
abbrev SafeHeads (L r n : ℕ) := (k : Fin L) ×
    (SafeAtoms r (k.val+1) × SafeBlocks L r (n-(k.val+1)))

def forgetSafe {L r n} : SafeHeads L r n → headTail L n :=
  fun x => ⟨x.1,⟨x.2.1.val,x.2.1.property.1⟩,⟨x.2.2.val,x.2.2.property.1⟩⟩

def safeFactors {L r n} (hL : 0 < L) (hn : L ≤ n) : SafeHeads L r n ≃ SafeBlocks L r n := by
  let E := factorEquiv hL hn
  let F (x : SafeHeads L r n) : SafeBlocks L r n :=
    ⟨(E (forgetSafe x)).val,(E (forgetSafe x)).property,
      (avoid_join _ _ _ _).mpr ⟨x.2.1.property.2,x.2.2.property.2⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y he
    have ex : E (forgetSafe x) = E (forgetSafe y) := Subtype.ext (congrArg (fun x : SafeBlocks L r n => x.val) he)
    have h := E.injective ex
    rcases x with ⟨i,p,q⟩
    rcases y with ⟨j,p',q'⟩
    obtain rfl : i=j := congrArg Sigma.fst h
    have h' := (Sigma.mk.inj h).2
    have hh : (forgetSafe (r:=r) ⟨i,p,q⟩).2=(forgetSafe (r:=r) ⟨i,p',q'⟩).2 := eq_of_heq h'
    congr 2
    · exact Subtype.ext (congrArg (fun v => v.1.val) hh)
    · exact Subtype.ext (congrArg (fun v => v.2.val) hh)
  · intro π
    obtain ⟨⟨i,p,q⟩,he⟩ := E.surjective ⟨π.val,π.property.1⟩
    have eq := congrArg Subtype.val he
    change join _ p.val q.val=π.val at eq
    have hsafe := π.property.2
    rw [←eq,avoid_join] at hsafe
    exact ⟨⟨i,⟨p.val,p.property,hsafe.1⟩,⟨q.val,q.property,hsafe.2⟩⟩,Subtype.ext eq⟩

theorem safe_rec {L r n : ℕ} (hL : 0 < L) (h : L ≤ n) :
    Nat.card (SafeBlocks L r n) =
      ∑ k : Fin L, Nat.card (SafeAtoms r (k.val+1))*Nat.card (SafeBlocks L r (n-(k.val+1))) := by
  rw [←Nat.card_congr (safeFactors hL h)]
  simp [SafeHeads,Nat.card_sigma,Nat.card_prod]

private theorem atom_of_max {n : ℕ} (hn : 0 < n) {π : Perm n}
    (h : (π ⟨0,hn⟩).val=n-1) : atom π := by
  intro a ha han hc
  have e := (hc ⟨0,hn⟩).mp ha
  omega

theorem max_rotation (n : ℕ) (hn : 0 < n) : ∃ π : Perm n, atom π ∧ (π ⟨0,hn⟩).val=n-1 := by
  let π := blockPerm n 0 1 (by omega)
  have h : (π ⟨0,hn⟩).val=n-1 := by
    change (if (0:ℕ) < 0 then 0 else if (0:ℕ) < 0+1 then 0+(n-0-1) else 0-1)=n-1
    simp
  exact ⟨π,atom_of_max hn h,h⟩

theorem atomCount_pos {n} (hn : 0 < n) : 0 < atomCount n := by
  obtain ⟨π,hπ,_⟩ := max_rotation n hn
  have : Nonempty {p : Perm n // atom p} := ⟨π,hπ⟩
  exact Nat.card_pos

theorem atom_le (r n : ℕ) : Nat.card (SafeAtoms r n)  ≤  atomCount n :=
  Nat.card_le_card_of_injective (fun x : SafeAtoms r n => (⟨x.val,x.property.1⟩ : {π : Perm n // atom π}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {π : Perm n // atom π} => x.val) h))

theorem atom_lt (r : ℕ) : Nat.card (SafeAtoms r (r+1))  <  atomCount (r+1) := by
  classical
  let A : Set (Perm (r+1)) := {π | atom π}
  let B : Set (Perm (r+1)) := {π | atom π ∧ avoidShift r π}
  have sub : B ⊂ A := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h => h.1,?_⟩
    intro eq
    obtain ⟨π,ha,hv⟩ := max_rotation (r+1) (by omega)
    have hπ : π∈B := eq.symm ▸ ha
    have bad := hπ.2 ⟨0,by omega⟩
    simp at hv bad
    exact bad hv
  exact Set.ncard_lt_ncard sub

theorem count_pos {L n : ℕ} (hL : 0 < L) : 0 < blockCount L n := by
  let π := Equiv.refl (Fin n)
  have hp : π ∈ bounded L n := fun i =>
    ⟨i.val,i.val+1,by omega,by omega,by have := i.isLt; omega,by omega,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have : Nonempty (bounded L n) := ⟨π,hp⟩
  exact Nat.card_pos

end
end VatterBlocks

namespace VatterSkew
open VatterRange VatterBlocks VatterFork
noncomputable section

def flip {n : ℕ} (π : Perm n) : Perm n := π.trans Fin.revPerm

@[simp] theorem flip_flip {n : ℕ} (π : Perm n) : flip (flip π)=π := by
  apply Equiv.ext; intro i
  exact Fin.rev_rev _

theorem flip_pattern {m n : ℕ} {σ : Perm m} {π : Perm n} (h : Contains σ π) :
    Contains (flip σ) (flip π) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  intro i j
  change (σ i).rev  <  (σ j).rev ↔ (π (f i)).rev  <  (π (f j)).rev
  simpa only [Fin.rev_lt_rev] using (hf j i)

def skew {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Perm n :=
  flip (join ha (flip p) (flip q))

theorem skew_left {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : i.val < a) :
    ((skew ha p q) i).val=n-a+(p ⟨i.val,hi⟩).val := by
  change n-(((join ha (flip p) (flip q)) i).val+1)=_
  rw [join_left _ _ _ _ hi]
  change n-((a-((p ⟨i.val,hi⟩).val+1))+1)=_
  have := (p ⟨i.val,hi⟩).isLt
  omega

theorem skew_right {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : a ≤ i.val) :
    ((skew ha p q) i).val=(q ⟨i.val-a,by have := i.isLt; omega⟩).val := by
  let j : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
  change n-(((join ha (flip p) (flip q)) i).val+1)=_
  rw [join_right _ _ _ _ hi]
  change n-((a+((n-a)-((q j).val+1)))+1)=(q j).val
  have := (q j).isLt
  omega

/-- A right factor longer than the entire left factor contributes every
possible fixed point. The relevant displacement in its own coordinates is a. -/
theorem skew_der_iff {n a} (ha : a ≤ n) (hbig : a ≤ n-a) (p : Perm a) (q : Perm (n-a)) :
    isDer (skew ha p q) ↔ ∀ i : Fin (n-a), (q i).val≠a+i.val := by
  constructor
  · intro h i he
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    apply h v
    apply Fin.ext
    rw [skew_right _ _ _ _ (by dsimp [v]; omega)]
    simpa [v] using he
  · intro h i hh
    have e := congrArg (fun x : Fin n => x.val) hh
    by_cases hi : i.val < a
    · rw [skew_left _ _ _ _ hi] at e
      omega
    · rw [skew_right _ _ _ _ (by omega)] at e
      exact h ⟨i.val-a,by have := i.isLt; omega⟩ (by dsimp; omega)

theorem skew_der_of_large {n a L} (ha : a ≤ n) (hbig : a ≤ n-a) (hL : L ≤ a) (p : Perm a)
    (q : Perm (n-a)) (hq : q ∈ bounded L (n-a)) : isDer (skew ha p q) := by
  apply (skew_der_iff _ hbig _ _).mpr
  intro i
  have := (bounded_displacement hq i).1
  omega

/-- A permutation moving all points by strictly less than L cannot have
a nontrivial skew cut once its length is at least 2L. -/
theorem no_skew_cut {n L k} {q : Perm n} (hq : q ∈ bounded L n) (hlen : 2*L ≤ n)
    (hk : 0 < k) (hkn : k < n) : ¬Cut (flip q) k := by
  intro h
  let lo : Fin n := ⟨0,by omega⟩
  let hi : Fin n := ⟨n-1,by omega⟩
  have hlo := h lo
  have hhi := h hi
  change 0 < k ↔ n-((q lo).val+1) < k at hlo
  change n-1 < k ↔ n-((q hi).val+1) < k at hhi
  have dl := (bounded_displacement hq lo).1
  have dh := (bounded_displacement hq hi).2
  change (q lo).val < 0+L at dl
  change n-1 < (q hi).val+L at dh
  have l := (q lo).isLt
  have u := (q hi).isLt
  omega

/-- Any two representations with long bounded-component right factors
have the same cut, so their left and right permutations are unique. -/
theorem skew_cut_unique {n a b L} (ha : a ≤ n) (hb : b ≤ n)
    (p : Perm a) (q : Perm (n-a)) (p' : Perm b) (q' : Perm (n-b))
    (hq : q ∈ bounded L _) (hq' : q' ∈ bounded L _)
    (hl : 2*L ≤ n-a) (hl' : 2*L ≤ n-b) (hL : 0 < L)
    (eq : skew ha p q=skew hb p' q') : a=b := by
  have h := congrArg flip eq
  simp only [skew,flip_flip] at h
  have h₁ := cut_join ha (flip p) (flip q)
  have h₂ := cut_join hb (flip p') (flip q')
  rw [←h] at h₂
  rw [h] at h₁
  rcases lt_trichotomy a b with lt | he | gt
  · rw [show b=a+(b-a) by omega, join_suffix_cut] at h₂
    exact (no_skew_cut hq hl (by omega) (by omega) h₂).elim
  · exact he
  · rw [show a=b+(a-b) by omega, join_suffix_cut] at h₁
    exact (no_skew_cut hq' hl' (by omega) (by omega) h₁).elim

private theorem subPieces {m n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (σ : Perm m)
    (hp : Contains σ (join ha p q)) :
    ∃ b, ∃ hb : b ≤ m, ∃ u : Perm b, ∃ v : Perm (m-b),
      Contains u p ∧ Contains v q ∧ join hb u v=σ := by
  obtain ⟨f,hf⟩ := hp
  let b := (small f a).card
  have hb : b ≤ m := by simpa [b] using Finset.card_le_univ (small f a)
  have hc : Cut σ b := cut_select f hf a (cut_join ha p q)
  let u := leftPart hb σ hc
  let v := rightPart hb σ hc
  have he : join hb u v=σ := join_parts hb σ hc
  let l (i : Fin b) : Fin m := ⟨i.val,i.isLt.trans_le hb⟩
  let r (i : Fin (m-b)) : Fin m := ⟨b+i.val,by have := i.isLt; omega⟩
  have hl (i : Fin b) : (f (l i)).val < a := (cut_spec f a _).mp i.isLt
  have hr (i : Fin (m-b)) : a ≤ (f (r i)).val := by
    have h := cut_spec f a (r i)
    change b+i.val < b ↔ _ at h
    omega
  let g (i : Fin b) : Fin a := ⟨(f (l i)).val,hl i⟩
  let h (i : Fin (m-b)) : Fin (n-a) := ⟨(f (r i)).val-a,by have := (f (r i)).isLt; have := hr i; omega⟩
  have gm : StrictMono g := fun _ _ hij => f.strictMono (show l _ < l _ from hij)
  have rm : StrictMono r := fun _ _ hij => Nat.add_lt_add_iff_left.mpr hij
  have hm : StrictMono h := by
    intro i j hij
    have h1 := f.strictMono (rm hij)
    change (f (r i)).val < (f (r j)).val at h1
    have := hr i
    change (f (r i)).val-a < (f (r j)).val-a
    omega
  refine ⟨b,hb,u,v,⟨OrderEmbedding.ofStrictMono g gm,?_⟩,⟨OrderEmbedding.ofStrictMono h hm,?_⟩,he⟩
  · intro i j
    have e := hf (l i) (l j)
    rw [←he] at e
    change ((join hb u v) (l i)).val < ((join hb u v) (l j)).val ↔
      ((join ha p q) (f (l i))).val < ((join ha p q) (f (l j))).val at e
    rw [join_left hb u v (l i) i.isLt,join_left hb u v (l j) j.isLt,
      join_left _ _ _ _ (hl i),join_left _ _ _ _ (hl j)] at e
    exact e
  · intro i j
    have e := hf (r i) (r j)
    rw [←he] at e
    change ((join hb u v) (r i)).val < ((join hb u v) (r j)).val ↔
      ((join ha p q) (f (r i))).val < ((join ha p q) (f (r j))).val at e
    rw [join_right _ _ _ _ (by dsimp [r]; omega),join_right _ _ _ _ (by dsimp [r]; omega),
      join_right _ _ _ _ (hr i),join_right _ _ _ _ (hr j)] at e
    simpa [r,Nat.add_lt_add_iff_left,h] using e

def skewFamily (A T : (n : ℕ) → Set (Perm n)) (n : ℕ) : Set (Perm n) :=
  {π | ∃ a, ∃ h : a ≤ n, ∃ p ∈ A a, ∃ q ∈ T (n-a), π=skew h p q}

theorem skewFamily_closed {A T : (n : ℕ) → Set (Perm n)} (hA : IsClass A) (hT : IsClass T) :
    IsClass (skewFamily A T) := by
  rintro m n σ π ⟨a,ha,p,hp,q,hq,rfl⟩ hc
  have hrev := flip_pattern hc
  simp only [skew,flip_flip] at hrev
  obtain ⟨b,hb,u,v,hu,hv,he⟩ := subPieces _ _ _ _ hrev
  have hu' := flip_pattern hu
  have hv' := flip_pattern hv
  simp only [flip_flip] at hu' hv'
  refine ⟨b,hb,flip u,hA hp hu',flip v,hT hq hv',?_⟩
  simpa [skew] using (congrArg flip he).symm

end
end VatterSkew

/-! Arbitrary weights on a real interval are attained by adding actual
permutations to the allowable left component at a single cutoff and above it. -/
noncomputable section
namespace VatterFork
open VatterRange Filter
open scoped BigOperators Topology

abbrev Family := (n : ℕ) → Set (Perm n)

private theorem card_ncard {n} (A : Set (Perm n)) : Nat.card A=A.ncard := by
  classical
  exact Nat.card_eq_fintype_card.trans (Set.fintypeCard_eq_ncard _)

def added (J : ℕ) (T : Family) (n : ℕ) := (T n \ base J n).ncard

private def reservoir (J cut : ℕ) (T S : Family) (d : ℕ → ℕ) : Family :=
  fun n => digitClass J (fun m => if cut < m then d m else 0) n ∪
    {π | (n < cut ∧ π∈T n) ∨ (n=cut ∧ π∈S n)}

private theorem reservoir_closed (J cut : ℕ) (T S : Family) (d : ℕ → ℕ)
    (hT : IsClass T) (hS : ∀ n, S n ⊆ T n) : IsClass (reservoir J cut T S d) := by
  intro m n σ π hπ h
  rcases hπ with fork | ⟨hn,hp⟩ | ⟨hn,hp⟩
  · exact Or.inl (digitClass_closed _ _ fork h)
  · exact Or.inr (Or.inl ⟨(contains_length h).trans_lt hn,hT hp h⟩)
  · rcases (contains_length h).eq_or_lt with rfl | lt
    · exact Or.inr (Or.inr ⟨hn,contains_same h ▸ hp⟩)
    · exact Or.inr (Or.inl ⟨lt.trans_le hn.le,hT (hS n hp) h⟩)

private theorem res_below {J cut n} (T S : Family) (d : ℕ → ℕ) (hn : n < cut) :
    reservoir J cut T S d n=base J n ∪ T n := by
  ext π
  simp [reservoir,digitClass,hn,hn.ne,hn.not_gt]

private theorem res_at {J cut} (T S : Family) (d : ℕ → ℕ) :
    reservoir J cut T S d cut=base J cut ∪ S cut := by
  ext π
  simp [reservoir,digitClass]

private theorem res_above {J cut n} (T S : Family) (d : ℕ → ℕ) (hn : cut < n) :
    reservoir J cut T S d n=digitClass J d n := by
  ext π
  simp [reservoir,digitClass,hn,hn.ne',hn.not_gt]

theorem union_count {n} (A T : Set (Perm n)) :
    Nat.card (A ∪ T : Set (Perm n))=Nat.card A+(T \ A).ncard := by
  classical
  rw [card_ncard,card_ncard,←Set.ncard_union_eq Set.disjoint_sdiff_right]
  congr 1
  ext p
  simp only [Set.mem_union,Set.mem_sdiff]
  tauto

/-- If T supplies unbounded cumulative critical weight outside the common
fork base, every nonnegative *additional* weight in the tail starting at N
is achievable. All shorter slices retain exactly base ∪ T. -/
theorem arbitrary_tail_weight (J N : ℕ) (hN : J+7 ≤ N) (T : Family) (hT : IsClass T)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hover : 1 ≤ z*(((J+1:ℕ):ℝ)/(1-z)))
    (unbounded : Tendsto (fun k => ∑ i ∈ Finset.range k, (added J T (N+i):ℝ)*z^i) atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ A : Family, IsClass A ∧ (∀ n < N, A n=base J n ∪ T n) ∧
      (∀ᶠ n in atTop, Nat.card (A n) ≤ 4^n+(J+1)) ∧
      HasSum (fun i : ℕ => ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i) x := by
  classical
  let B (k : ℕ) := ∑ i ∈ Finset.range k, (added J T (N+i):ℝ)*z^i
  obtain ⟨k,t,ht,d,hd,he⟩ := VatterWeight.tune hz hz' hover B (fun i => added J T (N+i))
    (fun k => Finset.sum_range_succ _ k) unbounded (x:=x) (by simpa [B] using hx)
  let cut := N+k
  obtain ⟨S,hS,hcard⟩ := Set.exists_subset_card_eq (s:=T cut \ base J cut) ht
  let choices (n : ℕ) : Set (Perm n) := {p | ∃ h : n=cut, castPerm h p ∈ S}
  have ceq : choices cut=S := by ext p; simp [choices,castPerm]
  have sub (n : ℕ) : choices n ⊆ T n := by
    rintro p ⟨rfl,h⟩; exact (hS h).1
  let d' (n : ℕ) := d (n-(cut+1))
  let A := reservoir J cut T choices d'
  have below (i : ℕ) (hi : i < k) :
      Nat.card (A (N+i))=Nat.card (base J (N+i))+added J T (N+i) := by
    rw [show A (N+i)=base J (N+i) ∪ T (N+i) from res_below _ _ _ (by dsimp [cut]; omega)]
    exact union_count _ _
  have atcut : Nat.card (A cut)=Nat.card (base J cut)+t := by
    rw [show A cut=base J cut ∪ choices cut from res_at _ _ _,ceq,card_ncard,
      Set.ncard_union_eq (by exact Set.disjoint_left.mpr (fun _ ha hs => (hS hs).2 ha)),hcard,card_ncard]
  have above (i : ℕ) : Nat.card (A (N+(i+(k+1))))=
      Nat.card (base J (N+(i+(k+1))))+d i := by
    let n := N+(i+(k+1))
    change Nat.card (A n)=Nat.card (base J n)+d i
    rw [show A n=digitClass J d' n from res_above _ _ _ (by dsimp [cut,n]; omega),
      digitClass_card d' (by dsimp [n]; omega) (hd _)]
    rw [show d' n=d i by
      change d (n-(cut+1))=d i
      congr 1
      dsimp [n,cut]; omega]
  refine ⟨A,reservoir_closed _ _ _ _ _ hT sub,fun n hn => res_below _ _ _ (by dsimp [cut]; omega),?_,?_⟩
  · filter_upwards [eventually_gt_atTop cut] with n hn
    rw [show A n=digitClass J d' n from res_above _ _ _ hn,digitClass_card d' (by dsimp [cut] at hn; omega) (hd _)]
    exact Nat.add_le_add (base_card _ _) (hd _)
  · let f (i : ℕ) := ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i
    change HasSum f x
    have tail (i : ℕ) : f (i+(k+1))=(d i:ℝ)*z^(k+1+i) := by
      change ((Nat.card (A (N+(i+(k+1)))) : ℝ)-Nat.card (base J (N+(i+(k+1)))))*z^(i+(k+1)) = _
      rw [above,Nat.cast_add,Nat.add_comm i (k+1)]
      ring
    have ht_sum : Summable (fun i => f (i+(k+1))) := by
      apply Summable.of_nonneg_of_le (fun i => by rw [tail]; positivity)
        (fun i => show f _  ≤  ((J+1:ℕ):ℝ)*z^(k+1)*z^i from by
          rw [tail,pow_add]; calc _  ≤  (((J+1:ℕ):ℝ))*(z^(k+1)*z^i) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (by positivity)
          _ = _ := by ring)
        ((summable_geometric_of_lt_one hz.le hz').mul_left _)
    have hf := (summable_nat_add_iff (k+1)).mp ht_sum
    apply hf.hasSum_iff.mpr
    rw [←hf.sum_add_tsum_nat_add (k+1),Finset.sum_range_succ,he]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        change ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i = _
        rw [below i (Finset.mem_range.mp hi),Nat.cast_add]
        ring
      · change ((Nat.card (A cut):ℝ)-Nat.card (base J cut))*z^k=_
        rw [atcut,Nat.cast_add]; ring
    · exact tsum_congr tail

end VatterFork
end

noncomputable section
namespace VatterCritical
open VatterBlocks VatterRange Filter
open scoped BigOperators Topology

def W (L : ℕ) (A : ℕ → ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin L, (A (i.val+1):ℝ)*z^(i.val+1)

theorem continuous_W (L : ℕ) (A : ℕ → ℕ) : Continuous (W L A) := by
  unfold W
  fun_prop

private def weight {L} (A : ℕ → ℕ) (z : ℝ) (i : Fin L) : ℝ :=
  (A (i.rev.val+1):ℝ)*z^(i.rev.val+1)

private theorem weight_sum {L} (A : ℕ → ℕ) (z : ℝ) : ∑ i : Fin L, weight A z i = W L A z :=
  Equiv.sum_comp (Fin.revPerm (n:=L)) (fun i : Fin L => (A (i.val+1):ℝ)*z^(i.val+1))

private theorem norm_rec {L} (A B : ℕ → ℕ) (z : ℝ)
    (hr : ∀ n, L ≤ n → B n=∑ i : Fin L, A (i.val+1)*B (n-(i.val+1))) (n : ℕ) :
    (B (n+L):ℝ)*z^(n+L) = ∑ i : Fin L, weight A z i*((B (n+i.val):ℝ)*z^(n+i.val)) := by
  rw [hr (n+L) (by omega),Nat.cast_sum,Finset.sum_mul]
  have rev (f : Fin L → ℝ) : (∑ i, f i)=(∑ i : Fin L, f i.rev) := (Equiv.sum_comp Fin.revPerm f).symm
  rw [rev]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [weight]
  have he : n+L-(i.rev.val+1)=n+i.val := by simp [Fin.val_rev]; omega
  have hex : n+L=i.rev.val+1+(n+i.val) := by simp [Fin.val_rev]; omega
  change (↑(A (i.rev.val+1)*B (n+L-(i.rev.val+1))):ℝ)*z^(n+L) = _
  rw [Nat.cast_mul,he,show z^(n+L)=z^(i.rev.val+1)*z^(n+i.val) from hex ▸ pow_add _ _ _]
  simp only [Fin.val_rev]
  ring

theorem normalized_count {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z)
    (hroot : W L atomCount z=1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (blockCount L n:ℝ)*z^n) atTop (𝓝 c) := by
  let u := fun n => (blockCount L n:ℝ)*z^n
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let low := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin L => u i.val)
  let high := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => u i.val)
  have hlow : 0 < low := (Finset.lt_inf'_iff _).mpr (by
    intro i _
    dsimp [u]
    exact mul_pos (by exact_mod_cast count_pos (n:=i.val) hL) (pow_pos hz _))
  refine VatterRenewal.renewal_limit hL u (weight atomCount z) ?_ ((weight_sum _ _).trans hroot)
    (norm_rec _ _ z (fun n hn => block_count_rec hL hn)) (L:=low) (U:=high) hlow ?_
  · intro i
    exact mul_pos (by exact_mod_cast atomCount_pos (n:=i.rev.val+1) (by omega)) (pow_pos hz _)
  · intro i hi
    exact ⟨Finset.inf'_le _ (Finset.mem_univ (⟨i,hi⟩:Fin L)),
      Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨i,hi⟩:Fin L))⟩

theorem normalized_avoid {L r : ℕ} (hL : 0 < L) (hr : r < L) {z : ℝ} (hz : 0 < z)
    (hroot : W L atomCount z=1) :
    Tendsto (fun n => (Nat.card (SafeBlocks L r n):ℝ)*z^n) atTop (𝓝 0) := by
  let A (j : ℕ) := Nat.card (SafeAtoms r j)
  let B (j : ℕ) := Nat.card (SafeBlocks L r j)
  have hlt : W L A z  <  1 := by
    rw [←hroot]
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast atom_le r (i.val+1)) (pow_nonneg hz.le _)
    · refine ⟨⟨r,hr⟩,Finset.mem_univ _,?_⟩
      exact mul_lt_mul_of_pos_right (by exact_mod_cast atom_lt r) (pow_pos hz _)
  obtain ⟨Z,hZ,wZ⟩ : ∃ Z : ℝ, z < Z ∧ W L A Z < 1 := by
    have e : ∀ᶠ x in 𝓝 z, W L A x < 1 := (continuous_W L A).continuousAt.eventually_lt
      (continuousAt_const (y:=1)) hlt
    exact ((frequently_gt_nhds z).and_eventually e).exists
  have Zp := hz.trans hZ
  let u (n : ℕ) := (B n:ℝ)*Z^n
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let U := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => u i.val)
  have hw (i : Fin L) : 0  ≤  weight A Z i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Zp.le _)
  have hu (i : ℕ) : 0  ≤  u i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Zp.le _)
  have Upos : 0 ≤ U := (hu 0).trans (Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨0,hL⟩:Fin L)))
  have bound (n : ℕ) : u n  ≤  U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < L
      · exact Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨n,hn⟩:Fin L))
      · have he : n-L+L=n := by omega
        have eq := norm_rec A B Z (fun n hn => safe_rec hL hn) (n-L)
        change u (n-L+L) = _ at eq
        rw [he] at eq
        rw [eq]
        calc _  ≤  ∑ i : Fin L, weight A Z i*U := Finset.sum_le_sum (fun i _ =>
                mul_le_mul_of_nonneg_left (ih _ (by have := i.isLt; omega)) (hw i))
             _ = W L A Z*U := by rw [←Finset.sum_mul,weight_sum]
             _  ≤  U := by nlinarith
  have ratio : z/Z < 1 := (div_lt_one Zp).mpr hZ
  have pos : 0 ≤ z/Z := div_nonneg hz.le Zp.le
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pos ratio).const_mul U
  rw [mul_zero] at lim
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le n)) _ lim
  intro n
  have e := mul_le_mul_of_nonneg_right (bound n) (pow_nonneg pos n)
  change (B n:ℝ)*z^n ≤ U*(z/Z)^n
  calc _ = u n*(z/Z)^n := by
         dsimp [u]
         rw [div_pow]
         field_simp
       _ ≤ _ := e

end VatterCritical
end

namespace VatterCritical
open VatterRange VatterBlocks
open scoped BigOperators
noncomputable section

private theorem atom_upper (n : ℕ) : atomCount n  ≤  n.factorial := by
  have h := Nat.card_le_card_of_injective (Subtype.val : {p : Perm n // atom p} → Perm n) Subtype.val_injective
  simpa only [atomCount,Perm,Nat.card_perm,Nat.card_fin] using h

private theorem atom_16 : (15:ℕ).factorial  ≤  atomCount 16 := by
  obtain ⟨π,hp,hm⟩ := max_rotation 16 (by decide)
  let pad (q : Perm 15) : Perm 16 := join (by decide : 1 ≤ 16) (Equiv.refl _) q
  have p0 (q : Perm 15) : pad q 0=0 := by
    apply Fin.ext
    exact join_left _ _ _ _ (by decide)
  let f (q : Perm 15) : {p : Perm 16 // atom p} :=
    ⟨(pad q).trans π,by
      intro a ha han hc
      have hv := (hc 0).mp ha
      change (π (pad q 0)).val < a at hv
      rw [p0,show (π 0).val=15 from hm] at hv
      omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have v := congrArg Subtype.val eq
    have same : pad a=pad b := by
      apply Equiv.ext; intro i
      exact π.injective (congrArg (fun q : Perm 16 => q i) v)
    exact (join_injective (by decide : 1 ≤ 16) same).2
  simpa only [Perm,Nat.card_perm,Nat.card_fin,atomCount] using Nat.card_le_card_of_injective f inj

private theorem low_weight {s : ℕ} (hs : 1024 ≤ s) :
    W (s+7) atomCount (1/(s:ℝ))  <  1 := by
  let z := 1/(s:ℝ)
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have zp : 0 < z := one_div_pos.mpr sp
  have zs : z*s=1 := by dsimp [z]; field_simp
  let f (i : ℕ) := (i.factorial:ℝ)*z^i
  have step_weight (i : ℕ) : f (i+1) = f i*((i+1:ℕ):ℝ)*z := by
    simp only [f,Nat.factorial_succ,Nat.cast_mul,pow_succ]; ring
  have mid {i : ℕ} (hi : 2 ≤ i) (hu : i ≤ s) : f i  ≤  2*z^2 := by
    induction i,hi using Nat.le_induction with
    | base => norm_num [f]
    | succ i hi ih =>
      rw [step_weight,mul_assoc]
      have ix : ((i+1:ℕ):ℝ)  ≤  s := by exact_mod_cast hu
      have h1 : ((i+1:ℕ):ℝ)*z  ≤  1 := by nlinarith [mul_le_mul_of_nonneg_right ix zp.le]
      have nf : 0 ≤ f i := by dsimp [f]; positivity
      exact (mul_le_of_le_one_right nf h1).trans (ih (by omega))
  have last (t : ℕ) (ht : t ≤ 7) : f (s+t)  ≤  (2*z^2)*2^t := by
    induction t with
    | zero => simpa using mid (i:=s) (by omega) (by omega)
    | succ t ih =>
      rw [←Nat.add_assoc,step_weight, mul_assoc, pow_succ (2:ℝ) t,←mul_assoc (2*z^2)]
      have ix : ((s+t+1:ℕ):ℝ)  ≤  2*s := by exact_mod_cast (show s+t+1 ≤ 2*s by omega)
      have h2 : ((s+t+1:ℕ):ℝ)*z  ≤  2 := by nlinarith [mul_le_mul_of_nonneg_right ix zp.le]
      exact mul_le_mul (ih (by omega)) h2 (by positivity) (by positivity)
  have fac {i : ℕ} (hi : 2 ≤ i) (hu : i ≤ s+7) : f i  ≤  256*z^2 := by
    by_cases hh : i ≤ s
    · nlinarith [mid hi hh,sq_nonneg z]
    · have e := last (i-s) (by omega)
      rw [show s+(i-s)=i by omega] at e
      have h7 : (2:ℝ)^(i-s) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2*z^2 by positivity)]
  have cap (i : Fin (s+7)) :
      (atomCount (i.val+1):ℝ)*z^(i.val+1)  ≤ 
        (if i.val=0 then z else 0)+256*z^2 := by
    have e := mul_le_mul_of_nonneg_right (show (atomCount (i.val+1):ℝ)  ≤  (i.val+1).factorial by exact_mod_cast atom_upper _) (pow_nonneg zp.le (i.val+1))
    split_ifs with hh
    · rw [hh] at e ⊢
      norm_num at e ⊢
      nlinarith [sq_nonneg z]
    · simpa only [zero_add] using e.trans (fac (by omega) (by have := i.isLt; omega))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap i)
  have e0 (i : Fin (s+7)) : (i.val=0)↔i=0 := by
    constructor <;> intro h
    · apply Fin.ext; simpa only [Fin.val_zero] using h
    · rw [h,Fin.val_zero]
  simp only [e0,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  apply lt_of_le_of_lt sum
  dsimp [z]
  field_simp
  push_cast
  have hs' : (1024:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith [sq_nonneg ((s:ℝ)-1024)]

theorem critical_root {s : ℕ} (hs : 1024 ≤ s) : ∃ z : ℝ, 1/(s:ℝ) ≤ z ∧ z < 1/5 ∧ W (s+7) atomCount z=1 := by
  have sp : (5:ℝ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
  have ab : (1:ℝ)/s  ≤  1/5 := one_div_le_one_div_of_le (by norm_num) sp
  have upper : 1  <  W (s+7) atomCount (1/5) := by
    let i : Fin (s+7) := ⟨15,by omega⟩
    have e := Finset.single_le_sum (f:=fun j : Fin (s+7) => (atomCount (j.val+1):ℝ)*(1/5)^(j.val+1))
      (fun _ _ => by positivity) (Finset.mem_univ i)
    apply lt_of_lt_of_le _ e
    change 1  <  (atomCount 16:ℝ)*(1/5)^16
    have q : ((15:ℕ).factorial:ℝ) ≤ atomCount 16 := by exact_mod_cast atom_16
    norm_num [Nat.factorial] at q ⊢
    have q' : (1307674368000:ℝ) ≤ atomCount 16 := by exact_mod_cast q
    linarith
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ab (continuous_W (s+7) atomCount).continuousOn ⟨(low_weight hs).le,upper.le⟩
  refine ⟨z,hz.1,lt_of_le_of_ne hz.2 ?_,he⟩
  rintro rfl
  linarith

end
end VatterCritical

noncomputable section
namespace VatterLayers
open VatterRange VatterSkew VatterBlocks Filter
open scoped Topology BigOperators

abbrev Family := (n : ℕ) → Set (Perm n)
abbrev cls (A : Family) (L : ℕ) := skewFamily A (bounded L)
private def represents (A : Family) (L : ℕ) {n} (π : Perm n) (k : ℕ) : Prop :=
  ∃ h : k  ≤  n, ∃ p ∈ A k, ∃ q ∈ bounded L (n-k), π=skew h p q
private def size {A : Family} {L n} (p : cls A L n) : ℕ := by
  classical
  exact Nat.find (show ∃ k, represents A L p.val k from p.property)
private theorem size_spec {A : Family} {L n} (p : cls A L n) : represents A L p.val (size p) := by
  classical
  exact Nat.find_spec (show ∃ k, represents A L p.val k from p.property)
private theorem size_le {A : Family} {L n k} (p : cls A L n) (h : represents A L p.val k) : size p  ≤  k := by
  classical
  exact Nat.find_min' (show ∃ k, represents A L p.val k from p.property) h
private theorem size_long {A : Family} {L n k} (hL : 0 < L) (p : cls A L n)
    (h : represents A L p.val k) (hl : 2*L  ≤  n-k) : size p=k := by
  have hm := size_le p h
  obtain ⟨hk,u,hu,v,hv,eq⟩ := h
  obtain ⟨hj,u',hu',v',hv',eq'⟩ := size_spec p
  exact skew_cut_unique hj hk u' v' u v hv' hv (by omega) hl hL (eq'.symm.trans eq)

abbrev Selected (A : Family) (L n : ℕ) (P : Perm n → Prop) := {p : cls A L n // P p.val}
def Layer (A : Family) (L n k : ℕ) (P : Perm n → Prop) :=
  {p : Selected A L n P // size p.val=k}
private def slot {A : Family} {L n} {P : Perm n → Prop} (p : Selected A L n P) : Fin (n+1) :=
  ⟨size p.val,by obtain ⟨h,_⟩ := size_spec p.val; omega⟩

theorem by_size (A : Family) (L n : ℕ) (P : Perm n → Prop) :
    Nat.card (Selected A L n P) = ∑ k : Fin (n+1), Nat.card (Layer A L n k.val P) := by
  classical
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (@slot A L n P)),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => Fin.ext_iff)

private theorem skew_inj {n k} (h : k ≤ n) {p p' : Perm k} {q q' : Perm (n-k)}
    (e : skew h p q=skew h p' q') : p=p' ∧ q=q' := by
  have v := congrArg VatterSkew.flip e
  simp only [skew,VatterSkew.flip_flip] at v
  obtain ⟨a,b⟩ := join_injective h v
  exact ⟨by simpa using congrArg VatterSkew.flip a,by simpa using congrArg VatterSkew.flip b⟩

private abbrev Pair (A : Family) (L n k : ℕ) := A k × bounded L (n-k)
private def PairWhere (A : Family) (L n k : ℕ) (h : k ≤ n) (P : Perm n → Prop) :=
  {v : Pair A L n k // P (skew h v.1.val v.2.val)}
private theorem pair_eq {A : Family} {L n k} (h : k ≤ n) (u v : Pair A L n k)
    (e : skew h u.1.val u.2.val=skew h v.1.val v.2.val) : u=v := by
  obtain ⟨a,b⟩ := skew_inj h e
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)
private theorem factor_exists {A : Family} {L n k} {P : Perm n → Prop}
    (p : Layer A L n k P) (h : k ≤ n) : ∃ t : PairWhere A L n k h P,
    skew h t.val.1.val t.val.2.val=p.val.val.val := by
  have he := size_spec p.val.val
  rw [p.property] at he
  obtain ⟨_,a,ha,b,hb,e⟩ := he
  exact ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),e ▸ p.val.property⟩,e.symm⟩

theorem layer_le {A : Family} {L n k} {P : Perm n → Prop} (h : k ≤ n) :
    Nat.card (Layer A L n k P)  ≤  Nat.card (A k)*blockCount L (n-k) := by
  classical
  let f (p : Layer A L n k P) := (factor_exists p h).choose.val
  have hf : Function.Injective f := by
    intro p q e
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact (factor_exists p h).choose_spec.symm.trans
      ((congrArg (fun t : Pair A L n k => skew h t.1.val t.2.val) e).trans (factor_exists q h).choose_spec)
  simpa [Pair,blockCount,Nat.card_prod] using Nat.card_le_card_of_injective f hf

private def goodEquiv {A : Family} {L n k} {P : Perm n → Prop} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) :
    Layer A L n k P ≃ PairWhere A L n k h P := by
  classical
  let f (p : Layer A L n k P) := (factor_exists p h).choose
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact (factor_exists p h).choose_spec.symm.trans
      ((congrArg (fun t : PairWhere A L n k h P => skew h t.val.1.val t.val.2.val) e).trans (factor_exists q h).choose_spec)
  · intro t
    let π := skew h t.val.1.val t.val.2.val
    have rep : represents A L π k := ⟨h,_,t.val.1.property,_,t.val.2.property,rfl⟩
    let v : cls A L n := ⟨π,k,rep⟩
    let p : Layer A L n k P := ⟨⟨v,t.property⟩,size_long hL v rep hl⟩
    refine ⟨p,Subtype.ext (pair_eq h _ _ ?_)⟩
    exact (factor_exists p h).choose_spec

theorem exact_all {A : Family} {L n k} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) :
    Nat.card (Layer A L n k (fun _ => True))=Nat.card (A k)*blockCount L (n-k) := by
  rw [Nat.card_congr (goodEquiv (A:=A) (P:=fun _ => True) hL h hl)]
  change Nat.card {v : A k × bounded L (n-k) // True}=_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),Nat.card_prod]
  rfl

theorem exact_moving {A : Family} {L n k} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) (hk : k ≤ n-k) :
    Nat.card (Layer A L n k isDer)=Nat.card (A k)*Nat.card (SafeBlocks L k (n-k)) := by
  rw [Nat.card_congr (goodEquiv (A:=A) (P:=isDer) hL h hl)]
  rw [←Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun t => (t.val.1,⟨t.val.2.val,t.val.2.property,(skew_der_iff h hk _ _).mp t.property⟩)
    invFun := fun t => ⟨(t.1,⟨t.2.val,t.2.property.1⟩),(skew_der_iff h hk _ _).mpr t.2.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem safe_all {L n k} (h : L ≤ k) :
    Nat.card (SafeBlocks L k n)=blockCount L n := by
  apply Nat.card_congr
  exact {
    toFun := fun t => ⟨t.val,t.property.1⟩
    invFun := fun t => ⟨t.val,t.property,fun i eq => by have := (bounded_displacement t.property i).1; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end VatterLayers
end

noncomputable section
namespace VatterLayers
open VatterRange VatterBlocks VatterCritical Filter
open scoped BigOperators Topology

def wt (A : Family) (z : ℝ) (k : ℕ) : ℝ := (Nat.card (A k):ℝ)*z^k
private def layerMass (A : Family) (L n k : ℕ) (z : ℝ) (P : Perm n → Prop) : ℝ :=
  if k ≤ n then (Nat.card (Layer A L n k P):ℝ)*z^n else 0

private theorem totalMass {A : Family} {L n : ℕ} {P : Perm n → Prop} (z : ℝ) :
    ∑' k, layerMass A L n k z P = (Nat.card (Selected A L n P):ℝ)*z^n := by
  classical
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun k hk => by
    rw [Finset.mem_range] at hk; simp [layerMass,show ¬k ≤ n by omega])]
  rw [by_size,Nat.cast_sum,Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k => (Nat.card (Layer A L n k P):ℝ)*z^n)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [layerMass,show i ≤ n by have := Finset.mem_range.mp hi; omega]

private theorem scaled {A : Family} {z : ℝ} {n k} (f : ℕ → ℕ) (h : k ≤ n) :
    ((Nat.card (A k)*f (n-k):ℕ):ℝ)*z^n=wt A z k*((f (n-k):ℝ)*z^(n-k)) := by
  rw [Nat.cast_mul, show z^n=z^k*z^(n-k) by rw [←pow_add]; congr 1; omega]
  unfold wt
  ring

/-- For any summable left class, the limiting derangement probability is
the fraction of its critical weight at sizes at least the block bound. -/
theorem skew_limit {A : Family} {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z)
    (root : W L atomCount z=1) (hs : Summable (wt A z))
    (hpos : (∑' k, wt A z k)≠0) :
    Tendsto (proportion (cls A L)) atTop
      (𝓝 ((∑' k, if L ≤ k then wt A z k else 0)/(∑' k, wt A z k))) := by
  classical
  obtain ⟨c,hc,lim⟩ := normalized_count hL hz root
  obtain ⟨U,hU⟩ := lim.bddAbove_range
  let allMass (n k : ℕ) := layerMass A L n k z (fun _ => True)
  let moveMass (n k : ℕ) := layerMass A L n k z isDer
  have ht (k : ℕ) : Tendsto (allMass · k) atTop (𝓝 (wt A z k*c)) := by
    apply ((lim.comp (tendsto_sub_atTop_nat k)).const_mul (wt A z k)).congr'
    filter_upwards [eventually_ge_atTop (k+2*L)] with n hn
    dsimp [allMass,layerMass,Function.comp_def]
    rw [if_pos (by omega),exact_all hL (by omega) (by omega),scaled (f:=blockCount L) (by omega)]
  have hm (k : ℕ) : Tendsto (moveMass · k) atTop (𝓝 ((if L ≤ k then wt A z k else 0)*c)) := by
    by_cases hk : L ≤ k
    · rw [if_pos hk]
      apply ((lim.comp (tendsto_sub_atTop_nat k)).const_mul (wt A z k)).congr'
      filter_upwards [eventually_ge_atTop (k+2*L+k)] with n hn
      dsimp [moveMass,layerMass,Function.comp_def]
      rw [if_pos (by omega),exact_moving hL (by omega) (by omega) (by omega),safe_all hk,
        scaled (f:=blockCount L) (by omega)]
    · rw [if_neg hk,zero_mul,←mul_zero (wt A z k)]
      apply (((normalized_avoid hL (lt_of_not_ge hk) hz root).comp (tendsto_sub_atTop_nat k)).const_mul _).congr'
      filter_upwards [eventually_ge_atTop (k+2*L+k)] with n hn
      dsimp [moveMass,layerMass,Function.comp_def]
      rw [if_pos (by omega),exact_moving hL (by omega) (by omega) (by omega),
        scaled (f:=fun i => Nat.card (SafeBlocks L k i)) (by omega)]
  have ub (n k : ℕ) (P : Perm n → Prop) : ‖layerMass A L n k z P‖  ≤  wt A z k*U := by
    have pos : 0 ≤ wt A z k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le _)
    have CU (i : ℕ) : (blockCount L i:ℝ)*z^i  ≤  U := hU (Set.mem_range_self i)
    have Upos : 0 ≤ U := (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le 0)).trans (CU 0)
    by_cases hk : k ≤ n
    · rw [layerMass,if_pos hk,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc _  ≤  ((Nat.card (A k)*blockCount L (n-k):ℕ):ℝ)*z^n :=
               mul_le_mul_of_nonneg_right (by exact_mod_cast layer_le (P:=P) hk) (pow_nonneg hz.le _)
           _ = _ := scaled _ hk
           _  ≤  _ := mul_le_mul_of_nonneg_left (CU _) pos
    · simpa [layerMass,hk] using mul_nonneg pos Upos
  have q := VatterWeight.transfer (hs.mul_right U) ht hm
    (Eventually.of_forall (fun n k => ub n k (fun _ => True)))
    (Eventually.of_forall (fun n k => ub n k isDer))
    (by rw [tsum_mul_right]; exact mul_ne_zero hpos hc.ne')
  simp only [tsum_mul_right,mul_div_mul_right _ _ hc.ne'] at q
  apply q.congr'
  filter_upwards with n
  change (∑' k,layerMass A L n k z isDer)/(∑' k,layerMass A L n k z (fun _ => True))=_
  rw [totalMass,totalMass,mul_div_mul_right _ _ (pow_ne_zero n hz.ne')]
  unfold proportion
  congr 1
  · congr 1
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  · congr 1
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

end VatterLayers
end

noncomputable section
namespace VatterSupply
open VatterBlocks VatterRange VatterFork VatterCritical Filter
open scoped BigOperators Topology

theorem base_upper (J n : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/5) :
    (Nat.card (base J n):ℝ)*z^n  ≤  (4/5:ℝ)^n := by
  calc _  ≤  (4:ℝ)^n*z^n := mul_le_mul_of_nonneg_right (by exact_mod_cast base_card J n) (pow_nonneg hz _)
       _ = (4*z)^n := (mul_pow _ _ _).symm
       _  ≤  _ := pow_le_pow_left₀ (by positivity) (by linarith) _

theorem divergent {L N J : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/5)
    (root : W L atomCount z=1) :
    Tendsto (fun k => ∑ i ∈ Finset.range k, (added J (bounded L) (N+i):ℝ)*z^i) atTop atTop := by
  obtain ⟨c,hc,lim⟩ := normalized_count hL hz root
  have b0 : Tendsto (fun n => (Nat.card (base J n):ℝ)*z^n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => base_upper J n hz.le hz')
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have dif := lim.sub b0
  rw [sub_zero] at dif
  have inc (n : ℕ) : (blockCount L n:ℝ)  ≤  Nat.card (base J n)+(added J (bounded L) n:ℝ) := by
    have eq := VatterFork.union_count (base J n) (bounded L n)
    have le := Nat.card_le_card_of_injective (fun x : bounded L n =>
      (⟨x.val,Or.inr x.property⟩ : (base J n ∪ bounded L n : Set (Perm n)))) (fun _ _ h => Subtype.ext (congrArg (fun y : (base J n ∪ bounded L n : Set (Perm n)) => y.val) h))
    rw [eq] at le
    exact_mod_cast le
  have eventual : ∀ᶠ i : ℕ in atTop, c/2  ≤  (added J (bounded L) (N+i):ℝ)*z^i := by
    have d := (dif.eventually (lt_mem_nhds (show c/2 < c by linarith)))
    rw [Filter.eventually_atTop] at d ⊢
    obtain ⟨K,hK⟩ := d
    refine ⟨K,fun i hi => ?_⟩
    have e := hK (N+i) (by omega)
    change c/2 < (blockCount L (N+i):ℝ)*z^(N+i)-(Nat.card (base J (N+i)):ℝ)*z^(N+i) at e
    have b := mul_le_mul_of_nonneg_right (inc (N+i)) (pow_nonneg hz.le (N+i))
    have p : z^(N+i)  ≤  z^i := pow_le_pow_of_le_one hz.le (by linarith) (by omega)
    have d' := mul_le_mul_of_nonneg_left p (show 0 ≤ (added J (bounded L) (N+i):ℝ) by positivity)
    linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventual
  let g (i : ℕ) := (added J (bounded L) (N+i):ℝ)*z^i
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨v,hv⟩ := exists_nat_gt (M/(c/2))
  filter_upwards [eventually_ge_atTop (K+v)] with n hn
  have b := Finset.sum_le_sum (s:=Finset.range (n-K)) (fun j _ => hK (K+j) (by omega))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  change M ≤ ∑ i ∈ Finset.range n, g i
  rw [show n=K+(n-K) by omega,Finset.sum_range_add]
  have init : 0 ≤ ∑ i ∈ Finset.range K, g i := Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity)
  have ve' : (v:ℝ)  ≤  ((n-K:ℕ):ℝ) := by exact_mod_cast (show v ≤ n-K by omega)
  have vv := (div_lt_iff₀ (show 0 < c/2 by linarith)).mp hv
  change ((n-K:ℕ):ℝ)*(c/2)  ≤  ∑ i ∈ Finset.range (n-K), g (K+i) at b
  linarith [mul_le_mul_of_nonneg_right ve' (show 0 ≤ c/2 by linarith)]

end VatterSupply
end

/-! **All attainable limiting derangement probabilities.**
Hrishikesh Huilgolkar, with AI assistance in Lean formalization.
This resolves the attainable-values follow-up to Vincent Vatter's
Question 4.3, not the classification of classes for which the limit exists. -/
noncomputable section
namespace VatterRange
open VatterBlocks VatterFork VatterLayers VatterSupply VatterCritical Filter
open scoped Topology BigOperators

private theorem interior {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      Tendsto (proportion C) atTop (𝓝 p) := by
  classical
  have op : 0 < 1-p := by linarith
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num : (4:ℝ)/5 < 1)).eventually (gt_mem_nhds (show 0 < (p/(1-p))/5 by positivity))
  obtain ⟨s,hs,hs'⟩ := (small.and (eventually_ge_atTop 1024)).exists
  let L := s+7
  have hL : 0 < L := by dsimp [L]; omega
  obtain ⟨z,hz0,hz1,root⟩ := critical_root hs'
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hz := (one_div_pos.mpr sp).trans_le hz0
  have hzlt : z < 1 := by linarith
  have overlap : 1 ≤ z*(((s+1:ℕ):ℝ)/(1-z)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    have a := (div_le_iff₀ sp).mp hz0
    push_cast
    nlinarith
  let T := bounded L
  let initialMass (i : ℕ) := (Nat.card (base s i ∪ T i : Set (Perm i)):ℝ)*z^i
  let Q := ∑ i ∈ Finset.range L, initialMass i
  have bzero : 0 < Nat.card (base s 0 ∪ T 0 : Set (Perm 0)) := by
    obtain ⟨u⟩ := (Nat.card_pos_iff.mp (count_pos (n:=0) hL)).1
    have : Nonempty (base s 0 ∪ T 0 : Set (Perm 0)) := ⟨u.val,Or.inr u.property⟩
    exact Nat.card_pos
  have oneQ : 1 ≤ Q := by
    have v := Finset.single_le_sum (f:=initialMass) (fun _ _ => by dsimp [initialMass]; positivity)
      (Finset.mem_range.mpr hL)
    apply le_trans _ v
    simpa only [initialMass,pow_zero,mul_one,Nat.one_le_cast] using (show 1 ≤ Nat.card (base s 0 ∪ T 0 : Set (Perm 0)) by omega)
  let B (i : ℕ) := (Nat.card (base s (L+i)):ℝ)*z^(L+i)
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (4:ℝ)/5 < 1)).mul_left ((4/5:ℝ)^L)
  have bLe (i : ℕ) : B i  ≤  (4/5:ℝ)^L*(4/5:ℝ)^i := by
    rw [←pow_add]
    exact base_upper s (L+i) hz.le hz1.le
  have bs : Summable B := Summable.of_nonneg_of_le (fun _ => by dsimp [B]; positivity) bLe geom.summable
  have bSmall : (∑' i, B i)  ≤  p/(1-p) := by
    have e := bs.tsum_le_tsum bLe geom.summable
    rw [geom.tsum_eq] at e
    norm_num at e
    have v : (4/5:ℝ)^L  ≤  (4/5:ℝ)^s := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [L]; omega)
    linarith
  let target := Q*p/(1-p)
  have bp : (∑' i,B i) ≤ target := bSmall.trans (by
    dsimp [target]
    exact div_le_div_of_nonneg_right (by nlinarith) op.le)
  let x := (target-∑' i,B i)/z^L
  have xp : 0 ≤ x := div_nonneg (sub_nonneg.mpr bp) (pow_nonneg hz.le _)
  obtain ⟨A,hA,eqA,_,hExtra⟩ := arbitrary_tail_weight s L (by rfl) T (bounded_closed _) hz hzlt overlap
    (divergent (N:=L) (J:=s) hL hz hz1.le root) x xp
  have tail : HasSum (fun i => wt A z (L+i)) target := by
    have e := (hExtra.mul_left (z^L)).add bs.hasSum
    have he : z^L*x+(∑' i,B i)=target := by dsimp [x]; field_simp; ring
    rw [he] at e
    apply e.congr_fun
    intro i
    dsimp [B,wt]
    rw [pow_add]; ring
  have pre : ∑ i ∈ Finset.range L, wt A z i = Q := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [wt,initialMass,eqA i (Finset.mem_range.mp hi)]
  have full : HasSum (wt A z) (target+Q) := by
    rw [←pre]
    exact (hasSum_nat_add_iff L).mp (by simpa only [Nat.add_comm] using tail)
  have keep : HasSum (fun k => if L ≤ k then wt A z k else 0) target := by
    have he : ∑ k ∈ Finset.range L, (if L ≤ k then wt A z k else 0)=0 := Finset.sum_eq_zero
      (fun k hk => if_neg (not_le.mpr (Finset.mem_range.mp hk)))
    have ht : HasSum (fun k : ℕ => if L ≤ k+L then wt A z (k+L) else 0) target := by
      simpa only [Nat.le_add_left,if_true,Nat.add_comm] using tail
    have e := (hasSum_nat_add_iff (f:=fun k => if L ≤ k then wt A z k else 0) L).mp ht
    simpa only [he,add_zero] using e
  have qp : 0 < Q := by linarith
  have tp : 0 < target := div_pos (mul_pos qp hp) op
  have den : (∑' k,wt A z k)≠0 := full.tsum_eq.trans_ne (add_pos tp qp).ne'
  have mass := skew_limit hL hz root full.summable den
  rw [keep.tsum_eq,full.tsum_eq] at mass
  have ratio : target/(target+Q)=p := by
    dsimp [target]
    field_simp
    ring
  rw [ratio] at mass
  refine ⟨cls A L,VatterSkew.skewFamily_closed hA (bounded_closed _),?_,mass⟩
  intro n
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp bzero).1
  have a0 : u.val ∈ A 0 := by rw [eqA 0 hL]; exact u.property
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp (count_pos (n:=n-0) hL)).1
  exact ⟨VatterSkew.skew (Nat.zero_le n) u.val v.val,0,Nat.zero_le n,u.val,a0,v.val,v.property,rfl⟩

/-- Exactly the reals in [0,1] are limiting derangement proportions, for hereditary
sets with a nonempty finite slice at every length. -/
theorem attainable_iff (p : ℝ) : p ∈ Set.Icc (0:ℝ) 1 ↔
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      Tendsto (proportion C) atTop (𝓝 p) := by
  classical
  constructor
  · rintro ⟨h,h'⟩
    rcases h.eq_or_lt with rfl|hp
    · exact ⟨identities,identities_closed,fun n => ⟨Equiv.refl _,rfl⟩,limit_zero⟩
    rcases h'.eq_or_lt with rfl|hp'
    · exact ⟨rotations,rotations_closed,fun n => ⟨Equiv.refl _,0,Or.inl rfl⟩,limit_one⟩
    exact interior hp hp'
  · rintro ⟨C,_,hn,ht⟩
    apply isClosed_Icc.mem_of_tendsto ht
    filter_upwards with n
    have : Nonempty (C n) := Set.nonempty_coe_sort.mpr (hn n)
    have den : 0 < (Nat.card (C n):ℝ) := by exact_mod_cast (Nat.card_pos (α:=C n))
    have le := Nat.card_le_card_of_injective
      (fun p : {π : Perm n // π∈C n ∧ isDer π} => (⟨p.val,p.property.1⟩ : C n))
      (fun _ _ h => Subtype.ext (congrArg (fun v : C n => v.val) h))
    exact ⟨div_nonneg (Nat.cast_nonneg _) den.le,(div_le_one den).mpr (by exact_mod_cast le)⟩

end VatterRange
end

theorem OMA.solution : type_of% @OMA.S_vatter_attainable_derangement_limits.main := VatterRange.attainable_iff
