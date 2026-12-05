import OMAStatements.S_laudone_final_singleton_cyclic_permutations
import Mathlib

/-! Hrishikesh Huilgolkar, with AI assistance. Complete proof of both
clauses of Robert Laudone's Question 4.13 on final-singleton cyclic
permutations avoiding 132 and 213. The rise encoding and the two
involutions follow Huang, Discrete Mathematics 342 (2019), §§2,4.
This file includes all positive binary-cut certificates and their proofs.
https://arxiv.org/html/2607.21466v1#S4.SS1
https://doi.org/10.1016/j.disc.2019.02.011 -/

section

/-! The parity input for folded collars. A transitive product of two
involutions gives a connected union of two matchings. Its total number
of unmatched sites is at most two. This is the matching-graph argument
underlying Huang's odd-block constraint. -/

namespace CyclicEndpoints.Matching
open Equiv SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private def graph (u v : Perm V) (hu : Function.Involutive u) (hv : Function.Involutive v) :
    SimpleGraph V where
  Adj x y := x≠y ∧ (u x=y ∨ v x=y)
  symm := ⟨fun x _y h => ⟨h.1.symm,h.2.elim (fun e => Or.inl (e ▸ hu x)) (fun e => Or.inr (e ▸ hv x))⟩⟩
  loopless := ⟨fun _x e => e.1 rfl⟩

omit [DecidableEq V] in
private theorem connected [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) : (graph u v hu hv).Connected := by
  let G := graph u v hu hv
  have reachU (x : V) : G.Reachable x (u x) := by
    rcases eq_or_ne x (u x) with h|h
    · rw [h.symm]
    · exact (show G.Adj x (u x) from ⟨h,Or.inl rfl⟩).reachable
  have reachV (x : V) : G.Reachable x (v x) := by
    rcases eq_or_ne x (v x) with h|h
    · rw [h.symm]
    · exact (show G.Adj x (v x) from ⟨h,Or.inr rfl⟩).reachable
  constructor
  intro x y
  obtain ⟨n,rfl⟩ := (one x y).exists_nat_pow_eq
  induction n with
  | zero => exact Reachable.rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,Perm.mul_apply]
    exact ih.trans ((reachV _).trans (reachU _))

/-- The total counts multiplicity, so a site fixed by both involutions
contributes twice. -/
theorem fixed_sum_le_two [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) :
    (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card ≤ 2 := by
  classical
  let G := graph u v hu hv
  have conn := connected u v hu hv one
  change G.Connected at conn
  have ed := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←G.edgeFinset_card] at ed
  have degree (x : V) : G.degree x + (if u x=x then 1 else 0) + (if v x=x then 1 else 0) ≤ 2 := by
    let U : Finset V := if u x=x then ∅ else {u x}
    let W : Finset V := if v x=x then ∅ else {v x}
    have sub : G.neighborFinset x ⊆ U ∪ W := by
      intro y hy
      obtain ⟨ne,s⟩ : x≠y ∧ (u x=y ∨ v x=y) := (G.mem_neighborFinset _ _).mp hy
      rcases s with h|h
      · exact Finset.mem_union_left _ (by simp [U,h,ne.symm])
      · exact Finset.mem_union_right _ (by simp [W,h,ne.symm])
    have H := (Finset.card_le_card sub).trans (Finset.card_union_le U W)
    rw [G.card_neighborFinset_eq_degree] at H
    by_cases x₁ : u x = x <;> by_cases x₂ : v x = x <;> simp [U,W,x₁,x₂] at H ⊢ <;> omega
  have T := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => degree x)
  have H := G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,smul_eq_mul] at T
  rw [H] at T
  change 2*G.edgeFinset.card + (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card ≤ Fintype.card V * 2 at T
  omega

/-- A full alternating path has exactly two unmatched sites counted with
multiplicity. The sign of a full cycle rules out a union of two fixed-free
matchings; support parity rules out exactly one unmatched site. -/
theorem fixed_sum_eq_two [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) :
    (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card = 2 := by
  classical
  let N := Fintype.card V
  let fixed (f : Perm V) := (Finset.univ.filter (fun x => f x=x)).card
  have partition (f : Perm V) : fixed f + f.support.card = N := by
    have eq : Finset.univ.filter (fun x => f x=x) = f.supportᶜ := by ext; simp
    simp [fixed,eq,N]
  have powU : u^2=1 := Equiv.ext (fun x => hu x)
  have powV : v^2=1 := Equiv.ext (fun x => hv x)
  obtain ⟨a,ha⟩ := Perm.two_dvd_card_support powU
  obtain ⟨b,hb⟩ := Perm.two_dvd_card_support powV
  have U := partition u
  have W := partition v
  have bound : fixed u+fixed v≤2 := fixed_sum_le_two u v hu hv one
  change fixed u+fixed v=2
  by_contra ne
  have fu : fixed u=0 := by omega
  have fv : fixed v=0 := by omega
  have even : Even N := ⟨a,by omega⟩
  have pos : 0<N := Fintype.card_pos
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by change 1<N; omega)
  have fixedfree (x : V) : (u*v) x≠x := by
    intro e
    obtain ⟨y,ne⟩ := exists_ne x
    exact ne ((one x y).eq_of_left e).symm
  have full : (u*v).support = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => Perm.mem_support.mpr (fixedfree x))
  let x : V := Classical.choice inferInstance
  have cy : (u*v).IsCycle := ⟨x,fixedfree x,fun {y} _ => one x y⟩
  have signP := cy.sign
  rw [full,Finset.card_univ,show Fintype.card V=N from rfl,even.neg_one_pow] at signP
  have countF (f : Perm V) : Fintype.card (Function.fixedPoints f) = fixed f := by
    rw [f.card_fixedPoints,f.sum_cycleType]
    have := partition f
    change N-f.support.card = fixed f
    omega
  rw [map_mul,Perm.sign_of_pow_two_eq_one powU,Perm.sign_of_pow_two_eq_one powV,
    countF u,countF v,fu,fv,Nat.sub_zero,←pow_add, (Even.add_self _).neg_one_pow] at signP
  norm_num at signP

end CyclicEndpoints.Matching

end

section

/-! An isolated two-row segment of a folded one-orbit permutation. The
two end sites are the only exceptions to the local edge relations; the
restriction inherits transitivity. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {A B : Type*} [Fintype A] [Fintype B]

private theorem fixed_mod_two {X : Type*} [Fintype X] [DecidableEq X]
    (f : Perm X) (invol : Function.Involutive f) :
    (Finset.univ.filter (fun i => f i=i)).card%2 = Fintype.card X%2 := by
  have power : f^2=1 := Equiv.ext (fun i => invol i)
  obtain ⟨k,hk⟩ := Perm.two_dvd_card_support power
  have same : Finset.univ.filter (fun i => f i=i) = f.supportᶜ := by ext; simp
  have count := Finset.card_compl_add_card f.support
  rw [same]
  omega

omit [Fintype A] in
private theorem orbit_edges (u v : Perm A) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (a : A) (fixed : u a=a) :
    (∀ i, (u*v).SameCycle a (u i) ↔ (u*v).SameCycle a i) ∧
    (∀ i, (u*v).SameCycle a (v i) ↔ (u*v).SameCycle a i) := by
  have iu : u⁻¹=u := Equiv.ext (fun i => u.injective (by simpa using (hu i).symm))
  have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
  have ex : u*(u*v)*u⁻¹=(u*v)⁻¹ := by
    rw [mul_inv_rev,iv,iu,←mul_assoc,show u*u=1 from Equiv.ext hu,one_mul]
  have turn {i : A} (good : (u*v).SameCycle a i) : (u*v).SameCycle a (u i) := by
    have h := good.conj (g:=u)
    rwa [ex,fixed,Perm.sameCycle_inv] at h
  have U (i : A) : (u*v).SameCycle a (u i) ↔ (u*v).SameCycle a i :=
    ⟨fun h => hu i ▸ turn h,turn⟩
  refine ⟨U,fun i => ?_⟩
  have eq : v i = u ((u*v) i) := (hu (v i)).symm
  rw [eq,U,Perm.sameCycle_apply_right]

/-- The exceptional sites at opposite ends belong to the same orbit.
Restrict both involutions to the orbit of the first endpoint. Its parity
is odd because the first involution has exactly one fixed site there. -/
private theorem endpoints_together (u v : Perm A) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (a b : A) (ua : ∀ i, u i=i ↔ i=a)
    (vb : ∀ i, v i=i ↔ i=b) : (u*v).SameCycle a b := by
  classical
  let S := {i : A // (u*v).SameCycle a i}
  obtain ⟨U,V⟩ := orbit_edges u v hu hv a ((ua a).mpr rfl)
  let g (x : S) : S := ⟨u x,(U x).mpr x.property⟩
  let t (x : S) : S := ⟨v x,(V x).mpr x.property⟩
  have gu : Function.Involutive g := fun x => Subtype.ext (hu x)
  have tv : Function.Involutive t := fun x => Subtype.ext (hv x)
  let ug := gu.toPerm _
  let vt := tv.toPerm _
  let a' : S := ⟨a,Perm.SameCycle.refl _ _⟩
  have su : Finset.univ.filter (fun x : S => ug x=x) = {a'} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact (Subtype.ext_iff.trans (ua x)).trans Subtype.ext_iff.symm
  by_contra nb
  have sv : Finset.univ.filter (fun x : S => vt x=x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : v x.val=x.val := congrArg Subtype.val (Finset.mem_filter.mp hx).2
    exact nb ((vb x).mp hx' ▸ x.property)
  have one := fixed_mod_two ug gu
  have zero := fixed_mod_two vt tv
  rw [su,Finset.card_singleton] at one
  rw [sv,Finset.card_empty] at zero
  omega

/-- Let the global involution J pair two disjoint rows. Away from their
two indicated endpoints the other global involution K acts inside each
row by the indicated local involution. If J*K is one orbit and each local
involution has just its indicated fixed point, the local product is one orbit. -/
theorem segment_transitive (J K : Perm B) (globalOrbit : ∀ x y, (J*K).SameCycle x y)
    (left right : A ↪ B) (apart : ∀ x y, left x ≠ right y)
    (exchangeL : ∀ i, J (left i)=right i) (exchangeR : ∀ i, J (right i)=left i)
    (u v : Perm A) (hu : Function.Involutive u) (hv : Function.Involutive v)
    (a b : A) (ua : ∀ i, u i=i ↔ i=a) (vb : ∀ i, v i=i ↔ i=b)
    (leftStep : ∀ i, i≠a → K (left i)=left (u i))
    (rightStep : ∀ i, i≠b → K (right i)=right (v i)) :
    ∀ i j, (u*v).SameCycle i j := by
  let good (i : A) := (u*v).SameCycle a i
  have start : good a := Perm.SameCycle.refl _ _
  have finish : good b := endpoints_together u v hu hv a b ua vb
  obtain ⟨U,V⟩ := orbit_edges u v hu hv a ((ua a).mpr rfl)
  let bad (y : B) := ∃ i, ¬good i ∧ (left i=y ∨ right i=y)
  have step {y : B} (badY : bad y) : bad ((J*K) y) := by
    obtain ⟨i,ne,h|h⟩ := badY
    · subst y
      exact ⟨u i,mt (U i).mp ne,Or.inr (by
        rw [Perm.mul_apply,leftStep i (fun e => ne (e.symm ▸ start)),exchangeL])⟩
    · subst y
      exact ⟨v i,mt (V i).mp ne,Or.inl (by
        rw [Perm.mul_apply,rightStep i (fun e => ne (e.symm ▸ finish)),exchangeR])⟩
  have all (i : A) : good i := by
    by_contra ng
    obtain ⟨n,hn⟩ := (globalOrbit (left i) (left a)).exists_nat_pow_eq
    have each (j : ℕ) : bad (((J*K)^j) (left i)) := by
      induction j with
      | zero => exact ⟨i,ng,Or.inl rfl⟩
      | succ j ih => rw [pow_succ',Perm.mul_apply]; exact step ih
    obtain ⟨z,nz,h|h⟩ : bad (left a) := hn ▸ each n
    · exact nz (left.injective h ▸ start)
    · exact (apart _ _ h.symm).elim
  exact fun i j => (all i).symm.trans (all j)

end CyclicEndpoints.Fold

end

section

/-! Genuine permutation counts for Question 4.13 of Robert Laudone,
https://arxiv.org/html/2607.21466v1#S4.SS1. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints
open Equiv
variable {n : ℕ}

/-- The two forbidden triples, written as inequalities in the one-line word. -/
def Avoids (p : Perm (Fin n)) : Prop := ∀ i j k, i < j → j < k →
  ¬ (p i < p k ∧ p k < p j) ∧ ¬ (p j < p i ∧ p i < p k)

/-- The orbit is the entire ground set, so fixed points outside the cycle
are excluded. -/
def Eligible (p : Perm (Fin n)) : Prop := Avoids p ∧ ∀ i j, p.SameCycle i j

theorem avoids_inverse {p : Perm (Fin n)} (h : Avoids p) : Avoids p⁻¹ := by
  intro i j k hij hjk
  constructor
  · rintro ⟨hik,hkj⟩
    have H := (h _ _ _ hik hkj).1
    exact H (by simpa using And.intro hij hjk)
  · rintro ⟨hji,hik⟩
    have H := (h _ _ _ hji hik).2
    exact H (by simpa using And.intro hij hjk)

theorem eligible_inverse (p : Perm (Fin n)) : Eligible p⁻¹ ↔ Eligible p := by
  have aux {f : Perm (Fin n)} (h : Eligible f) : Eligible f⁻¹ :=
    ⟨avoids_inverse h.1,fun i j => (h.2 i j).inv⟩
  exact ⟨fun h => by simpa using aux h,aux⟩

noncomputable def total (n : ℕ) : Finset (Perm (Fin n)) := by
  classical exact Finset.univ.filter Eligible

/-- First block has length one precisely when the first value is the largest. -/
noncomputable def initial (m : ℕ) : Finset (Perm (Fin (m+1))) :=
  (total (m+1)).filter (fun p => p 0 = Fin.last m)

/-- Last block has length one precisely when the last value is the smallest. -/
noncomputable def finalBlock (m : ℕ) : Finset (Perm (Fin (m+1))) :=
  (total (m+1)).filter (fun p => p (Fin.last m) = 0)

@[simp] theorem mem_total (p : Perm (Fin n)) : p ∈ total n ↔ Eligible p := by
  classical simp [total]

theorem inverse_image (m : ℕ) : (initial m).image (·⁻¹) = finalBlock m := by
  classical
  ext p
  simp only [Finset.mem_image, initial, finalBlock, Finset.mem_filter, mem_total]
  constructor
  · rintro ⟨p,⟨h,h₀⟩,rfl⟩
    exact ⟨(eligible_inverse _).mpr h, p.symm_apply_eq.mpr h₀.symm⟩
  · rintro ⟨h,h₀⟩
    exact ⟨p⁻¹,⟨(eligible_inverse _).mpr h,p.symm_apply_eq.mpr h₀.symm⟩,inv_inv _⟩

theorem first_last_equal (m : ℕ) : (initial m).card = (finalBlock m).card := by
  rw [← inverse_image, Finset.card_image_of_injective _ inv_injective]

theorem disjoint_ends {m : ℕ} (h : 2 ≤ m) : Disjoint (initial m) (finalBlock m) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨ht,h₁⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,h₂⟩ := Finset.mem_filter.mp hq
  have sub (k : ℕ) : (p^k) 0 = 0 ∨ (p^k) 0 = Fin.last m := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ih | ih
      · exact .inr ((congrArg p ih).trans h₁)
      · exact .inl ((congrArg p ih).trans h₂)
  let j : Fin (m+1) := ⟨1,by omega⟩
  obtain ⟨k,hk⟩ := ((mem_total _).mp ht).2 0 j |>.exists_nat_pow_eq
  rcases sub k with hz | hz
  · have he := congrArg Fin.val (hk.symm.trans hz)
    change 1 = 0 at he
    omega
  · have he := congrArg Fin.val (hk.symm.trans hz)
    change 1 = m at he
    omega

/-- For sizes above two, at most half the eligible permutations have the
final singleton. This also holds without assuming any asymptotic estimate. -/
theorem twice_final_le {m : ℕ} (h : 2 ≤ m) :
    2 * (finalBlock m).card ≤ (total (m+1)).card := by
  have hsub : initial m ∪ finalBlock m ⊆ total (m+1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc
    _ = (initial m).card + (finalBlock m).card := by rw [first_last_equal, two_mul]
    _ = (initial m ∪ finalBlock m).card := (Finset.card_union_of_disjoint (disjoint_ends h)).symm
    _ ≤ _ := Finset.card_le_card hsub

end CyclicEndpoints

end

section

/-! A two-sided insertion into actual finite permutations. The finite port
map records the first return on the left end after the old orbit is contracted.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Collar
open Equiv
variable {m L : ℕ}

abbrev Sites (m L : ℕ) := Fin (m+2*L+1)

def near (i : Fin (L+1)) : Sites m L := ⟨i,by omega⟩
def center (i : Fin (m+1)) : Sites m L := ⟨L+i,by omega⟩
def far (i : Fin L) : Sites m L := ⟨m+L+1+i,by omega⟩

def lower (i : Fin L) : Sites m L := near i.castSucc
def upper (i : Fin L) : Sites m L := ⟨m+L+i,by omega⟩

variable (p : Perm (Fin (m+1))) (a b : Perm (Fin L))

def act (x : Sites m L) : Sites m L :=
  if h0 : x.val = 0 then Fin.last (m+2*L)
  else if h1 : x.val ≤ L then upper (a ⟨x.val-1,by omega⟩)
  else if h2 : x.val ≤ L+m then center (p ⟨x.val-L,by omega⟩)
  else lower (b ⟨x.val-(m+L+1),by omega⟩)

@[simp] theorem act_zero : act p a b 0 = Fin.last (m+2*L) := by
  simp [act]

@[simp] theorem act_near (i : Fin L) : act p a b (near i.succ) = upper (a i) := by
  simp [act,near, Nat.succ_le_of_lt i.isLt]

@[simp] theorem act_center {i : Fin (m+1)} (hi : i ≠ 0) :
    act p a b (center (L:=L) i) = center (p i) := by
  have h : 0 < (i:ℕ) := by simpa [Fin.pos_iff_ne_zero] using hi
  simp [act,center,hi,show ¬ L+i.val ≤ L by omega,
    show L+i.val ≤ L+m by omega]

@[simp] theorem act_far (i : Fin L) : act p a b (far i) = lower (b i) := by
  simp [act,far,show ¬m+L+1+i.val ≤ L by omega,
    show ¬m+L+1+i.val ≤ L+m by omega]

theorem surjective (hp : p 0 = Fin.last m) : Function.Surjective (act p a b) := by
  intro y
  by_cases h0 : y.val < L
  · let j : Fin L := ⟨y,h0⟩
    exact ⟨far (b.symm j),by rw [act_far,b.apply_symm_apply]; rfl⟩
  by_cases h1 : y.val < L+m
  · let j : Fin (m+1) := ⟨y.val-L,by omega⟩
    have ne : p.symm j ≠ 0 := by
      intro e
      have H := (p.symm_apply_eq.mp e).trans hp
      have := congrArg Fin.val H
      change y.val-L=m at this
      omega
    exact ⟨center (p.symm j),by rw [act_center p a b ne,p.apply_symm_apply]; apply Fin.ext; dsimp [center,j]; omega⟩
  by_cases h2 : y.val < m+2*L
  · let j : Fin L := ⟨y.val-(m+L),by omega⟩
    exact ⟨near (a.symm j).succ,by rw [act_near,a.apply_symm_apply]; apply Fin.ext; dsimp [upper,j]; omega⟩
  exact ⟨0,by rw [act_zero]; apply Fin.ext; dsimp; omega⟩

noncomputable def wrap (hp : p 0 = Fin.last m) : Perm (Sites m L) :=
  Equiv.ofBijective (act p a b) ((Finite.surjective_iff_bijective).mp (surjective p a b hp))

@[simp] theorem wrap_apply (hp : p 0 = Fin.last m) (x : Sites m L) :
    wrap p a b hp x = act p a b x := rfl

/-- A triple can violate either avoidance condition only if its first value
is lower than its last. In that case every intermediate value must lie between them. -/
theorem avoids_iff_between {n : ℕ} (f : Perm (Fin n)) : Avoids f ↔
    ∀ i j k, i<j → j<k → f i<f k → f i<f j ∧ f j<f k := by
  constructor
  · intro H i j k hij hjk hik
    have hn := H i j k hij hjk
    have h₁ := f.injective.ne hij.ne
    have h₂ := f.injective.ne hjk.ne
    rcases lt_or_gt_of_ne h₁ with hh|hh <;> rcases lt_or_gt_of_ne h₂ with gg|gg <;> grind
  · intro H i j k hij hjk
    exact ⟨fun ⟨hik,hkj⟩ => (H i j k hij hjk hik).2.not_gt hkj,
      fun ⟨hji,hik⟩ => (H i j k hij hjk hik).1.not_gt hji⟩

/-- If all edges of a permutation except possibly one preserve a natural
statistic, the omitted edge does too. This also works for a singleton cycle. -/
theorem missing_edge {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (v : α) (g : α → ℕ)
    (keep : ∀ i, i ≠ v → g (f i) = g i) : g (f v) = g v := by
  classical
  have h := Equiv.sum_comp f g
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ←Finset.add_sum_erase _ g (Finset.mem_univ v)] at h
  have R : (∑ i ∈ Finset.univ.erase v, g (f i)) = ∑ i ∈ Finset.univ.erase v, g i :=
    Finset.sum_congr rfl (fun i hi => keep i (Finset.mem_erase.mp hi).1)
  rw [R] at h
  omega

theorem constant_of_orbit {α : Type*} [Fintype α] (f : Perm α) (g : α → ℕ)
    (one : ∀ i j, f.SameCycle i j) (keep : ∀ i, g (f i) = g i) (i j : α) : g i = g j := by
  have H (k : ℕ) : g ((f^k) i) = g i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply,keep,ih]
  obtain ⟨k,hk⟩ := (one i j).exists_nat_pow_eq
  simpa [hk] using (H k).symm

/-- The two auxiliary permutations give the return map at the L+1 left
ports. A return through the old orbit lands at port L. -/
def port (hL : 0<L) (z : Fin (L+1)) : Fin (L+1) :=
  Fin.cases (b ⟨L-1,by omega⟩).castSucc
    (fun i => if hz : (a i).val=0 then Fin.last L else (b ⟨(a i).val-1,by omega⟩).castSucc) z

/-- A single orbit of the return map splices a single old orbit to a single
new orbit. Both orbit hypotheses require the whole finite ground set. -/
theorem wrap_transitive (hp : p 0 = Fin.last m) (hL : 0<L)
    (old : ∀ i j, p.SameCycle i j)
    (cap : ∀ i j, ∃ k : ℕ, ((port a b hL)^[k]) i = j) :
    ∀ x y, (wrap p a b hp).SameCycle x y := by
  classical
  let τ := wrap p a b hp
  let g (x : Sites m L) : ℕ := if τ.SameCycle 0 x then 1 else 0
  have keep₀ (x : Sites m L) : g (τ x) = g x := by simp [g]
  have keep (x : Sites m L) : g (act p a b x) = g x := keep₀ x
  have keepCenter (i : Fin (m+1)) : g (center (p i)) = g (center i) := by
    have except (j : Fin (m+1)) (hj : j ≠ 0) : g (center (p j)) = g (center j) := by
      simpa [act_center p a b hj] using keep (center j)
    rcases eq_or_ne i 0 with rfl | hi
    · exact missing_edge p 0 (fun j => g (center j)) except
    · exact except i hi
  have oldEq : ∀ i j : Fin (m+1), g (center i) = g (center j) :=
    constant_of_orbit p (fun j => g (center j)) old keepCenter
  have farEq (j : Fin L) : g (lower (b j)) = g (far j) := by simpa using keep (far j)
  have portEq (i : Fin (L+1)) : g (near (port a b hL i)) = g (near i) := by
    induction i using Fin.cases with
    | zero =>
      let j : Fin L := ⟨L-1,by omega⟩
      have farTop : far (m:=m) j = Fin.last (m+2*L) := by
        apply Fin.ext; dsimp [far,j]; omega
      calc g (near (port a b hL 0)) = g (lower (b j)) := rfl
           _ = g (far j) := farEq j
           _ = g (near 0) := by rw [farTop]; change _ = g 0; simpa only [act_zero] using keep 0
    | succ i =>
      have hstep : g (upper (a i)) = g (near i.succ) := by simpa using keep (near i.succ)
      by_cases h : (a i).val=0
      · have e₁ : near (m:=m) (Fin.last L) = center (0 : Fin (m+1)) := by
          apply Fin.ext; simp [near,center]
        have e₂ : center (L:=L) (Fin.last m) = upper (m:=m) (a i) := by
          apply Fin.ext; simp [center,upper,h,Nat.add_comm]
        simpa [port,h,e₁,←e₂] using (oldEq 0 (Fin.last m)).trans (e₂ ▸ hstep)
      · let j : Fin L := ⟨(a i).val-1,by omega⟩
        have matchFar : far (m:=m) j = upper (a i) := by
          apply Fin.ext; dsimp [far,upper,j]; omega
        have H := (farEq j).trans (matchFar ▸ hstep)
        simpa only [port,Fin.cases_succ,dif_neg h,lower,j] using H
  have nearEq (i : Fin (L+1)) : g (near i) = g 0 := by
    obtain ⟨k,hk⟩ := cap 0 i
    have e (n : ℕ) : g (near (((port a b hL)^[n]) 0)) = g 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',portEq,ih]
    simpa [hk] using e k
  have allEq (x : Sites m L) : g x = g 0 := by
    by_cases left : x.val ≤ L
    · exact nearEq ⟨x,by omega⟩
    by_cases middle : x.val ≤ L+m
    · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
      have e₁ : x = center i := by apply Fin.ext; dsimp [center,i]; omega
      have e₂ : center (0:Fin (m+1)) = near (m:=m) (Fin.last L) := by
        apply Fin.ext; simp [center,near]
      rw [e₁,oldEq i 0,e₂,nearEq]
    · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have e₁ : x = far j := by apply Fin.ext; dsimp [far,j]; omega
      rw [e₁,←farEq]
      exact nearEq (b j).castSucc
  have hits (x : Sites m L) : τ.SameCycle 0 x := by
    by_contra hn
    simpa [g,hn,Perm.SameCycle.refl τ 0] using allEq x
  exact fun x y => (hits x).symm.trans (hits y)

private theorem sector_bounds (hp : p 0 = Fin.last m) (x : Sites m L) :
    (x.val=0 → (act p a b x).val = m+2*L) ∧
    (0<x.val → x.val≤L → m+L ≤ (act p a b x).val) ∧
    (L<x.val → x.val≤L+m → L ≤ (act p a b x).val ∧ (act p a b x).val < m+L) ∧
    (L+m<x.val → (act p a b x).val < L) := by
  refine ⟨fun hx => ?_,fun hx hy => ?_,fun hx hy => ?_,fun hx => ?_⟩
  · have hh : x = 0 := Fin.ext hx
    simp [hh]
  · let i : Fin L := ⟨x.val-1,by omega⟩
    have hh : x = near i.succ := by apply Fin.ext; dsimp [near,i]; omega
    simp [hh,upper]
  · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
    have hi : i ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      change x.val-L=0 at this
      omega
    have hm : p i ≠ Fin.last m := (hp ▸ p.injective.ne hi)
    have hpi : (p i).val < m := by
      have := mt Fin.ext hm
      change (p i).val ≠ m at this
      omega
    have hh : x = center i := by apply Fin.ext; dsimp [center,i]; omega
    rw [hh,act_center p a b hi]
    dsimp only [center]
    omega
  · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
    have hh : x = far j := by apply Fin.ext; dsimp [far,j]; omega
    rw [hh,act_far]
    exact (b j).isLt

theorem wrap_avoids (hp : p 0 = Fin.last m) (hp' : Avoids p) (ha : Avoids a) (hb : Avoids b) :
    Avoids (wrap p a b hp) := by
  apply (avoids_iff_between _).mpr
  intro i j k hij hjk hik
  have ij : i.val < j.val := hij
  have jk : j.val < k.val := hjk
  have ik : (act p a b i).val < (act p a b k).val := hik
  have ci := sector_bounds p a b hp i
  have ck := sector_bounds p a b hp k
  have common : (0 < i.val ∧ k.val≤L) ∨ (L < i.val ∧ k.val≤L+m) ∨ L+m < i.val := by
    have := (act p a b k).isLt
    omega
  change act p a b i < act p a b j ∧ act p a b j < act p a b k
  rcases common with ⟨lo,up⟩ | ⟨lo,up⟩ | lo
  · have rep (x : Sites m L) (hx : 0<x.val) (hy : x.val≤L) :
        ∃ v : Fin L, x = near v.succ := by
      refine ⟨⟨x.val-1,by omega⟩,Fin.ext ?_⟩
      dsimp [near]; omega
    obtain ⟨i,rfl⟩ := rep i lo (by omega)
    obtain ⟨j,rfl⟩ := rep j (by omega) (by omega)
    obtain ⟨k,rfl⟩ := rep k (by omega) up
    simp only [act_near] at ik ⊢
    simp only [upper,near,Fin.lt_def,Fin.val_succ] at ij jk ik ⊢
    have H := (avoids_iff_between a).mp ha i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (a i).val<(a k).val by omega))
    change (a i).val < (a j).val ∧ (a j).val < (a k).val at H
    omega
  · have rep (x : Sites m L) (hx : L<x.val) (hy : x.val≤L+m) :
        ∃ v : Fin (m+1), v≠0 ∧ x = center v := by
      let v : Fin (m+1) := ⟨x.val-L,by omega⟩
      refine ⟨v,?_,Fin.ext (by dsimp [center,v]; omega)⟩
      intro he
      have := congrArg Fin.val he
      change x.val-L=0 at this
      omega
    obtain ⟨i,hi,rfl⟩ := rep i lo (by omega)
    obtain ⟨j,hj,rfl⟩ := rep j (by omega) (by omega)
    obtain ⟨k,hk,rfl⟩ := rep k (by omega) up
    simp only [act_center p a b hi,act_center p a b hj,act_center p a b hk] at ik ⊢
    simp only [center,Fin.lt_def] at ij jk ik ⊢
    have H := (avoids_iff_between p).mp hp' i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (p i).val<(p k).val by omega))
    change (p i).val < (p j).val ∧ (p j).val < (p k).val at H
    omega
  · have rep (x : Sites m L) (hx : L+m<x.val) :
        ∃ v : Fin L, x = far v := by
      refine ⟨⟨x.val-(m+L+1),by omega⟩,Fin.ext ?_⟩
      dsimp [far]; omega
    obtain ⟨i,rfl⟩ := rep i lo
    obtain ⟨j,rfl⟩ := rep j (by omega)
    obtain ⟨k,rfl⟩ := rep k (by omega)
    simp only [act_far] at ik ⊢
    simp only [far,lower,near,Fin.val_castSucc,Fin.lt_def] at ij jk ik ⊢
    have H := (avoids_iff_between b).mp hb i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (b i).val<(b k).val by omega))
    exact H

end CyclicEndpoints.Collar

end

section

/-! Elementary coefficient estimates for Laudone's endpoint growth comparison.
The collar counts and first/last boundary encodings are combinatorial inputs.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Renewal
open scoped BigOperators
open Filter Topology

/-- Weighted words of total weight n over h(k) letters of each positive weight k. -/
def words (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k ∈ Finset.range (n+1), h (k+1) * words h (n-k)
termination_by n => n
decreasing_by omega

variable (h : ℕ → ℕ)
@[simp] theorem words_zero : words h 0 = 1 := by rw [words]
theorem words_succ (n : ℕ) :
    words h (n+1) = ∑ k ∈ Finset.range (n+1), h (k+1)*words h (n-k) := by rw [words]

theorem words_super (m n : ℕ) : words h m * words h n ≤ words h (m+n) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show m+1+n = (m+n)+1 by omega, words_succ h (m+n), words_succ h m, Finset.sum_mul]
      calc
        _ ≤ ∑ k ∈ Finset.range (m+1), h (k+1)*words h (m+n-k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [Nat.mul_assoc,show m+n-k=m-k+n by omega]
          exact Nat.mul_le_mul_left _ (ih (m-k) (by omega))
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem words_pos (h₁ : 0 < h 1) (n : ℕ) : 0 < words h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [words_succ]
    exact Finset.sum_pos' (by intros; omega) ⟨0,by simp,by simpa using Nat.mul_pos h₁ ih⟩

/-- A finite supercritical prefix gives a uniform exponential lower bound
without analytic continuation or a pole calculation. -/
theorem words_lower (h₁ : 0 < h 1) {B : ℝ} (hB : 1 ≤ B) (L : ℕ)
    (test : 1 ≤ ∑ k ∈ Finset.range L, (h (k+1) : ℝ) / B^(k+1)) (n : ℕ) :
    B^n ≤ B^L * words h n := by
  have hb : 0 < B := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ L
    · have hp : (1:ℝ) ≤ words h n := by exact_mod_cast words_pos h h₁ n
      exact (pow_le_pow_right₀ hB small).trans (le_mul_of_one_le_right (by positivity) hp)
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [words_succ, Nat.cast_sum, Finset.mul_sum]
      calc
        B^(m+1) ≤ B^(m+1) * (∑ k ∈ Finset.range L, (h (k+1):ℝ)/B^(k+1)) :=
          le_mul_of_one_le_right (by positivity) test
        _ = ∑ k ∈ Finset.range L, (h (k+1):ℝ) * B^(m-k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [show m+1=(m-k)+(k+1) by omega,pow_add]
          field_simp
        _ ≤ ∑ k ∈ Finset.range L, B^L * ((h (k+1)*words h (m-k):ℕ):ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          have hlow := ih (m-k) (by omega)
          push_cast
          calc _ ≤ (h (k+1):ℝ) * (B^L * words h (m-k)) := by gcongr
               _ = _ := by ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)

/-- A fringe whose weights are summable after rescaling can increase a
supermultiplicative word count by at most one constant factor. -/
theorem convolution_bound {B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K)
    (lg : ∀ n, B^n ≤ K * words h n) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (summ : Summable (fun k => g k / B^k)) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), g k * words h (n-k) ≤
      (K * ∑' k, g k / B^k) * words h n := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ((g k / B^k)*K) * words h n := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hs : (words h k:ℝ) * words h (n-k) ≤ words h n := by
        exact_mod_cast (show words h k * words h (n-k) ≤ words h n by
          simpa [Nat.add_sub_of_le (by omega : k ≤ n)] using words_super h k (n-k))
      have hp : B^k > 0 := pow_pos hB _
      have hn : 0 ≤ g k / B^k := div_nonneg (hg k) hp.le
      calc g k * (words h (n-k):ℝ) = (g k/B^k) * (B^k * words h (n-k)) := by field_simp
           _ ≤ (g k/B^k) * (K * words h k * words h (n-k)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lg k) (by positivity)) hn
           _ = (g k/B^k) * K * ((words h k:ℝ) * words h (n-k)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hn hK)
    _ = (K * ∑ k ∈ Finset.range (n+1), g k/B^k) * words h n := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      gcongr
      exact summ.sum_le_tsum _ (fun k _ => div_nonneg (hg k) (pow_nonneg hB.le _))

end CyclicEndpoints.Renewal

end

section

/-! Decoding and counting two-ended collars. The weights count actual finite
permutations of the two inserted blocks. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Collar
open Equiv
open scoped BigOperators
variable {m L : ℕ}

/-- When read inward, the first d sites following the initial singleton
and the last d sites must both be unions of complete skew blocks. -/
def cuts {n : ℕ} (p : Perm (Fin (n+1))) (d : ℕ) : Prop :=
  (∀ i, 0 < i.val → i.val≤d → n ≤ (p i).val+d) ∧
  (∀ i, n < i.val+d → (p i).val < d)

/-- The same test on a pair in isolation. -/
def joint (a b : Perm (Fin L)) (d : ℕ) : Prop :=
  (∀ i, i.val<d → L ≤ (a i).val+d) ∧
  (∀ i, L ≤ i.val+d → (b i).val < d)

noncomputable def cutIndex {n : ℕ} (p : Perm (Fin (n+1))) : ℕ :=
  sInf {d | 0<d ∧ cuts p d}

section
variable (p : Perm (Fin (m+1))) (a b : Perm (Fin L)) (hp : p 0 = Fin.last m)

theorem cuts_wrap {d : ℕ} (hd : d≤L) : cuts (wrap p a b hp) d ↔ joint a b d := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have H := left (near i.succ) (by change 0 < i.val+1; omega) (by change i.val+1≤d; omega)
      rw [wrap_apply,act_near] at H
      change m+2*L ≤ m+L+(a i).val+d at H
      omega
    · intro i hi
      have H := right (far i) (by change m+2*L < m+L+1+i.val+d; omega)
      simpa only [wrap_apply,act_far,lower,near,Fin.val_castSucc] using H
  · rintro ⟨left,right⟩
    constructor
    · intro x hx hxd
      let i : Fin L := ⟨x.val-1,by omega⟩
      have hh : x = near i.succ := Fin.ext (by dsimp [near,i]; omega)
      have H := left i (by dsimp [i]; omega)
      rw [hh,wrap_apply,act_near]
      change m+2*L ≤ m+L+(a i).val+d
      omega
    · intro x hxd
      let i : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have hh : x = far i := Fin.ext (by dsimp [far,i]; omega)
      have H := right i (by dsimp [i]; omega)
      rw [hh,wrap_apply,act_far]
      exact H

theorem cutIndex_wrap (hL : 0<L) (prim : ∀ d, 0<d → d<L → ¬joint a b d) :
    cutIndex (wrap p a b hp) = L := by
  have H : 0<L ∧ cuts (wrap p a b hp) L :=
    ⟨hL,(cuts_wrap p a b hp le_rfl).mpr ⟨fun i _ => by omega,fun i _ => (b i).isLt⟩⟩
  apply le_antisymm (Nat.sInf_le H)
  have K : 0<cutIndex (wrap p a b hp) ∧ cuts (wrap p a b hp) (cutIndex (wrap p a b hp)) :=
    Nat.sInf_mem (s := {d | 0<d ∧ cuts (wrap p a b hp) d}) ⟨L,H⟩
  by_contra! hh
  exact prim _ K.1 hh ((cuts_wrap p a b hp hh.le).mp K.2)

theorem unique_wrap {p' : Perm (Fin (m+1))} {a' b' : Perm (Fin L)}
    (hp' : p' 0 = Fin.last m) (he : wrap p a b hp = wrap p' a' b' hp') :
    p=p' ∧ a=a' ∧ b=b' := by
  have point (x : Sites m L) : act p a b x = act p' a' b' x :=
    congrArg (fun f : Perm (Sites m L) => f x) he
  refine ⟨?_,?_,?_⟩
  · ext i
    rcases eq_or_ne i 0 with rfl|hi
    · exact congrArg Fin.val (hp.trans hp'.symm)
    · have H := point (center i)
      rw [act_center p a b hi,act_center p' a' b' hi] at H
      exact Nat.add_left_cancel (congrArg Fin.val H)
  · ext i
    have H := point (near i.succ)
    rw [act_near,act_near] at H
    exact Nat.add_left_cancel (congrArg Fin.val H)
  · ext i
    have H := point (far i)
    rw [act_far,act_far] at H
    exact congrArg (fun x : Sites m L => x.val) H

end

/-- A letter of weight k adds 4k sites. Disjoint internal cuts allow the
weight to be recovered, and the return-map orbit is the splice certificate. -/
def Letters (k : ℕ) := {ab : Perm (Fin (2*k)) × Perm (Fin (2*k)) //
  Avoids ab.1 ∧ Avoids ab.2 ∧ (∀ d, 0<d → d<2*k → ¬joint ab.1 ab.2 d) ∧
  ∃ hk : 0<2*k, ∀ i j, ∃ s : ℕ, ((port ab.1 ab.2 hk)^[s]) i=j}

noncomputable instance (k : ℕ) : Fintype (Letters k) := by
  classical unfold Letters; infer_instance

abbrev Object (m : ℕ) := ↥(initial m)

noncomputable def step {k m : ℕ} (l : Letters k) (o : Object m) : Object (m+2*(2*k)) := by
  classical
  let hp := (Finset.mem_filter.mp o.property).2
  have orig := (mem_total _).mp (Finset.mem_filter.mp o.property).1
  exact ⟨wrap o.val l.val.1 l.val.2 hp,Finset.mem_filter.mpr
    ⟨(mem_total _).mpr ⟨wrap_avoids _ _ _ hp orig.1 l.property.1 l.property.2.1,
      wrap_transitive _ _ _ hp l.property.2.2.2.choose orig.2 l.property.2.2.2.choose_spec⟩,act_zero o.val l.val.1 l.val.2⟩⟩

theorem index_step {k m : ℕ} (l : Letters k) (o : Object m) : cutIndex (step l o).val = 2*k :=
  cutIndex_wrap _ _ _ (Finset.mem_filter.mp o.property).2 l.property.2.2.2.choose l.property.2.2.1

theorem step_injective {k m : ℕ} : Function.Injective (fun v : Letters k × Object m => step v.1 v.2) := by
  rintro ⟨a,o⟩ ⟨b,p⟩ e
  have h := unique_wrap o.val a.val.1 a.val.2 (Finset.mem_filter.mp o.property).2 (p':=p.val) (a':=b.val.1) (b':=b.val.2) (Finset.mem_filter.mp p.property).2 (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (Prod.ext h.2.1 h.2.2)) (Subtype.ext h.1)

def objCast {a b : ℕ} (h : a=b) : Object a ≃ Object b := h ▸ Equiv.refl _
@[simp] theorem index_cast {a b : ℕ} (h : a=b) (x : Object a) :
    cutIndex (objCast h x).val = cutIndex x.val := by subst b; rfl

noncomputable def packet (s j : ℕ) :
    (Σ k : Fin (j+1), Letters (k.val+1) × Object (s+4*(j-k))) → Object (s+4*(j+1)) :=
  fun v => objCast (by have := v.1.isLt; omega) (step v.2.1 v.2.2)

theorem packet_injective (s j : ℕ) : Function.Injective (packet s j) := by
  rintro ⟨k,v⟩ ⟨l,w⟩ e
  have I := congrArg (fun o : Object (s+4*(j+1)) => cutIndex o.val) e
  simp only [packet,index_cast,index_step] at I
  have eq : k=l := Fin.ext (by omega)
  subst l
  apply congrArg (Sigma.mk k)
  apply step_injective
  exact (objCast _).injective e

theorem initial_pos (m : ℕ) : 0 < (initial m).card := by
  rw [first_last_equal]
  apply Finset.card_pos.mpr
  refine ⟨finRotate (m+1),Finset.mem_filter.mpr ⟨(mem_total _).mpr ⟨?_,?_⟩,finRotate_last⟩⟩
  · apply (avoids_iff_between _).mpr
    intro i j k hij hjk hik
    have hk : k ≠ Fin.last m := by
      rintro rfl
      rw [finRotate_last] at hik
      exact (Fin.not_lt_zero _) hik
    have hj : j ≠ Fin.last m := (hjk.trans_le k.le_last).ne
    have hi : i ≠ Fin.last m := ((hij.trans hjk).trans_le k.le_last).ne
    change ((finRotate _ i).val < (finRotate _ j).val) ∧
      ((finRotate _ j).val < (finRotate _ k).val)
    rw [coe_finRotate_of_ne_last hi,coe_finRotate_of_ne_last hj,coe_finRotate_of_ne_last hk]
    exact ⟨Nat.add_lt_add_right hij 1,Nat.add_lt_add_right hjk 1⟩
  · intro i j
    cases m with
    | zero => exact (show i=j by apply Fin.ext; omega).sameCycle _
    | succ m =>
      apply isCycle_finRotate.sameCycle
      all_goals
        apply Perm.mem_support.mp
        simp

/-- The number of weighted words is a lower bound at every scale and seed.
The letters and the codomain both consist of concrete finite permutations. -/
theorem renewal_splice (s j : ℕ) :
    Renewal.words (fun k => Fintype.card (Letters k)) j ≤ (initial (s+4*j)).card := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa using initial_pos s
    | succ j =>
      rw [Renewal.words_succ,←Fin.sum_univ_eq_sum_range]
      calc
        _ ≤ ∑ k : Fin (j+1), Fintype.card (Letters (k.val+1)) * (initial (s+4*(j-k))).card := by
          exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (ih _ (by omega)))
        _ = Fintype.card (Σ k : Fin (j+1), Letters (k.val+1) × Object (s+4*(j-k))) := by
          simp [Fintype.card_sigma,Fintype.card_prod]
        _ ≤ Fintype.card (Object (s+4*(j+1))) := Fintype.card_le_of_injective _ (packet_injective s j)
        _ = _ := Fintype.card_coe _

theorem all_sizes_splice (m : ℕ) : Renewal.words (fun k => Fintype.card (Letters k)) (m/4) ≤ (initial m).card := by
  have eq : m%4 + 4*(m/4) = m := by omega
  exact (renewal_splice (m%4) (m/4)).trans_eq (congrArg (fun n => (initial n).card) eq)

end CyclicEndpoints.Collar

end

section

/-! On the folded rows, the product of the local matchings is exactly
the return map used in the lower-bound construction. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {L : ℕ} (a b : Perm (Fin L))

private def leftMatch : Fin (L+1) → Fin (L+1) :=
  Fin.cases 0 (fun i => (a i).rev.succ)

private def rightMatch : Fin (L+1) → Fin (L+1) :=
  Fin.lastCases (Fin.last L) (fun i => (b i.rev).castSucc)

private theorem right_left (hL : 0 < L) (z : Fin (L+1)) :
    rightMatch b (leftMatch a z) = port a b hL z := by
  induction z using Fin.cases with
  | zero =>
    let idx : Fin L := ⟨0,hL⟩
    change rightMatch b idx.castSucc = _
    rw [rightMatch,Fin.lastCases_castSucc]
    apply congrArg Fin.castSucc
    apply congrArg b
    rfl
  | succ i =>
    change rightMatch b (a i).rev.succ = _
    by_cases hz : (a i).val=0
    · have e : (a i).rev.succ=Fin.last L := Fin.ext (by change L-((a i).val+1)+1=L; omega)
      simp [e,rightMatch,port,hz]
    · let j : Fin L := ⟨L-(a i).val,by have := (a i).isLt; omega⟩
      have e : (a i).rev.succ=j.castSucc := Fin.ext (by change L-((a i).val+1)+1=L-(a i).val; have := (a i).isLt; omega)
      simp only [e,rightMatch,Fin.lastCases_castSucc,port,Fin.cases_succ,dif_neg hz]
      apply congrArg Fin.castSucc
      apply congrArg b
      apply Fin.ext
      change L-(L-(a i).val+1)=(a i).val-1
      have := (a i).isLt
      omega

/-- Each row is read in its own original increasing order when defining
the two standardized side permutations a and b. In folded coordinates
the second row runs backward. All hypotheses concern the global diagram,
its two embedded rows and their fixed sites. -/
theorem port_from_rows {B : Type*} [Fintype B] (J K : Perm B) (invK : Function.Involutive K)
    (one : ∀ x y, (J*K).SameCycle x y) (left right : Fin (L+1) ↪ B)
    (apart : ∀ i j, left i≠right j) (exL : ∀ i, J (left i)=right i)
    (exR : ∀ i, J (right i)=left i)
    (onL : ∀ i : Fin L, K (left i.succ)=left (a i).rev.succ)
    (onR : ∀ i : Fin L, K (right i.castSucc)=right (b i.rev).castSucc)
    (noL : ∀ i : Fin L, K (left i.succ)≠left i.succ)
    (noR : ∀ i : Fin L, K (right i.castSucc)≠right i.castSucc)
    (hL : 0 < L) (i j : Fin (L+1)) : ∃ s : ℕ, ((port a b hL)^[s]) i=j := by
  have U : Function.Involutive (leftMatch a) := by
    intro z
    induction z using Fin.cases with
    | zero => rfl
    | succ z =>
      apply left.injective
      change left (a (a z).rev).rev.succ=left z.succ
      rw [←onL,←onL,invK]
  have V : Function.Involutive (rightMatch b) := by
    intro z
    induction z using Fin.lastCases with
    | last => simp [rightMatch]
    | cast z =>
      apply right.injective
      simp only [rightMatch,Fin.lastCases_castSucc]
      rw [←onR,←onR,invK]
  let u := U.toPerm _
  let v := V.toPerm _
  have uf (z : Fin (L+1)) : u z=z ↔ z=0 := by
    induction z using Fin.cases with
    | zero => simp [u,leftMatch]
    | succ z =>
      apply iff_of_false _ (Fin.succ_ne_zero _)
      exact fun e => noL z ((onL z).trans (congrArg left e))
  have vf (z : Fin (L+1)) : v z=z ↔ z=Fin.last L := by
    induction z using Fin.lastCases with
    | last => simp [v,rightMatch]
    | cast z =>
      apply iff_of_false _ (Fin.castSucc_ne_last _)
      intro e
      change rightMatch b z.castSucc = z.castSucc at e
      rw [rightMatch,Fin.lastCases_castSucc] at e
      exact noR z ((onR z).trans (congrArg right e))
  have ul (z : Fin (L+1)) : z≠0 → K (left z)=left (u z) := by
    induction z using Fin.cases with
    | zero => simp
    | succ z => exact fun _ => onL z
  have vr (z : Fin (L+1)) : z≠Fin.last L → K (right z)=right (v z) := by
    induction z using Fin.lastCases with
    | last => simp
    | cast z =>
      intro _
      change K (right z.castSucc)=right (rightMatch b z.castSucc)
      simpa only [rightMatch,Fin.lastCases_castSucc] using onR z
  have trans := segment_transitive J K one right left (fun z w => (apart w z).symm) exR exL
    v u V U (Fin.last L) 0 vf uf vr ul i j
  have eq : (⇑(v*u)) = port a b hL := funext (right_left a b hL)
  obtain ⟨s,h⟩ := trans.exists_nat_pow_eq
  exact ⟨s,by rwa [←eq,←Perm.coe_pow]⟩

end CyclicEndpoints.Fold

end

section

/-! The comparison matrix of a 132/213-avoider is determined by its
adjacent rises. This is the classical reverse-layered encoding from
Huang, §2, used here to bound the growth of the collar language. -/

namespace CyclicEndpoints
open Equiv
variable {m : ℕ}

def rises (p : Perm (Fin (m+1))) : Finset (Fin m) :=
  Finset.univ.filter (fun i => p i.castSucc < p i.succ)

private theorem weak_between {p : Perm (Fin (m+1))} (av : Avoids p) {i j k : Fin (m+1)}
    (ij : i≤j) (jk : j≤k) (up : p i<p k) : p i≤p j ∧ p j≤p k := by
  rcases eq_or_lt_of_le ij with rfl|ij
  · exact ⟨le_rfl,up.le⟩
  rcases eq_or_lt_of_le jk with rfl|jk
  · exact ⟨up.le,le_rfl⟩
  obtain ⟨a,b⟩ := (Collar.avoids_iff_between p).mp av i j k ij jk up
  exact ⟨a.le,b.le⟩

theorem compare_of_rises {p : Perm (Fin (m+1))} (av : Avoids p) {i j : Fin (m+1)} (ij : i<j) :
    p i<p j ↔ ∀ k : Fin m, i ≤ k.castSucc → k.succ ≤ j → k ∈ rises p := by
  constructor
  · intro up k ik kj
    have kstep : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have inner : p i < p k.succ :=
      (weak_between av (ik.trans kstep.le) kj up).1.lt_of_ne (p.injective.ne (ik.trans_lt kstep).ne)
    have mid := (weak_between av ik kstep.le inner).2.lt_of_ne (p.injective.ne kstep.ne)
    simpa [rises] using mid
  · intro all
    have extend (z : Fin (m+1)) (hz : i≤z) (zj : z≤j) : p i≤p z := by
      induction z using Fin.induction with
      | zero =>
        have e : i = 0 := le_antisymm hz (Fin.zero_le _)
        rw [e]
      | succ z ih =>
        rcases eq_or_lt_of_le hz with e|lt
        · rw [e]
        · have left : i≤z.castSucc := by exact Nat.le_of_lt_succ lt
          have step := all z left zj
          exact (ih left ((show z.castSucc < z.succ from Fin.castSucc_lt_succ).le.trans zj)).trans ((Finset.mem_filter.mp step).2.le)
    exact (extend j ij.le le_rfl).lt_of_ne (p.injective.ne ij.ne)

theorem equal_of_rises {p q : Perm (Fin (m+1))} (hp : Avoids p) (hq : Avoids q)
    (eq : rises p = rises q) : p=q := by
  have inc {i j : Fin (m+1)} (lt : i<j) : p i < p j ↔ q i < q j := by
    rw [compare_of_rises hp lt,compare_of_rises hq lt,eq]
  have ord (i j : Fin (m+1)) : p i < p j ↔ q i < q j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact inc lt
    · simp
    · have other := inc gt
      have np := p.injective.ne gt.ne
      have nq := q.injective.ne gt.ne
      grind
  have mono : StrictMono (fun x => q (p.symm x)) := by
    intro x y xy
    exact (ord (p.symm x) (p.symm y)).mp (by simpa using xy)
  have H := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun H (p i)).symm

theorem total_binary_bound (m : ℕ) : (total (m+1)).card ≤ 2^m := by
  let f (p : ↥(total (m+1))) := rises p.val
  have inj : Function.Injective f := by
    intro p q e
    exact Subtype.ext (equal_of_rises ((mem_total _).mp p.property).1 ((mem_total _).mp q.property).1 e)
  simpa using Fintype.card_le_of_injective _ inj

end CyclicEndpoints

end

section

/-! The two involutions associated with an actual 132/213-avoiding
permutation. Its adjacent descents are the boundaries separating the
contiguous blocks. Reflection of the image reverses each block in place.
This is the classical structural interpretation in Huang, §§2,4. -/

namespace CyclicEndpoints
open Equiv
variable {m : ℕ}

def blockFlip (p : Perm (Fin (m+1))) := p.trans Fin.revPerm

def inRun (p : Perm (Fin (m+1))) (i j : Fin (m+1)) : Prop :=
  ∀ t : Fin m, t ∉ rises p → (i≤t.castSucc ↔ j≤t.castSucc)

theorem rise_iff_run {p : Perm (Fin (m+1))} (av : Avoids p) {i j : Fin (m+1)} (ij : i<j) :
    p i<p j ↔ inRun p i j := by
  rw [compare_of_rises av ij]
  constructor
  · intro all t ht
    constructor
    · intro hi
      by_contra h
      have H : t.succ ≤ j := by exact Nat.succ_le_iff.mpr (lt_of_not_ge h)
      exact ht (all t hi H)
    · exact fun hj => ij.le.trans hj
  · intro run t left right
    by_contra he
    have H := (run t he).mp left
    exact (Fin.castSucc_lt_succ : t.castSucc<t.succ).not_ge (right.trans H)

theorem prefix_preserved {p : Perm (Fin (m+1))} (av : Avoids p) (t : Fin m) (cut : t∉rises p)
    (x : Fin (m+1)) : blockFlip p x ≤ t.castSucc ↔ x≤t.castSucc := by
  let f := blockFlip p
  have sep {a b : Fin (m+1)} (ha : a≤t.castSucc) (hb : t.castSucc < b) : f a < f b := by
    change (p a).rev < (p b).rev
    apply Fin.rev_lt_rev.mpr
    have ne := p.injective.ne (ha.trans_lt hb).ne
    apply lt_of_not_ge
    intro H
    have run := (rise_iff_run av (ha.trans_lt hb)).mp (lt_of_le_of_ne H ne)
    exact hb.not_ge ((run t cut).mp ha)
  by_cases left : x≤t.castSucc
  · have H : (Finset.Iic (f x)).map f.symm.toEmbedding ⊆ Finset.Iic t.castSucc := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      have hz' : z≤f x := Finset.mem_Iic.mp hz
      apply Finset.mem_Iic.mpr
      by_contra! e
      have g := sep left e
      exact hz'.not_gt (by simpa using g)
    have hc := Finset.card_le_card H
    simp only [Finset.card_map,Fin.card_Iic,Nat.add_le_add_iff_right] at hc
    exact iff_of_true hc left
  · have H : (Finset.Iic t.castSucc).map f.toEmbedding ⊆ Finset.Iio (f x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_Iio.mpr (sep (Finset.mem_Iic.mp hz) (lt_of_not_ge left))
    have hc := Finset.card_le_card H
    simp only [Finset.card_map,Fin.card_Iic,Fin.card_Iio] at hc
    exact iff_of_false (not_le_of_gt (show t.castSucc < f x from hc)) left

theorem blockFlip_involutive {p : Perm (Fin (m+1))} (av : Avoids p) :
    Function.Involutive (blockFlip p) := by
  let f := blockFlip p
  have im (i j : Fin (m+1)) : inRun p (f i) (f j) ↔ inRun p i j := by
    unfold inRun
    apply forall_congr'
    intro t
    apply imp_congr_right
    intro ht
    rw [show f i≤t.castSucc ↔ _ from prefix_preserved av t ht i,
        show f j≤t.castSucc ↔ _ from prefix_preserved av t ht j]
  have symm (i j : Fin (m+1)) (H : inRun p i j) : inRun p j i := fun t ht => (H t ht).symm
  have flip (i j : Fin (m+1)) : f i < f j ↔ p j < p i := Fin.rev_lt_rev
  have mono : StrictMono (fun i => f (f i)) := by
    intro i j ij
    rcases lt_or_gt_of_ne (p.injective.ne ij.ne) with up|down
    · have inside := (rise_iff_run av ij).mp up
      have nxt := (rise_iff_run av ((flip j i).mpr up)).mpr (symm _ _ ((im i j).mpr inside))
      exact (flip _ _).mpr nxt
    · have outside : ¬inRun p i j := fun hh => down.not_gt ((rise_iff_run av ij).mpr hh)
      have FI := (flip i j).mpr down
      apply (flip _ _).mpr
      apply lt_of_not_ge
      intro hh
      have ne := p.injective.ne FI.ne
      exact outside ((im i j).mp ((rise_iff_run av FI).mp (lt_of_le_of_ne hh ne)))
  exact fun i => congrFun mono.eq_id i

theorem unmatched_bound {p : Perm (Fin (m+1))} (h : Eligible p) :
    (Finset.univ.filter (fun x : Fin (m+1) => x.rev=x)).card +
      (Finset.univ.filter (fun x => blockFlip p x=x)).card ≤ 2 := by
  apply Matching.fixed_sum_le_two Fin.revPerm (blockFlip p) Fin.rev_rev (blockFlip_involutive h.1)
  have eq : (Fin.revPerm * blockFlip p) = p := Equiv.ext (fun i => Fin.rev_rev (p i))
  simpa only [eq] using h.2

theorem unmatched_count {p : Perm (Fin (m+1))} (h : Eligible p) :
    (Finset.univ.filter (fun x : Fin (m+1) => x.rev=x)).card +
      (Finset.univ.filter (fun x => blockFlip p x=x)).card = 2 := by
  apply Matching.fixed_sum_eq_two Fin.revPerm (blockFlip p) Fin.rev_rev (blockFlip_involutive h.1)
  have eq : (Fin.revPerm * blockFlip p) = p := Equiv.ext (fun i => Fin.rev_rev (p i))
  simpa only [eq] using h.2

end CyclicEndpoints

end

section

/-! Folded boundary parity and the exclusion of aligned double cuts for
one-cycle reverse-layered permutations. Mark the fixed sites of the block
reversal directly; there are at most two. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

def boundary (x : ℕ) : Prop := ∀ i, (blockFlip p i).val < x ↔ i.val < x

def markers : Finset (Fin (m+1)) := Finset.univ.filter (fun i => blockFlip p i=i)
def past (x : ℕ) : Finset (Fin (m+1)) := (markers p).filter (fun i => i.val<x)

theorem boundary_at_descent (av : Avoids p) (t : Fin m) :
    boundary p (t.val+1) ↔ t ∉ rises p := by
  constructor
  · intro cut up
    have flip : blockFlip p t.succ < blockFlip p t.castSucc :=
      Fin.rev_lt_rev.mpr ((Finset.mem_filter.mp up).2)
    have left := (cut t.castSucc).mpr (by exact Nat.lt_succ_self _)
    have right := mt (cut t.succ).mp (Nat.lt_irrefl _)
    exact right (lt_trans flip left)
  · intro ht i
    have H := prefix_preserved av t ht i
    change (blockFlip p i).val≤t.val ↔ i.val≤t.val at H
    simpa only [Nat.lt_succ_iff] using H

theorem markers_le_two (h : Eligible p) : (markers p).card ≤ 2 := by
  have H := unmatched_count h
  change _ + (markers p).card = 2 at H
  omega

theorem past_mono {a b : ℕ} (h : a≤b) : past p a ⊆ past p b := by
  intro i hi
  obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,lt.trans_le h⟩

/-- The number of sites preceding any actual boundary is congruent mod two
to the number of marked sites in that prefix. -/
theorem boundary_parity (av : Avoids p) {x : ℕ} (hn : x ≤ m+1) (cut : boundary p x) :
    x % 2 = (past p x).card % 2 := by
  classical
  let e := Fin.castLEEmb hn
  let f (j : Fin x) : Fin x := ⟨(blockFlip p (e j)).val, (cut _).mpr j.isLt⟩
  have lift (j : Fin x) : e (f j) = blockFlip p (e j) := rfl
  have inv : Function.Involutive f := by
    intro j
    apply e.injective
    rw [lift,lift,blockFlip_involutive av]
  let q : Perm (Fin x) := inv.toPerm _
  have power : q^2=1 := Equiv.ext (fun i => inv i)
  obtain ⟨k,hk⟩ := Perm.two_dvd_card_support power
  have fixed (i : Fin x) : q i=i ↔ blockFlip p (e i)=e i := by
    change f i=i ↔ _
    rw [←lift,e.injective.eq_iff]
  have same : q.supportᶜ.map e = past p x := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      have eq : q j=j := by simpa using hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fixed j).mp eq⟩,j.isLt⟩
    · intro hi
      obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hi
      let j : Fin x := ⟨i.val,lt⟩
      have ej : e j=i := rfl
      apply Finset.mem_map.mpr
      refine ⟨j,?_,ej⟩
      have eq := (fixed j).mpr (ej ▸ (Finset.mem_filter.mp hm).2)
      simpa using eq
  have cards := congrArg Finset.card same
  rw [Finset.card_map] at cards
  have N := Finset.card_compl_add_card q.support
  rw [Fintype.card_fin] at N
  omega

/-- Two aligned opposite boundaries would isolate the outer sites as a
proper invariant subset of the cyclic permutation. -/
theorem no_opposite_cuts (one : ∀ i j, p.SameCycle i j) {x : ℕ}
    (pos : 0<x) (short : 2*x < m+1) :
    ¬(boundary p x ∧ boundary p (m+1-x)) := by
  rintro ⟨left,right⟩
  let outer (i : Fin (m+1)) := i.val < x ∨ m+1-x ≤ i.val
  have rev (i : Fin (m+1)) : outer i.rev ↔ outer i := by
    change (m+1-(i.val+1)<x ∨ m+1-x ≤ m+1-(i.val+1)) ↔ _
    unfold outer
    omega
  have inner (i : Fin (m+1)) : outer (blockFlip p i) ↔ outer i := by
    unfold outer
    rw [left i,←not_lt,←not_lt (a:=i.val),right i]
  have conserved (i : Fin (m+1)) : outer (p i) ↔ outer i := by
    have e : (blockFlip p i).rev = p i := Fin.rev_rev _
    rw [←e,rev,inner]
  let z : Fin (m+1) := ⟨x,by omega⟩
  have start : outer 0 := Or.inl pos
  have stop : ¬outer z := by dsimp [outer,z]; omega
  obtain ⟨k,hk⟩ := (one 0 z).exists_nat_pow_eq
  have all (n : ℕ) : outer ((p^n) 0) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact (conserved _).mpr ih
  exact stop (hk ▸ all k)

/-- The number of marks that have already passed either end of a fold. -/
def outside (x : ℕ) : ℕ :=
  (past p x).card + ((markers p).card - (past p (m+1-x)).card)

/-- The two rows of the fold allow cuts at opposite parities of the
fold-coordinate precisely in these positions. -/
def staggered (x : ℕ) : Prop :=
  (past p x).card % 2 ≠ ((past p (m+1-x)).card + (m+1)) % 2

private theorem past_le (x : ℕ) : (past p x).card ≤ (markers p).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem outside_mono : Monotone (outside p) := by
  intro i j ij
  have L := Finset.card_le_card (past_mono p ij)
  have R := Finset.card_le_card (past_mono p (show m+1-j ≤ m+1-i by omega))
  unfold outside
  omega

theorem staggered_iff_one (H : Eligible p) {x : ℕ} (hx : 2*x ≤ m+1) :
    staggered p x ↔ outside p x=1 := by
  have endcut : boundary p (m+1) := fun i => iff_of_true (blockFlip p i).isLt i.isLt
  have allMarks : past p (m+1) = markers p := Finset.filter_true_of_mem (fun i _ => i.isLt)
  have parity := boundary_parity p H.1 le_rfl endcut
  rw [allMarks] at parity
  have size := markers_le_two p H
  have sub := Finset.card_le_card (past_mono p (show x ≤ m+1-x by omega))
  have cap := past_le p (m+1-x)
  unfold staggered outside
  omega

/-- On the folded half of the interval there can be at most one contiguous
run of positions where the two rows permit opposite parities. -/
theorem staggered_interval (H : Eligible p) {x y z : ℕ} (xy : x≤y) (yz : y≤z)
    (hz : 2*z ≤ m+1) (left : staggered p x) (right : staggered p z) : staggered p y := by
  have hx := (staggered_iff_one p H (show 2*x ≤ m+1 by omega)).mp left
  have hZ := (staggered_iff_one p H hz).mp right
  apply (staggered_iff_one p H (by omega)).mpr
  have A := outside_mono p xy
  have B := outside_mono p yz
  omega

end CyclicEndpoints.Fold

end

section

/-! A window delimited by genuine block boundaries inherits an actual
standardized permutation and the restriction of the original block reversal. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

structure Window (s L : ℕ) : Prop where
  fit : s+L ≤ m+1
  left : boundary p s
  right : boundary p (s+L)

namespace Window
variable {p} {s L : ℕ} (w : Window p s L)

def site (i : Fin L) : Fin (m+1) := ⟨s+i.val,by have := w.fit; omega⟩

theorem site_strict : StrictMono w.site := fun _ _ lt => Nat.add_lt_add_left lt _

def flip (i : Fin L) : Fin L :=
  ⟨(blockFlip p (w.site i)).val-s,by
    have below := (w.right (w.site i)).mpr (show s+i.val < s+L by omega)
    have above := mt (w.left (w.site i)).mp (show ¬s+i.val < s by omega)
    omega⟩

theorem site_flip (i : Fin L) : w.site (w.flip i) = blockFlip p (w.site i) := by
  apply Fin.ext
  have above := mt (w.left (w.site i)).mp (show ¬s+i.val < s by omega)
  change s+((blockFlip p (w.site i)).val-s)=(blockFlip p (w.site i)).val
  omega

theorem flip_twice (av : Avoids p) : Function.Involutive w.flip := by
  intro i
  apply w.site_strict.injective
  rw [site_flip,site_flip,blockFlip_involutive av]

def perm (av : Avoids p) : Perm (Fin L) := ((w.flip_twice av).toPerm _).trans Fin.revPerm

theorem perm_rev (av : Avoids p) (i : Fin L) : ((w.perm av) i).rev=w.flip i := Fin.rev_rev _

theorem compare (av : Avoids p) (i j : Fin L) :
    w.perm av i < w.perm av j ↔ p (w.site i) < p (w.site j) := by
  change (w.flip i).rev < (w.flip j).rev ↔ _
  rw [Fin.rev_lt_rev,←w.site_strict.lt_iff_lt,site_flip,site_flip]
  exact Fin.rev_lt_rev

theorem avoids (av : Avoids p) : Avoids (w.perm av) := by
  intro i j k ij jk
  obtain ⟨N,M⟩ := av _ _ _ (w.site_strict ij) (w.site_strict jk)
  simpa only [w.compare av] using And.intro N M

private theorem lift_cut {d : ℕ} (hd : d ≤ L)
    (localCut : ∀ i, (w.flip i).val < d ↔ i.val < d) : boundary p (s+d) := by
  intro z
  by_cases lo : z.val < s
  · have l := (w.left z).mpr lo
    exact iff_of_true (by omega) (by omega)
  by_cases hi : s+L ≤ z.val
  · have u := mt (w.right z).mp (not_lt.mpr hi)
    exact iff_of_false (by omega) (by omega)
  let i : Fin L := ⟨z.val-s,by omega⟩
  have e : z = w.site i := Fin.ext (by dsimp [site,i]; omega)
  rw [e,←w.site_flip i]
  change s+(w.flip i).val < s+d ↔ s+i.val < s+d
  simpa only [Nat.add_lt_add_iff_left] using localCut i

theorem prefix_cut (av : Avoids p) {d : ℕ} (hd : d ≤ L)
    (high : ∀ i, i.val < d → L ≤ (w.perm av i).val+d) : boundary p (s+d) := by
  have left (i : Fin L) (lt : i.val < d) : (w.flip i).val < d := by
    have H := high i lt
    change L ≤ L-((w.flip i).val+1)+d at H
    have := (w.flip i).isLt
    omega
  exact w.lift_cut hd (fun i => ⟨fun h => (w.flip_twice av i) ▸ left _ h,left _⟩)

theorem suffix_cut (av : Avoids p) {d : ℕ} (hd : d ≤ L)
    (low : ∀ i, L ≤ i.val+d → (w.perm av i).val < d) : boundary p (s+(L-d)) := by
  have right (i : Fin L) (hi : L-d ≤ i.val) : L-d ≤ (w.flip i).val := by
    have H := low i (by omega)
    change L-((w.flip i).val+1)<d at H
    omega
  apply w.lift_cut (Nat.sub_le _ _)
  intro i
  have fwd := right i
  have rev := right (w.flip i)
  rw [w.flip_twice av i] at rev
  omega

end Window
end CyclicEndpoints.Fold

end

section

/-! Extract an actual collar letter from a folded interval between
successive paired cuts. Neither orbit transitivity nor pattern avoidance
of the local standardized permutations is assumed. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m k x y : ℕ} {p : Perm (Fin (m+1))}
variable (w : Window p (x+1) (2*k)) (z : Window p y (2*k))

private def embedL : Fin (2*k+1) ↪ Fin (m+1) where
  toFun i := ⟨x+i.val,by have f := w.fit; omega⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

private def embedR : Fin (2*k+1) ↪ Fin (m+1) :=
  (embedL w).trans Fin.revPerm.toEmbedding

private theorem left_site (j : Fin (2*k)) : embedL w j.succ = w.site j :=
  Fin.ext (by change x+(j.val+1)=x+1+j.val; omega)

variable (placement : x+2*k+y=m+1)
include placement in
private theorem right_site (j : Fin (2*k)) : embedR w j.castSucc = z.site j.rev := by
  apply Fin.ext
  change m+1-(x+j.val+1)=y+(2*k-(j.val+1))
  have := j.isLt
  omega

variable (separated : 2*(x+2*k) < m)
include placement separated in
/-- Boundaries in the first (left) row are offset one site relative to
the second row in folded coordinates. The upper and lower endpoints
of both windows are required to be genuine cuts. The successive-cut
hypothesis is phrased in the original permutation's boundary coordinates. -/
def segment_letter (one : Eligible p) (positive : 0<k)
    (unmarkedL : ∀ i, blockFlip p (w.site i) ≠ w.site i)
    (unmarkedR : ∀ i, blockFlip p (z.site i) ≠ z.site i)
    (successive : ∀ d, 0<d → d<2*k →
      ¬(boundary p (x+1+d) ∧ boundary p (y+(2*k-d)))) : Letters k := by
  let a := w.perm one.1
  let b := z.perm one.1
  refine ⟨⟨a,b⟩,w.avoids one.1,z.avoids one.1,?_,?_,?_⟩
  · intro d hd small hit
    exact successive d hd small ⟨w.prefix_cut one.1 small.le hit.1,z.suffix_cut one.1 small.le hit.2⟩
  · exact (by omega : 0<2*k)
  · have whole : Fin.revPerm * blockFlip p = p := Equiv.ext (fun j => Fin.rev_rev _)
    apply port_from_rows a b Fin.revPerm (blockFlip p) (blockFlip_involutive one.1)
      (by simpa only [whole] using one.2) (embedL w) (embedR w)
    · intro i j eq
      have eff := congrArg Fin.val eq
      change x+i.val=m+1-(x+j.val+1) at eff
      have := i.isLt
      have := j.isLt
      omega
    · intro i
      rfl
    · intro i
      exact Fin.rev_rev _
    · intro i
      change blockFlip p (embedL w i.succ)=embedL w ((w.perm one.1) i).rev.succ
      rw [left_site,left_site,w.perm_rev one.1]
      exact (w.site_flip i).symm
    · intro i
      change blockFlip p (embedR w i.castSucc)=embedR w ((z.perm one.1) i.rev).castSucc
      rw [right_site w z placement,right_site w z placement,z.perm_rev one.1]
      exact (z.site_flip i.rev).symm
    · intro i
      rw [left_site]
      exact unmarkedL i
    · intro i
      rw [right_site w z placement]
      exact unmarkedR i.rev

end CyclicEndpoints.Fold

end

section

/-! Decoding all boundary bits from a letter, and reflecting the entire
permutation to orient the staggered interval. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} (p : Perm (Fin (m+1)))

def mirrored := Fin.revPerm*p*Fin.revPerm

@[simp] theorem mirrored_apply (i : Fin (m+1)) : mirrored p i = (p i.rev).rev := rfl

theorem mirrored_eligible (E : Eligible p) : Eligible (mirrored p) := by
  constructor
  · apply (avoids_iff_between _).mpr
    intro i j k ij jk up
    obtain ⟨l,r⟩ := (avoids_iff_between p).mp E.1 _ _ _ (Fin.rev_lt_rev.mpr jk)
      (Fin.rev_lt_rev.mpr ij) (Fin.rev_lt_rev.mp up)
    exact ⟨Fin.rev_lt_rev.mpr r,Fin.rev_lt_rev.mpr l⟩
  · intro i j
    change (Fin.revPerm*p*Fin.revPerm⁻¹).SameCycle i j
    exact Perm.sameCycle_conj.mpr (E.2 _ _)

theorem boundary_mirrored {x : ℕ} (hx : x ≤ m+1) :
    boundary (mirrored p) x ↔ boundary p (m+1-x) := by
  have step (i : Fin (m+1)) : blockFlip (mirrored p) i = (blockFlip p i.rev).rev := by
    change ((p i.rev).rev).rev = _
    rw [Fin.rev_rev]
    exact (Fin.rev_rev _).symm
  have flip (i : Fin (m+1)) : i.rev.val<x ↔ ¬i.val < m+1-x := by
    change m+1-(i.val+1)<x ↔ ¬i.val < m+1-x
    have := i.isLt
    omega
  constructor
  · intro h i
    have hi := h i.rev
    rw [step,Fin.rev_rev,flip,flip] at hi
    exact not_iff_not.mp hi
  · intro h i
    have lo := h i.rev
    rw [step,flip,show i=i.rev.rev from (Fin.rev_rev _).symm,flip]
    simpa using not_congr lo

theorem Window.prefix_iff {p : Perm (Fin (m+1))} {s L d : ℕ} (w : Window p s L)
    (av : Avoids p) (hd : d ≤ L) :
    boundary p (s+d) ↔ ∀ i, i.val < d → L ≤ (w.perm av i).val+d := by
  refine ⟨?_,w.prefix_cut av hd⟩
  intro cut i below
  have bound := (cut (w.site i)).mpr (show s+i.val<s+d by omega)
  rw [←w.site_flip] at bound
  change s+(w.flip i).val<s+d at bound
  change L ≤ L-((w.flip i).val+1)+d
  have := (w.flip i).isLt
  omega

theorem Window.suffix_iff {p : Perm (Fin (m+1))} {s L d : ℕ} (w : Window p s L)
    (av : Avoids p) (hd : d ≤ L) :
    boundary p (s+(L-d)) ↔ ∀ i, L ≤ i.val+d → (w.perm av i).val < d := by
  refine ⟨?_,w.suffix_cut av hd⟩
  intro cut i below
  have bound := mt (cut (w.site i)).mp (show ¬ s+i.val<s+(L-d) by omega)
  rw [←w.site_flip] at bound
  change ¬ s+(w.flip i).val<s+(L-d) at bound
  change L-((w.flip i).val+1)<d
  have := (w.flip i).isLt
  omega

end CyclicEndpoints.Fold

end

section

/-! Pair folded boundary coordinates globally, starting at one. A regular
cell has no mark in either of its two positions. Any two regular cells
carrying cuts on both rows enclose an interval free of folded marks. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

theorem outside_equal {a b : ℕ} (ab : a ≤ b) (eq : outside p a=outside p b) :
    past p a=past p b ∧ past p (m+1-a)=past p (m+1-b) := by
  have l := past_mono p ab
  have r := past_mono p (show m+1-b ≤ m+1-a by omega)
  have cardL := Finset.card_le_card l
  have cardR := Finset.card_le_card r
  have maxR := Finset.card_le_card (Finset.filter_subset (fun i : Fin (m+1) => i.val < m+1-a) (markers p))
  change (past p (m+1-a)).card ≤ _ at maxR
  unfold outside at eq
  exact ⟨Finset.eq_of_subset_of_card_le l (by omega),(Finset.eq_of_subset_of_card_le r (by omega)).symm⟩

def carrier (j : ℕ) := 2*j+1

def regular (p : Perm (Fin (m+1))) (j : ℕ) :=
  outside p (carrier j)=outside p (carrier j+2)

def paired (p : Perm (Fin (m+1))) (j : ℕ) :=
  regular p j ∧
  (boundary p (carrier j) ∨ boundary p (carrier j+1)) ∧
  (boundary p (m+1-carrier j) ∨ boundary p (m+1-(carrier j+1)))

theorem quiet_between {a b x y : ℕ} (ab : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
    (same : outside p a=outside p b) : outside p x=outside p y := by
  have one := outside_mono p ab
  have two := outside_mono p xy
  have three := outside_mono p yb
  omega

theorem parity_same (av : Avoids p) {x y : ℕ} (xy : x ≤ y) (ym : y ≤ m+1)
    (quiet : outside p x=outside p y) :
    (boundary p x → boundary p y → x%2=y%2) ∧
    (boundary p (m+1-x) → boundary p (m+1-y) → (m+1-x)%2=(m+1-y)%2) := by
  obtain ⟨L,R⟩ := outside_equal xy quiet
  constructor
  · intro a b
    rw [boundary_parity p av (xy.trans ym) a,boundary_parity p av ym b,L]
  · intro a b
    rw [boundary_parity p av (Nat.sub_le ..) a,boundary_parity p av (Nat.sub_le ..) b,R]

theorem paired_value (hp : Eligible p) {j : ℕ} (hj : j < m/4) (both : paired p j) :
    outside p (carrier j)=1 := by
  let x := carrier j
  obtain ⟨reg,left,right⟩ := both
  have xm : 2*(x+1) < m+1 := by dsimp [x,carrier]; omega
  have x0 : 0 < x := by dsimp [x,carrier]; omega
  have quiet : outside p x=outside p (x+1) :=
    quiet_between (by omega : x ≤ x) (by omega) (by omega : x+1 ≤ x+2) reg
  obtain ⟨L,R⟩ := outside_equal (by omega : x ≤ x+1) quiet
  apply (staggered_iff_one p hp (by omega : 2*x ≤ m+1)).mp
  change (past p x).card%2 ≠ ((past p (m+1-x)).card+(m+1))%2
  change (boundary p x ∨ boundary p (x+1)) at left
  change (boundary p (m+1-x) ∨ boundary p (m+1-(x+1))) at right
  rcases left with left|left <;> rcases right with right|right
  · exact (no_opposite_cuts p hp.2 x0 (by omega) ⟨left,right⟩).elim
  · have a := boundary_parity p hp.1 (by omega) left
    have b := boundary_parity p hp.1 (Nat.sub_le ..) right
    rw [←R] at b
    omega
  · have a := boundary_parity p hp.1 (by omega) left
    have b := boundary_parity p hp.1 (Nat.sub_le ..) right
    rw [←L] at a
    omega
  · exact (no_opposite_cuts p hp.2 (by omega : 0 < x+1) (by omega) ⟨left,right⟩).elim

theorem corridor_quiet (hp : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (ei : paired p i) (ej : paired p j) :
    outside p (carrier i)=outside p (carrier j+2) := by
  rw [←ej.1,paired_value hp (ij.trans_lt jm) ei,paired_value hp jm ej]

end CyclicEndpoints.Fold

end

section

/-! Extracting and decoding a complete tile between consecutive regular
paired cells. The opposite orientation is handled by global reflection. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

private theorem no_mark_between {a b : ℕ} (same : past p a=past p b)
    (z : Fin (m+1)) (az : a ≤ z.val) (zb : z.val < b) : blockFlip p z ≠ z := by
  intro fixed
  have hit : z∈past p b := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed⟩,zb⟩
  rw [←same] at hit
  exact (not_lt_of_ge az) (Finset.mem_filter.mp hit).2

theorem oriented_tile (one : Eligible p) {i j : ℕ} (ij : i < j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (successive : ∀ h, i < h → h < j → ¬paired p h)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    ∃ l : Letters (j-i), ∀ d ≤ 2*(j-i),
      (boundary p (carrier i+1+d) ↔ ∀ z, z.val < d → 2*(j-i) ≤ (l.val.1 z).val+d) ∧
      (boundary p (m+1-carrier i-d) ↔ ∀ z, 2*(j-i) ≤ z.val+d → (l.val.2 z).val < d) := by
  let x := carrier i
  let X := carrier j
  let L := 2*(j-i)
  let y := m+1-X
  have sep : 2*X < m := by dsimp [X,carrier]; omega
  have dx : x+L=X := by dsimp [x,X,L,carrier]; omega
  have xx : x < X := by dsimp [x,X,carrier]; omega
  have same := corridor_quiet one ij.le jm first last
  change outside p x=outside p (X+2) at same
  have span {a b : ℕ} (lo : x ≤ a) (ord : a ≤ b) (hi : b ≤ X+2) :
      outside p a=outside p b := quiet_between lo ord hi same
  have endL : boundary p (X+1) := by
    rcases last.2.1 with low|up
    · have par := (parity_same one.1 (by omega : x+1 ≤ X) (by omega) (span (by omega) (by omega) (by omega))).1 leftUp low
      dsimp [x,X,carrier] at par
      omega
    · exact up
  have endR : boundary p y := by
    rcases last.2.2 with low|up
    · exact low
    · have par := (parity_same one.1 (by omega : x ≤ X+1) (by omega) (span (by omega) (by omega) (by omega))).2 rightLow up
      dsimp [x,X,carrier] at par sep
      omega
  let w : Window p (x+1) L := ⟨by omega,leftUp,by rwa [show x+1+L=X+1 by omega]⟩
  let z : Window p y L := ⟨by dsimp [y]; omega,endR,by rwa [show y+L=m+1-x by dsimp [y]; omega]⟩
  obtain ⟨pastLeft,pastRight⟩ := outside_equal (by omega : x ≤ X+2) same
  have unL (a : Fin L) : blockFlip p (w.site a) ≠ w.site a := by
    apply no_mark_between pastLeft
    · change x ≤ x+1+a.val; omega
    · change x+1+a.val < X+2; have := a.isLt; omega
  have unR (a : Fin L) : blockFlip p (z.site a) ≠ z.site a := by
    apply no_mark_between pastRight.symm
    · change m+1-(X+2) ≤ y+a.val; dsimp [y]; omega
    · change y+a.val < m+1-x; dsimp [y]; have := a.isLt; omega
  have primitive (d : ℕ) (pos : 0 < d) (short : d < L) :
      ¬(boundary p (x+1+d) ∧ boundary p (y+(L-d))) := by
    rintro ⟨cutL,cutR⟩
    have par := (parity_same one.1 (by omega : x+1 ≤ x+1+d) (by omega)
      (span (by omega) (by omega) (by omega))).1 leftUp cutL
    let h := i+d/2
    have ih : i < h := by dsimp [h]; omega
    have hj : h < j := by dsimp [h,L] at *; omega
    have hc : carrier h=x+d := by dsimp [carrier,x,h]; omega
    apply successive h ih hj
    refine ⟨span ?_ (by omega) ?_,Or.inr ?_,Or.inl ?_⟩
    · rw [hc]; omega
    · rw [hc]; omega
    · rwa [hc,show x+d+1=x+1+d by omega]
    · rwa [hc,show m+1-(x+d)=y+(L-d) by dsimp [y]; omega]
  let tile := segment_letter w z (by dsimp [y]; omega) (by omega) one (by omega) unL unR primitive
  refine ⟨tile,fun d small => ⟨?_,?_⟩⟩
  · exact w.prefix_iff one.1 small
  · change boundary p (m+1-x-d) ↔ _
    rw [show m+1-x-d=y+(L-d) by dsimp [y]; change d ≤ L at small; omega]
    exact z.suffix_iff one.1 small

end CyclicEndpoints.Fold

end

section

/-! The growth and proportion reductions for Question 4.13 of Laudone.
The two combinatorial encoding inequalities appear explicitly as hypotheses.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Renewal
open Filter Topology
open scoped BigOperators

variable (h : ℕ → ℕ)

theorem words_upper (loc : ∀ k, h (k+1) ≤ 3^k) (m : ℕ) : words h m ≤ 4^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [words_succ]
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), 3^i * 4^(n-i) := by
          exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (loc i) (ih _ (by omega)))
        _ = 4^(n+1) - 3^(n+1) := by
          simpa using geom_sum₂_mul_of_le (by decide : (3:ℕ) ≤ 4) (n+1)
        _ ≤ _ := Nat.sub_le _ _

theorem words_log_limit_of_upper (one : 0 < h 1) (U : ℕ) (hU : 1≤U) (bound : ∀ n, words h n ≤ U^n) :
    ∃ E : ℝ, Tendsto (fun n : ℕ => Real.log (words h n) / n) atTop (𝓝 E) := by
  let u (n : ℕ) : ℝ := -Real.log (words h n)
  have pos (k : ℕ) : 0 < (words h k:ℝ) := by exact_mod_cast words_pos h one k
  have sub : Subadditive u := by
    intro m n
    change -Real.log _ ≤ -Real.log _ + -Real.log _
    have le : (words h m : ℝ) * words h n ≤ words h (m+n) := by exact_mod_cast words_super h m n
    have H := Real.log_le_log (mul_pos (pos m) (pos n)) le
    rw [Real.log_mul (pos m).ne' (pos n).ne'] at H
    linarith
  have bdd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log U, ?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simpa using Real.log_nonneg (by exact_mod_cast hU : (1:ℝ) ≤ U)
    | succ k =>
      have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
      apply (le_div_iff₀ hk).mpr
      change -Real.log U * _ ≤ -Real.log _
      have g : (words h (k+1):ℝ) ≤ (U:ℝ)^(k+1) := by exact_mod_cast bound (k+1)
      have L := Real.log_le_log (pos _) g
      rw [Real.log_pow] at L
      linarith
  refine ⟨-sub.lim, ?_⟩
  have H := (sub.tendsto_lim bdd).neg
  change Tendsto (fun n : ℕ => -(-Real.log (words h n) / n)) atTop (𝓝 (-sub.lim)) at H
  simpa only [neg_div,neg_neg] using H

theorem words_log_limit (one : 0 < h 1) (loc : ∀ k, h (k+1) ≤ 3^k) :
    ∃ E : ℝ, Tendsto (fun n : ℕ => Real.log (words h n) / n) atTop (𝓝 E) :=
  words_log_limit_of_upper h one 4 (by decide) (words_upper h loc)

private theorem div_four_ratio :
    Tendsto (fun n : ℕ => ((n/4:ℕ):ℝ) / ((n:ℝ)+1)) atTop (𝓝 (1/4:ℝ)) := by
  have base := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have bot : Tendsto (fun n : ℕ => (1/4:ℝ) - 1/((n:ℝ)+1)) atTop (𝓝 (1/4)) := by
    simpa using (tendsto_const_nhds (x := (1/4:ℝ)) (f := atTop)).sub base
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le bot tendsto_const_nhds
  · intro n
    have hN : ((n:ℕ):ℝ) ≤ 4*(n/4:ℕ)+3 := by exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
    have hp : 0 < (n:ℝ)+1 := by positivity
    field_simp
    linarith
  · intro n
    have hN : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4) ≤ n by omega)
    have hp : 0 < (n:ℝ)+1 := by positivity
    apply (div_le_iff₀ hp).mpr
    linarith

theorem sandwich_roots {w a : ℕ → ℕ} {E K : ℝ}
    (pos : ∀ n, 0 < w n) (hK : 0 < K)
    (lim : Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 E))
    (lo : ∀ n, w (n/4) ≤ a n)
    (hi : ∀ n, (a n : ℝ) ≤ K * w (n/4)) :
    Tendsto (fun n : ℕ => (a n:ℝ) ^ (1/((n:ℝ)+1))) atTop (𝓝 (Real.exp (E/4))) := by
  have grow : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    exact tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨4*k,fun n hn => by omega⟩)
  have scaled : Tendsto (fun n : ℕ => Real.log (w (n/4)) / ((n:ℝ)+1)) atTop (𝓝 (E/4)) := by
    have prod := (lim.comp grow).mul div_four_ratio
    rw [show E/4=E*(1/4) by ring]
    refine prod.congr' (eventually_atTop.2 ⟨4,fun n hn => ?_⟩)
    change Real.log _ / ((n/4:ℕ):ℝ) * (_ / _) = _
    have hp : ((n/4:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n/4 ≠ 0 by omega)
    field_simp
  have tiny : Tendsto (fun n : ℕ => Real.log K / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log K) (f := atTop)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have pos' (n : ℕ) : 0 < (w n:ℝ) := by exact_mod_cast pos n
  have pa (n : ℕ) : 0 < (a n:ℝ) := by exact_mod_cast ((pos _).trans_le (lo n))
  have logs : Tendsto (fun n : ℕ => Real.log (a n) / ((n:ℝ)+1)) atTop (𝓝 (E/4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le scaled (by simpa using tiny.add scaled)
    · intro n
      exact div_le_div_of_nonneg_right (Real.log_le_log (pos' _) (by exact_mod_cast lo n)) (by positivity)
    · intro n
      dsimp only
      rw [←add_div,← Real.log_mul hK.ne' (pos' _).ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log (pa n) (hi n)) (by positivity)
  simpa [Function.comp_def,Real.rpow_def_of_pos,pa,div_eq_mul_inv] using (Real.continuous_exp.tendsto _).comp logs

/-- Conditional analytic reduction, with actual one-cycle permutations on both sides:
the splice injection gives the lower inequality and the fold encoding gives the upper one. -/
theorem question_4_13_of_encodings (one : 0 < h 1) (U : ℕ) (hU : 1≤U) (bound : ∀ n, words h n ≤ U^n)
    {K : ℝ} (hK : 0 < K)
    (splice : ∀ m, words h (m/4) ≤ (initial m).card)
    (fold : ∀ m, ((total (m+1)).card:ℝ) ≤ K * words h (m/4)) :
    (∃ G : ℝ, 0 < G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ) / (total (m+1)).card := by
  have lo (m : ℕ) := (splice m).trans_eq (first_last_equal m)
  have inc (m : ℕ) := Finset.card_le_card (Finset.filter_subset
    (fun p : Equiv.Perm (Fin (m+1)) => p (Fin.last m) = 0) (total (m+1)))
  change ∀ m, _ ≤ _ at inc
  have incl (m : ℕ) : (finalBlock m).card ≤ (total (m+1)).card := inc m
  obtain ⟨E,lim⟩ := words_log_limit_of_upper h one U hU bound
  refine ⟨⟨_,Real.exp_pos _,sandwich_roots (words_pos h one) hK lim lo (fun m =>
    (show ((finalBlock m).card:ℝ) ≤ (total (m+1)).card by exact_mod_cast incl m).trans (fold m)),sandwich_roots (words_pos h one) hK lim
      (fun m => (lo m).trans (incl m)) fold⟩,1/K,one_div_pos.mpr hK,?_⟩
  intro m
  have pt : 0 < ((total (m+1)).card:ℝ) := by
    exact_mod_cast (((words_pos h one _).trans_le (lo m)).trans_le (incl m))
  apply (le_div_iff₀ pt).mpr
  have H : ((total (m+1)).card:ℝ) ≤ K*(finalBlock m).card :=
    (fold m).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lo m) hK.le)
  field_simp
  linarith

end CyclicEndpoints.Renewal

end

section

/-! One solid pair of increasing blocks of each even length gives an
unconditional exponential lower bound for the endpoint-restricted count.
This is a subfamily of the collars in the local manuscript. -/

namespace CyclicEndpoints.Collar
open Equiv Fin.NatCast
open scoped BigOperators

theorem port_solid {L : ℕ} (hL : 0<L) (z : Fin (L+1)) :
    port (1 : Perm (Fin L)) 1 hL z = z-2 := by
  let rot := finRotate (L+1)
  have twice : rot (rot (port 1 1 hL z)) = z := by
    induction z using Fin.cases with
    | zero =>
      change finRotate (L+1) (finRotate (L+1) ⟨L-1,_⟩) = 0
      rw [finRotate_of_lt (by omega : L-1<L)]
      convert finRotate_last using 2
      apply Fin.ext
      dsimp
      omega
    | succ i =>
      by_cases hi : i.val=0
      · have ee : port (1 : Perm (Fin L)) 1 hL i.succ = Fin.last L := dif_pos hi
        rw [ee]
        change finRotate (L+1) (finRotate (L+1) (Fin.last L)) = i.succ
        rw [finRotate_last]
        change finRotate (L+1) ⟨0,_⟩ = i.succ
        rw [finRotate_of_lt hL]
        exact Fin.ext (by dsimp; omega)
      · have ee : port (1 : Perm (Fin L)) 1 hL i.succ = (⟨i.val-1,by omega⟩ : Fin L).castSucc := dif_neg hi
        rw [ee]
        change finRotate (L+1) (finRotate (L+1) ⟨i.val-1,_⟩) = i.succ
        rw [finRotate_of_lt (by omega : i.val-1<L),finRotate_of_lt (by omega : i.val-1+1<L)]
        exact Fin.ext (by dsimp; omega)
  have H : port 1 1 hL z + 1 + 1 = z := by simpa only [rot,finRotate_apply] using twice
  rw [eq_sub_iff_add_eq]
  simpa only [←one_add_one_eq_two,←add_assoc] using H

theorem solid_letter (k : ℕ) (hk : 0<k) : Nonempty (Letters k) := by
  have pos : 0<2*k := by omega
  have aid : Avoids (1 : Perm (Fin (2*k))) :=
    (avoids_iff_between _).mpr (fun i j k hij hjk _ => ⟨hij,hjk⟩)
  refine ⟨⟨(1,1),aid,aid,?_,⟨pos,?_⟩⟩⟩
  · intro d hd hlo test
    let i : Fin (2*k) := ⟨0,pos⟩
    have H := test.1 i hd
    change 2*k ≤ 0+d at H
    omega
  · intro i j
    let r := finRotate (2*k+1)
    have c : r.IsCycle := isCycle_finRotate_of_le (by omega)
    have sup : r.support = Finset.univ := support_finRotate_of_le (by omega)
    have ord : orderOf r = 2*k+1 := by rw [c.orderOf,sup]; simp
    have sq : (r^2).IsCycle := c.pow_iff.mpr (by rw [ord]; exact Nat.coprime_two_left.mpr ⟨k,rfl⟩)
    have supp : (r^2).support = Finset.univ := (c.support_pow_of_pos_of_lt_orderOf (by decide) (by omega)).trans sup
    have trans : (r^2).SameCycle i j :=
      sq.sameCycle (Perm.mem_support.mp (supp ▸ Finset.mem_univ _)) (Perm.mem_support.mp (supp ▸ Finset.mem_univ _))
    obtain ⟨n,hn⟩ := trans.inv.exists_nat_pow_eq
    refine ⟨n,?_⟩
    have act : port (1 : Perm (Fin (2*k))) 1 pos = ⇑((r^2)⁻¹) := by
      funext z
      rw [port_solid]
      apply (r^2).injective
      change (r^2) (z-2) = (r^2) ((r^2).symm z)
      rw [Equiv.apply_symm_apply]
      simp only [r,pow_two,Perm.mul_apply,finRotate_apply]
      rw [add_assoc,one_add_one_eq_two,sub_add_cancel]
    rw [act]
    exact hn

theorem words_mono {a b : ℕ → ℕ} (h : ∀ k, 0 < k → a k ≤ b k) (n : ℕ) :
    Renewal.words a n ≤ Renewal.words b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Renewal.words_succ,Renewal.words_succ]
      exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (h _ (by omega)) (ih _ (by omega)))

private theorem unit_sum (n : ℕ) : Renewal.words (fun _ => 1) (n+1) =
    ∑ i ∈ Finset.range (n+1), Renewal.words (fun _ => 1) i := by
  rw [Renewal.words_succ]
  simp only [one_mul]
  exact Finset.sum_range_reflect _ (n+1)

theorem solid_count (n : ℕ) : Renewal.words (fun _ => 1) (n+1) = 2^n := by
  induction n with
  | zero => simp [unit_sum]
  | succ n ih =>
    rw [unit_sum,Finset.sum_range_succ,←unit_sum,ih,pow_succ]; omega

/-- With j+1 units of size four after any nonempty seed, at least 2^j of
the genuine one-cycle avoiders have final singleton. -/
theorem final_exponential_lower (s j : ℕ) : 2^j ≤ (finalBlock (s+4*(j+1))).card := by
  rw [←first_last_equal,←solid_count]
  apply (words_mono (b:=fun k => Fintype.card (Letters k)) _ _).trans (renewal_splice s (j+1))
  intro k hk
  exact Fintype.card_pos_iff.mpr (solid_letter k hk)

end CyclicEndpoints.Collar

end

section

/-! Explicit remaining claims in Laudone Question 4.13. The table and the
upper fold are hypotheses, while the arithmetic certificate, lower encoding
and asymptotic comparison are verified below. -/

namespace CyclicEndpoints.Fold
open scoped BigOperators
open Filter Topology
open Collar Renewal

noncomputable def h (k : ℕ) := Fintype.card (Letters k)

theorem weights_pos (k : ℕ) (hk : 0<k) : 0<h k := Fintype.card_pos_iff.mpr (solid_letter k hk)

theorem words_bounded (j : ℕ) : words h j ≤ 16^j := by
  have lo := renewal_splice 0 j
  have inc := Finset.card_le_card (Finset.filter_subset (fun p : Equiv.Perm (Fin (4*j+1)) =>
    p 0=Fin.last (4*j)) (total (4*j+1)))
  have bound := total_binary_bound (4*j)
  have ans : words h j ≤ 2^(4*j) := (lo.trans_eq (congrArg (fun n => (initial n).card) (Nat.zero_add (4*j)))).trans (inc.trans bound)
  simpa [pow_mul] using ans

def sample : Fin 12 → ℕ := ![1,1,4,7,22,41,113,261,608,1525,3601,8975]

/-- Exact evaluation of the published twelve integers. The next theorem distinguishes
this arithmetic from their realization by disjoint pairs of cut sets. -/
theorem prefix_supercritical :
    1 ≤ ∑ i : Fin 12, (sample i:ℝ) / (3001/1000:ℝ)^(i.val+1) := by
  norm_num [sample,Fin.sum_univ_succ,Fin.val_succ]

noncomputable def fringe (k : ℕ) : ℝ := (1+(k:ℝ)^5)*3^k

theorem fringe_summable : Summable (fun k => fringe k / (3001/1000:ℝ)^k) := by
  let r : ℝ := 3/(3001/1000)
  have hr : ‖r‖<1 := by norm_num [r,Real.norm_eq_abs]
  have H := (summable_geometric_of_norm_lt_one hr).add (summable_pow_mul_geometric_of_norm_lt_one 5 hr)
  apply H.congr
  intro k
  change r^k+(k:ℝ)^5*r^k = _
  dsimp [r,fringe]
  rw [div_pow]
  ring

/-- Both claims of Question 4.13, with exactly the two outstanding inputs
displayed: the lower table for honest finite collars, and the folded-fringe
upper bound for the genuine cyclic permutations. -/
theorem question_of_fold_and_prefix
    (letters : ∀ i : Fin 12, sample i ≤ h (i.val+1))
    {A : ℝ} (hA : 0<A)
    (fold : ∀ m : ℕ, ((total (m+1)).card:ℝ) ≤
      A * ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k)) :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card := by
  let B : ℝ := 3001/1000
  have hb : 1≤B := by norm_num [B]
  have pos : 0<B := by linarith
  have hg (k) : 0≤fringe k := by dsimp [fringe]; positivity
  have test : 1 ≤ ∑ k ∈ Finset.range 12, (h (k+1):ℝ)/B^(k+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply prefix_supercritical.trans
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right
      (by exact_mod_cast letters i) (pow_nonneg pos.le _))
  have low := words_lower h (weights_pos 1 (by decide)) hb 12 test
  let K := B^12 * ∑' k, fringe k/B^k
  have kpos : 0 < K := by
    apply mul_pos (pow_pos pos _)
    apply Summable.tsum_pos fringe_summable (fun k => div_nonneg (hg k) (pow_nonneg pos.le _)) 0
    norm_num [fringe]
  apply question_4_13_of_encodings h (weights_pos 1 (by decide)) 16 (by decide) words_bounded
    (mul_pos hA kpos) all_sizes_splice
  intro m
  have H := convolution_bound h pos (pow_nonneg pos.le 12) low fringe hg fringe_summable (m/4)
  calc _ ≤ _ := fold m
       _ ≤ A*(K*words h (m/4)) := mul_le_mul_of_nonneg_left H hA.le
       _ = _ := by ring

end CyclicEndpoints.Fold

end

section

/-! Counting a folded description with five bounded fringe lengths, three
possibilities per fringe cell, a finite number of end conventions, and a
word of genuine extracted collars. -/

namespace CyclicEndpoints.Fold
open Equiv Collar Renewal
open scoped BigOperators

abbrev Tile := Σ k : ℕ, Letters (k+1)

def weight : List Tile → ℕ
  | [] => 0
  | t::ws => (t.1+1)+weight ws

private noncomputable def wordStep (q : ℕ) :
    (Σ i : Fin (q+1), Letters (i.val+1) × Fin (words h (q-i.val))) ≃ Fin (words h (q+1)) :=
  (Fintype.equivFin _).trans (finCongr (by
    rw [Fintype.card_sigma,words_succ,←Fin.sum_univ_eq_sum_range]
    simp [Fintype.card_prod,h]))

noncomputable def decodeWord (q : ℕ) (id : Fin (words h q)) : List Tile := match q with
  | 0 => []
  | j+1 =>
    let z := (wordStep j).symm id
    ⟨z.1.val,z.2.1⟩ :: decodeWord (j-z.1.val) z.2.2
termination_by q
decreasing_by omega

/-- Every list of extracted letters is representable by an integer below
the genuine renewal count at its own total weight. -/
theorem word_representable (ws : List Tile) :
    ∃ id : Fin (words h (weight ws)), decodeWord (weight ws) id=ws := by
  induction ws with
  | nil =>
    change ∃ id : Fin (words h 0), decodeWord 0 id = []
    refine ⟨⟨0,by rw [words_zero]; decide⟩,?_⟩
    rw [decodeWord.eq_def]
  | cons t ws ih =>
    obtain ⟨id,eq⟩ := ih
    let q := t.1+weight ws
    have val : weight (t::ws)=q+1 := by simp [weight,q]; omega
    rw [val]
    let i : Fin (q+1) := ⟨t.1,by dsimp [q]; omega⟩
    have idx : q-i.val=weight ws := by dsimp [q,i]; omega
    let tail : Fin (words h (q-i.val)) := Fin.cast (congrArg (words h) idx.symm) id
    let entry := wordStep q ⟨i,t.2,tail⟩
    refine ⟨entry,?_⟩
    rw [decodeWord]
    have dec : (wordStep q).symm entry = ⟨i,t.2,tail⟩ := (wordStep q).symm_apply_apply _
    rw [dec]
    apply congrArg (List.cons t)
    have transported {a b : ℕ} (e : a=b) (j : Fin (words h a)) :
        decodeWord b (Fin.cast (congrArg (words h) e) j)=decodeWord a j := by subst b; rfl
    exact (transported idx.symm id).trans eq

/-- A finite convention records boundary marks, unmatched positions and
orientations. The five length coordinates locate all aligned intervals
and the two ends of the staggered interval. -/
abbrev FringeCode (conventions q : ℕ) :=
  Σ k : Fin (q+1), Fin conventions × (Fin 5 → Fin (k.val+1)) ×
    (Fin k.val → Fin 3) × Fin (words h (q-k.val))

theorem fringe_code_bound (C q : ℕ) :
    (Fintype.card (FringeCode C q):ℝ) ≤ (32*C:ℝ) *
      ∑ k ∈ Finset.range (q+1), fringe k * words h (q-k) := by
  have poly (k : ℕ) : ((k:ℝ)+1)^5≤32*(1+(k:ℝ)^5) := by
    rcases k with _|k
    · norm_num
    · have hle : ((k.succ:ℕ):ℝ)+1 ≤ 2*((k.succ:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      calc _ ≤ (2*((k.succ:ℕ):ℝ))^5 := pow_le_pow_left₀ (by positivity) hle _
           _ = 32*((k.succ:ℕ):ℝ)^5 := by ring
           _ ≤ _ := by change 32*((k.succ:ℕ):ℝ)^5 ≤ 32*(1+((k.succ:ℕ):ℝ)^5); linarith
  change (Fintype.card (Σ k : Fin (q+1), _):ℝ) ≤ _
  rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  push_cast
  apply Finset.sum_le_sum
  intro i _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,fringe]
  push_cast
  calc _ ≤ (C:ℝ)*(32*(1+(i.val:ℝ)^5))*(3^i.val)*(words h (q-i.val)) := by
         have H := mul_le_mul_of_nonneg_left (poly i.val) (Nat.cast_nonneg C)
         have H' := mul_le_mul_of_nonneg_right H (by positivity : (0:ℝ) ≤ 3^i.val)
         simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right H' (Nat.cast_nonneg _))
       _ = _ := by ring

/-- An injection into these explicitly counted finite codes is sufficient
for the outstanding global folded-fringe estimate. -/
theorem fold_of_codes (C : ℕ) (cover : ∀ m, ↥(total (m+1)) ↪ FringeCode C (m/4)) :
    ∀ m, ((total (m+1)).card:ℝ) ≤ (32*C:ℝ) *
      ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k) := by
  intro m
  have bound := Fintype.card_le_of_injective _ (cover m).injective
  have base : (total (m+1)).card ≤ Fintype.card (FringeCode C (m/4)) := by simpa using bound
  exact (Nat.cast_le.mpr base).trans (fringe_code_bound C (m/4))

end CyclicEndpoints.Fold

end

section

/-! A single ordered word of genuine collars recovers every complete
folded boundary cell from the first paired cut to the last paired cut. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

def TileSpec (p : Perm (Fin (m+1))) (i : ℕ) (t : Tile) : Prop :=
  ¬boundary p (carrier i) ∧ ∀ d ≤ 2*(t.1+1),
    (boundary p (carrier i+1+d) ↔ ∀ z, z.val < d → 2*(t.1+1) ≤ (t.2.val.1 z).val+d) ∧
    (boundary p (m+1-carrier i-d) ↔ ∀ z, 2*(t.1+1) ≤ z.val+d → (t.2.val.2 z).val < d)

def realizes (p : Perm (Fin (m+1))) (i : ℕ) : List Tile → Prop
  | [] => True
  | t::ws => TileSpec p i t ∧ realizes p (i+(t.1+1)) ws

def agreeAt (p p' : Perm (Fin (m+1))) (j : ℕ) : Prop :=
  ∀ d ≤ 1, (boundary p (carrier j+d) ↔ boundary p' (carrier j+d)) ∧
    (boundary p (m+1-(carrier j+d)) ↔ boundary p' (m+1-(carrier j+d)))

theorem spec_agree {i j : ℕ} {t : Tile} (lo : i ≤ j) (hi : j < i+(t.1+1))
    (a : TileSpec p i t) (b : TileSpec p' i t) : agreeAt p p' j := by
  intro e bound
  have g : carrier j=carrier i+2*(j-i) := by unfold carrier; omega
  rw [g]
  constructor
  · by_cases zero : 2*(j-i)+e=0
    · have eq : carrier i+2*(j-i)+e=carrier i := by omega
      rw [eq]
      exact iff_of_false a.1 b.1
    · let d := 2*(j-i)+e-1
      have eq : carrier i+2*(j-i)+e=carrier i+1+d := by dsimp [d]; omega
      have cap : d ≤ 2*(t.1+1) := by dsimp [d]; omega
      rw [eq]
      exact ((a.2 d cap).1).trans ((b.2 d cap).1).symm
  · let d := 2*(j-i)+e
    have eq : m+1-(carrier i+2*(j-i)+e)=m+1-carrier i-d := by dsimp [d]; omega
    have cap : d ≤ 2*(t.1+1) := by dsimp [d]; omega
    rw [eq]
    exact ((a.2 d cap).2).trans ((b.2 d cap).2).symm

theorem realizes_agree (ws : List Tile) {i j : ℕ} (lo : i ≤ j) (hi : j < i+weight ws)
    (a : realizes p i ws) (b : realizes p' i ws) : agreeAt p p' j := by
  induction ws generalizing i with
  | nil => simp [weight] at hi; omega
  | cons t ws ih =>
    obtain ⟨left,rest⟩ := a
    obtain ⟨left',rest'⟩ := b
    by_cases early : j < i+(t.1+1)
    · exact spec_agree lo early left left'
    · apply ih (by omega) _ rest rest'
      simp only [weight] at hi
      omega

theorem reaches_next (one : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    boundary p (carrier j+1) ∧ boundary p (m+1-carrier j) := by
  by_cases same : i=j
  · subst j; exact ⟨leftUp,rightLow⟩
  have ord : i<j := by omega
  have quiet := corridor_quiet one ij jm first last
  have span {a b : ℕ} (lo : carrier i ≤ a) (ord : a ≤ b) (hi : b ≤ carrier j+2) :
      outside p a=outside p b := quiet_between lo ord hi quiet
  constructor
  · rcases last.2.1 with low|up
    · have par := (parity_same one.1 (by unfold carrier; omega : carrier i+1 ≤ carrier j)
        (by unfold carrier; omega) (span (by omega) (by unfold carrier; omega) (by omega))).1 leftUp low
      unfold carrier at par; omega
    · exact up
  · rcases last.2.2 with low|up
    · exact low
    · have par := (parity_same one.1 (by unfold carrier; omega : carrier i ≤ carrier j+1)
        (by unfold carrier; omega) (span (by omega) (by unfold carrier; omega) (by omega))).2 rightLow up
      unfold carrier at par; omega

theorem corridor_word (one : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    ∃ ws, weight ws=j-i ∧ realizes p i ws := by
  classical
  by_cases equal : i=j
  · exact ⟨[],by simp [weight,equal],trivial⟩
  have positive : i<j := by omega
  let prop (b : ℕ) := i<b ∧ paired p b
  have witness : ∃ b, prop b := ⟨j,positive,last⟩
  let b := Nat.find witness
  have f : prop b := Nat.find_spec witness
  have ib := f.1
  have bj : b ≤ j := Nat.find_min' witness ⟨positive,last⟩
  have successive (h : ℕ) (ih : i<h) (hb : h<b) : ¬paired p h :=
    fun ph => (Nat.find_min witness hb) ⟨ih,ph⟩
  have tileExists := oriented_tile one ib (bj.trans_lt jm) first f.2 successive leftUp rightLow
  obtain ⟨up,low⟩ := reaches_next one ib.le (bj.trans_lt jm) first f.2 leftUp rightLow
  obtain ⟨ws,w,rw'⟩ := corridor_word one bj jm f.2 last up low
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b-i ≠ 0 by omega)
  rw [hk] at tileExists
  obtain ⟨l,decode⟩ := tileExists
  let t : Tile := ⟨k,l⟩
  have add : i+(k+1)=b := by omega
  refine ⟨t::ws,?_,?_,?_⟩
  · change (k+1)+weight ws=j-i; omega
  · constructor
    · exact fun cut => (no_opposite_cuts p one.2 (by unfold carrier; omega : 0 < carrier i)
        (by unfold carrier; omega)) ⟨cut,rightLow⟩
    · exact decode
  · change realizes p (i+(k+1)) ws
    rwa [add]
termination_by j-i
decreasing_by omega

end CyclicEndpoints.Fold

end

section

/-! Outside the extracted corridor, a regular cell that is not doubly
cut needs only one ternary symbol; marked cells carry their four bits. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

def radius (z : Fin (m+1)) := min z.val (m-z.val)
def homeCell (z : Fin (m+1)) := (radius z-1)/2
abbrev Quad := Fin 2 → Bool × Bool
noncomputable def quad (p : Perm (Fin (m+1))) (j : ℕ) : Quad := by
  classical exact fun e => (decide (boundary p (carrier j+e.val)),decide (boundary p (m+1-(carrier j+e.val))))

theorem agree_of_quad {j : ℕ} (e : quad p j=quad p' j) : agreeAt p p' j := by
  classical
  intro d lim
  have H := congrFun e (⟨d,by omega⟩ : Fin 2)
  have L := congrArg Prod.fst H
  have R := congrArg Prod.snd H
  exact ⟨by simpa [quad] using L,by simpa [quad] using R⟩

theorem quiet_marks {a b : ℕ} (ab : a ≤ b)
    (quiet : outside p a=outside p b) (z : Fin (m+1)) (mark : z ∈ markers p) :
    radius z < a ∨ b ≤ radius z := by
  obtain ⟨left,right⟩ := outside_equal ab quiet
  by_contra! bad
  unfold radius at bad
  have zcap := z.isLt
  by_cases near : z.val ≤ m-z.val
  · rw [min_eq_left near] at bad
    have inc : z ∈ past p b := Finset.mem_filter.mpr ⟨mark,bad.2⟩
    rw [←left] at inc
    exact (not_lt_of_ge bad.1) (Finset.mem_filter.mp inc).2
  · rw [min_eq_right (by omega)] at bad
    have inc : z ∈ past p (m+1-a) := Finset.mem_filter.mpr ⟨mark,by omega⟩
    rw [right] at inc
    have := (Finset.mem_filter.mp inc).2
    omega

theorem irregular_has_mark {j : ℕ} (hj : j < m/4) (bad : ¬regular p j) :
    ∃ z ∈ markers p, homeCell z=j := by
  classical
  let x := carrier j
  have xm : 2*(x+1) < m+1 := by dsimp [x,carrier]; omega
  by_contra! none
  have avoid (z : Fin (m+1)) (mem : z∈markers p) : radius z < x ∨ x+2 ≤ radius z := by
    have H := none z mem
    dsimp [homeCell] at H
    dsimp [x,carrier]
    omega
  apply bad
  change outside p x=outside p (x+2)
  have left : past p x=past p (x+2) := by
    ext z
    simp only [past,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,by omega⟩
    · rintro ⟨hm,hz⟩
      obtain H|H := avoid z hm <;> unfold radius at H <;> exact ⟨hm,by omega⟩
  have right : past p (m+1-x)=past p (m+1-(x+2)) := by
    ext z
    simp only [past,Finset.mem_filter]
    constructor
    · rintro ⟨hm,hz⟩
      obtain H|H := avoid z hm <;> unfold radius at H <;> exact ⟨hm,by omega⟩
    · exact fun h => ⟨h.1,by omega⟩
  unfold outside
  rw [left,right]

def hasLeft (p : Perm (Fin (m+1))) (j : ℕ) := ∃ d ≤ 1, boundary p (carrier j+d)
def hasRight (p : Perm (Fin (m+1))) (j : ℕ) := ∃ d ≤ 1, boundary p (m+1-(carrier j+d))

theorem pair_iff {j : ℕ} : paired p j ↔ regular p j ∧ hasLeft p j ∧ hasRight p j := by
  have ranges (f : ℕ → Prop) : (∃ d ≤ 1,f d) ↔ f 0 ∨ f 1 := by
    constructor
    · rintro ⟨d,lim,v⟩; interval_cases d <;> tauto
    · rintro (h|h); exact ⟨0,by decide,h⟩; exact ⟨1,by decide,h⟩
  simp [paired,hasLeft,hasRight,ranges]

noncomputable def ternary (p : Perm (Fin (m+1))) (j : ℕ) : Fin 3 := by
  classical exact if hasLeft p j then 1 else if hasRight p j then 2 else 0

theorem ternary_agree {j : ℕ} (va : Avoids p) (vb : Avoids p') (hj : j < m/4)
    (marks : markers p=markers p') (ra : regular p j) (na : ¬paired p j) (nb : ¬paired p' j)
    (eq : ternary p j=ternary p' j) : agreeAt p p' j := by
  classical
  have prev (x : ℕ) : past p x=past p' x := by simp [past,marks]
  have out (x : ℕ) : outside p x=outside p' x := by simp [outside,prev,marks]
  have rb : regular p' j := by simpa only [regular,←out] using ra
  rw [pair_iff] at na nb
  have sides : (hasLeft p j ↔ hasLeft p' j) ∧ (hasRight p j ↔ hasRight p' j) := by
    by_cases ap : hasLeft p j <;> by_cases bp : hasLeft p' j <;>
      by_cases ar : hasRight p j <;> by_cases br : hasRight p' j <;>
      simp_all [ternary]
  let x := carrier j
  have cap : x+2 ≤ m+1 := by dsimp [x,carrier]; omega
  have qu {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) :
      past p (x+d)=past p (x+e) ∧ past p (m+1-(x+d))=past p (m+1-(x+e)) := by
    have P (u : ℕ) (hu : u ≤ 1) := outside_equal (p:=p) (by omega : x ≤ x+u)
      (quiet_between (by omega : x ≤ x) (by omega) (by omega : x+u ≤ x+2) ra)
    exact ⟨(P d hd).1.symm.trans (P e he).1,(P d hd).2.symm.trans (P e he).2⟩
  have left {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) (a : boundary p (x+d)) (b : boundary p' (x+e)) : d=e := by
    have P := boundary_parity p va (by omega) a
    have Q := boundary_parity p' vb (by omega) b
    rw [←prev] at Q
    rw [(qu hd he).1] at P
    omega
  have right {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) (a : boundary p (m+1-(x+d))) (b : boundary p' (m+1-(x+e))) : d=e := by
    have P := boundary_parity p va (Nat.sub_le ..) a
    have Q := boundary_parity p' vb (Nat.sub_le ..) b
    rw [←prev] at Q
    rw [(qu hd he).2] at P
    omega
  intro d hd
  constructor <;> constructor
  · intro a
    obtain ⟨e,he,b⟩ := sides.1.mp ⟨d,hd,a⟩
    simpa only [left hd he a b] using b
  · intro b
    obtain ⟨e,he,a⟩ := sides.1.mpr ⟨d,hd,b⟩
    simpa only [left he hd a b] using a
  · intro a
    obtain ⟨e,he,b⟩ := sides.2.mp ⟨d,hd,a⟩
    simpa only [right hd he a b] using b
  · intro b
    obtain ⟨e,he,a⟩ := sides.2.mpr ⟨d,hd,b⟩
    simpa only [right he hd a b] using a

end CyclicEndpoints.Fold

end

section

/-! Reflection preserves marker counts in folded cells, and interchanges
the two possible orientations of a doubly cut regular cell. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

theorem mirrored_invol : mirrored (mirrored p)=p := by
  ext i
  simp

private theorem mark_reflected (z : Fin (m+1)) :
    z.rev ∈ markers (mirrored p) ↔ z ∈ markers p := by
  simp only [markers,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((p z.rev.rev).rev).rev=z.rev ↔ (p z).rev=z
  simp only [Fin.rev_rev]
  exact ⟨fun h => by rw [h,Fin.rev_rev],fun h => by simpa only [Fin.rev_rev] using congrArg Fin.rev h⟩

theorem reflected_left (x : ℕ) (cap : x ≤ m+1) :
    (past (mirrored p) x).card = (markers p).card-(past p (m+1-x)).card := by
  classical
  let e : Fin (m+1) ↪ Fin (m+1) := Fin.revPerm.toEmbedding
  have eq : (markers p \ past p (m+1-x)).map e=past (mirrored p) x := by
    ext z
    have revval : z.rev.val=m+1-(z.val+1) := rfl
    have mk := mark_reflected p z.rev
    simp only [Fin.rev_rev] at mk
    constructor
    · intro H
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp H
      obtain ⟨mky,prev⟩ := Finset.mem_sdiff.mp hy
      have yz : ¬ y.val < m+1-x := fun h => prev (Finset.mem_filter.mpr ⟨mky,h⟩)
      apply Finset.mem_filter.mpr
      refine ⟨(mark_reflected p y).mpr mky,?_⟩
      change m+1-(y.val+1)<x
      have := y.isLt; omega
    · intro H
      obtain ⟨mz,less⟩ := Finset.mem_filter.mp H
      apply Finset.mem_map.mpr
      refine ⟨z.rev,Finset.mem_sdiff.mpr ⟨mk.mp mz,?_⟩,Fin.rev_rev z⟩
      intro pastz
      have h := (Finset.mem_filter.mp pastz).2
      omega
  rw [←eq,Finset.card_map,Finset.card_sdiff_of_subset]
  exact Finset.filter_subset _ _

theorem outside_mirrored {x : ℕ} (cap : x ≤ m+1) :
    outside (mirrored p) x=outside p x := by
  have all (a : Perm (Fin (m+1))) : past a (m+1)=markers a :=
    Finset.filter_true_of_mem (fun i _ => i.isLt)
  have zero : past p 0=∅ := by ext; simp [past]
  have count := reflected_left p (m+1) le_rfl
  rw [all,Nat.sub_self,zero,Finset.card_empty,Nat.sub_zero] at count
  have other := reflected_left p (m+1-x) (Nat.sub_le ..)
  rw [show m+1-(m+1-x)=x by omega] at other
  have sub := Finset.card_le_card (Finset.filter_subset (fun z : Fin (m+1) => z.val<x) (markers p))
  change (past p x).card ≤ (markers p).card at sub
  unfold outside
  rw [reflected_left p x cap,count,other]
  omega

theorem paired_mirrored {j : ℕ} (hj : j < m/4) : paired (mirrored p) j ↔ paired p j := by
  have h : carrier j+2 ≤ m+1 := by unfold carrier; omega
  simp only [paired,regular,outside_mirrored p (show carrier j ≤ m+1 by omega),outside_mirrored p h,
    boundary_mirrored p (show carrier j ≤ m+1 by omega),boundary_mirrored p (show carrier j+1 ≤ m+1 by omega),
    boundary_mirrored p (Nat.sub_le ..),show m+1-(m+1-carrier j)=carrier j by omega,
    show m+1-(m+1-(carrier j+1))=carrier j+1 by omega]
  tauto

theorem orient_first (one : Eligible p) {i : ℕ} (hi : i < m/4) (e : paired p i) :
    (boundary p (carrier i+1) ∧ boundary p (m+1-carrier i)) ∨
    (boundary (mirrored p) (carrier i+1) ∧ boundary (mirrored p) (m+1-carrier i)) := by
  have v : 0 < carrier i := by unfold carrier; omega
  have cap : 2*(carrier i+1) < m+1 := by unfold carrier; omega
  rw [boundary_mirrored p (by omega),boundary_mirrored p (Nat.sub_le ..),
    show m+1-(m+1-carrier i)=carrier i by omega]
  rcases e.2.1 with lo|up <;> rcases e.2.2 with rlo|rup
  · exact (no_opposite_cuts p one.2 v (by omega) ⟨lo,rlo⟩).elim
  · exact Or.inr ⟨rup,lo⟩
  · exact Or.inl ⟨up,rlo⟩
  · exact (no_opposite_cuts p one.2 (by omega) cap ⟨up,rup⟩).elim

end CyclicEndpoints.Fold

end

section

/-! Choose the first and last paired cell and orient the entire
permutation. Outside the chosen interval, every regular cell has at
most one cut row. In the absence of paired cells use the empty word. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

def oriented (p : Perm (Fin (m+1))) (b : Bool) := if b then mirrored p else p

theorem oriented_injective (b : Bool) : Function.Injective (fun p : Perm (Fin (m+1)) => oriented p b) := by
  intro p p' e
  cases b
  · exact e
  · simpa only [oriented,if_true,mirrored_invol] using congrArg mirrored e

theorem oriented_eligible (hp : Eligible p) (rev : Bool) : Eligible (oriented p rev) := by
  cases rev
  · exact hp
  · exact mirrored_eligible p hp

structure Frame (p : Perm (Fin (m+1))) (a w : ℕ) : Prop where
  limit : a+w ≤ m/4
  quiet : outside p (carrier a)=outside p (carrier (a+w))
  unpaired : ∀ j < m/4, j < a ∨ a+w < j → ¬paired p j
  spelling : ∃ ws, weight ws=w ∧ realizes p a ws

theorem exists_frame (hp : Eligible p) : ∃ b a w, Frame (oriented p b) a w := by
  classical
  let S := (Finset.range (m/4)).filter (paired p)
  by_cases nonempty : S.Nonempty
  · let a := S.min' nonempty
    let b := S.max' nonempty
    have mem {j} : j ∈ S ↔ j < m/4 ∧ paired p j := by simp [S]
    have am : a∈S := Finset.min'_mem _ _
    have bm : b∈S := Finset.max'_mem _ _
    obtain ⟨al,ap⟩ := mem.mp am
    obtain ⟨bl,bp⟩ := mem.mp bm
    have ab : a ≤ b := Finset.le_max' _ _ am
    have ends : a+(b-a)=b := by omega
    have absent (j : ℕ) (hj : j < m/4) (outside : j<a ∨ b<j) : ¬paired p j := by
      intro present
      have hS := mem.mpr ⟨hj,present⟩
      have L : a ≤ j := Finset.min'_le _ _ hS
      have R : j ≤ b := Finset.le_max' _ _ hS
      omega
    have help (f : Perm (Fin (m+1))) (vf : Eligible f)
        (same : ∀ j < m/4, paired f j ↔ paired p j)
        (step : boundary f (carrier a+1) ∧ boundary f (m+1-carrier a)) : Frame f a (b-a) := by
      have A := (same a al).mpr ap
      have B := (same b bl).mpr bp
      refine ⟨by omega,?_,?_,corridor_word vf ab bl A B step.1 step.2⟩
      · rw [ends]
        exact quiet_between le_rfl (by unfold carrier; omega) (by omega) (corridor_quiet vf ab bl A B)
      · intro j hj e
        rw [ends] at e
        exact fun marked => absent j hj e ((same j hj).mp marked)
    rcases orient_first p hp al ap with step|step
    · exact ⟨false,a,b-a,help p hp (fun _ _ => Iff.rfl) step⟩
    · exact ⟨true,a,b-a,help (mirrored p) (mirrored_eligible p hp) (fun _ hj => paired_mirrored p hj) step⟩
  · refine ⟨false,0,0,by simp,by rfl,?_,[],by rfl,trivial⟩
    intro j hj _ hjp
    exact nonempty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjp⟩⟩

end CyclicEndpoints.Fold

end

section

/-! Up to two marked sites of the permutation, indexed relative to the
two exterior fringes. A record contains the marker's side, its folded
coordinate after deleting the corridor, and the four bits of its cell. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m a w k : ℕ} {p p' : Perm (Fin (m+1))}

abbrev MarkData (k : ℕ) := Fin (2*k+2) × Bool × Quad
abbrev Slots (k : ℕ) := Fin 2 → Option (MarkData k)

def clip (a w u : ℕ) := if u < carrier a then u else u-2*w
def stretch (a w u : ℕ) := if u < carrier a then u else u+2*w
def unmark (m a w : ℕ) (v : MarkData k) : ℕ :=
  let u := stretch a w v.1.val
  if v.2.1 then m-u else u

noncomputable def encodeMark (p : Perm (Fin (m+1))) (a w k : ℕ) (z : Fin (m+1)) : MarkData k :=
  (⟨clip a w (radius z) % (2*k+2),Nat.mod_lt _ (by omega)⟩,
    decide (m-z.val < z.val),quad p (homeCell z))

theorem unmark_encode (zone : Frame p a w) (rem : k=m/4-w) (z : Fin (m+1))
    (inset : z∈markers p) : unmark m a w (encodeMark p a w k z)=z.val := by
  have wlim := zone.limit
  have reg := quiet_marks (by unfold carrier; omega) zone.quiet z inset
  have rcap : 2*radius z ≤ m := by unfold radius; have := z.isLt; omega
  have cutlim : clip a w (radius z) < 2*k+2 := by
    unfold clip
    split <;> unfold carrier at * <;> omega
  have id : stretch a w (clip a w (radius z))=radius z := by
    unfold stretch clip
    split <;> (try split) <;> unfold carrier at * <;> omega
  change (if decide (m-z.val < z.val) then m-stretch a w (clip a w (radius z) % (2*k+2)) else stretch a w (clip a w (radius z) % (2*k+2)))=z.val
  simp only [Nat.mod_eq_of_lt cutlim,id,decide_eq_true_eq]
  by_cases side : m-z.val < z.val
  · simp [side,radius,min_eq_right side.le]; have := z.isLt; omega
  · simp [side,radius,min_eq_left (by omega : z.val ≤ m-z.val)]

def records (p : Perm (Fin (m+1))) (a w : ℕ) (slots : Slots k) : Prop :=
  ∀ z : Fin (m+1), ∀ u : Quad,
    (∃ i v, slots i=some v ∧ unmark m a w v=z.val ∧ v.2.2=u) ↔
    z∈markers p ∧ quad p (homeCell z)=u

theorem two_slots {α : Type*} (s : Finset α) (small : s.card ≤ 2) :
    ∃ f : Fin 2 → Option α, ∀ x, (∃ i, f i=some x) ↔ x∈s := by
  classical
  refine ⟨fun i => s.toList[i.val]?,?_⟩
  intro x
  constructor
  · rintro ⟨i,hi⟩; exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
  · intro H
    obtain ⟨i,hi,ix⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr H)
    rw [Finset.length_toList] at hi
    refine ⟨⟨i,by omega⟩,?_⟩
    exact getElem?_eq_some_iff.mpr ⟨by simpa using hi,ix⟩

theorem exists_records (hp : Eligible p) (zone : Frame p a w) (rem : k=m/4-w) :
    ∃ slots : Slots k, records p a w slots := by
  classical
  obtain ⟨f,key⟩ := two_slots _ (markers_le_two p hp)
  let enc := encodeMark p a w k
  refine ⟨fun i => (f i).map enc,?_⟩
  intro z u
  constructor
  · rintro ⟨i,v,iv,image,bits⟩
    cases h : f i with
    | none => simp [h] at iv
    | some src =>
      simp only [h,Option.map_some,Option.some.injEq] at iv
      subst v
      have msrc := (key src).mp ⟨i,h⟩
      have id : src=z := Fin.ext ((unmark_encode zone rem src msrc).symm.trans image)
      subst z
      exact ⟨msrc,bits⟩
  · rintro ⟨mz,rfl⟩
    obtain ⟨i,hi⟩ := (key z).mpr mz
    exact ⟨i,enc z,by simp [hi],unmark_encode zone rem z mz,rfl⟩

theorem records_same {slots : Slots k} (u : records p a w slots) (v : records p' a w slots) :
    markers p=markers p' ∧ ∀ z∈markers p, quad p (homeCell z)=quad p' (homeCell z) := by
  have transfer (z : Fin (m+1)) (bits : Quad) :=
    (u z bits).symm.trans (v z bits)
  constructor
  · ext z
    constructor
    · intro hz; exact ((transfer z _).mp ⟨hz,rfl⟩).1
    · intro hz; exact ((transfer z _).mpr ⟨hz,rfl⟩).1
  · intro z hz
    exact ((transfer z _).mp ⟨hz,rfl⟩).2.symm

end CyclicEndpoints.Fold

end

section

/-! Lossless encoding of an actual eligible permutation. The orientation,
compressed marker records, last paired cell, and at most three middle
boundaries are recorded separately from the ternary fringe and collar word. -/

namespace CyclicEndpoints.Fold
open Equiv Collar Renewal
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

abbrev Middle := Fin 3 → Bool
noncomputable def middle (p : Perm (Fin (m+1))) : Middle := by
  classical exact fun t => decide (boundary p (2*(m/4)+1+t.val))

def cellOf (a w t : ℕ) := if t<a then t else t+w
abbrev Core (k : ℕ) := Bool × Fin (k+1) × Slots k × Quad × Middle
abbrev Description (q : ℕ) :=
  Σ k : Fin (q+1), Core k.val × (Fin k.val → Fin 3) × Fin (words h (q-k.val))

def encodes (p : Perm (Fin (m+1))) : Description (m/4) → Prop
  | ⟨k,⟨b,a,slots,edge,mid⟩,digs,id⟩ =>
    let f := oriented p b
    let w := m/4-k.val
    let ws := decodeWord w id
    Frame f a.val w ∧ records f a.val w slots ∧ quad f (a.val+w)=edge ∧ middle f=mid ∧
    (∀ t : Fin k.val, ternary f (cellOf a.val w t.val)=digs t) ∧
    weight ws=w ∧ realizes f a.val ws

theorem description_exists (hp : Eligible p) : ∃ z, encodes p z := by
  obtain ⟨b,a,w,zone⟩ := exists_frame hp
  let q := m/4
  let k := q-w
  have zw := zone.limit
  have ak : a ≤ k := by dsimp [k,q]; omega
  have wl : m/4-k=w := by dsimp [k,q]; omega
  obtain ⟨s,ok⟩ := exists_records (oriented_eligible hp b) zone (show k=m/4-w from rfl)
  obtain ⟨ws,weightEq,spell⟩ := zone.spelling
  have represent := word_representable ws
  rw [weightEq,←wl] at represent
  obtain ⟨id,dw⟩ := represent
  let f := oriented p b
  refine ⟨⟨⟨k,by dsimp [k,q]; omega⟩,⟨b,⟨a,Nat.lt_succ_of_le ak⟩,s,quad f (a+w),middle f⟩,
    (fun t => ternary f (cellOf a w t.val)),id⟩,?_⟩
  change Frame f a (m/4-k) ∧ records f a (m/4-k) s ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [dw]
  rw [wl]
  exact ⟨zone,ok,rfl,rfl,fun _ => rfl,weightEq,spell⟩

theorem fold_injective (ap : Avoids p) (bp : Avoids p') (mid : middle p=middle p')
    (cells : ∀ j < m/4, agreeAt p p' j) : p=p' := by
  apply equal_of_rises ap bp
  ext t
  have h : 0<t.val+1 ∧ t.val+1 ≤ m := by have := t.isLt; omega
  let x := t.val+1
  have opposite {y : ℕ} (hy : 0<y) (hy' : y ≤ 2*(m/4)) :
      (boundary p y ↔ boundary p' y) ∧ (boundary p (m+1-y) ↔ boundary p' (m+1-y)) := by
    let j := (y-1)/2
    let d := (y-1)%2
    have eq : carrier j+d=y := by dsimp [carrier,j,d]; omega
    simpa only [eq] using cells j (by dsimp [j]; omega) d (by dsimp [d]; omega)
  have eq : boundary p x ↔ boundary p' x := by
    by_cases lo : x ≤ 2*(m/4)
    · exact (opposite h.1 lo).1
    by_cases hi : m+1-x ≤ 2*(m/4)
    · have y := (opposite (y:=m+1-x) (by dsimp [x]; omega) hi).2
      rwa [show m+1-(m+1-x)=x by dsimp [x]; omega] at y
    let d := x-(2*(m/4)+1)
    have bound : d<3 := by dsimp [d]; omega
    have tEq : 2*(m/4)+1+d=x := by dsimp [d]; omega
    simpa only [middle,decide_eq_decide,tEq] using congrFun mid (⟨d,bound⟩ : Fin 3)
  have L := boundary_at_descent p ap t
  have R := boundary_at_descent p' bp t
  exact not_iff_not.mp (L.symm.trans (eq.trans R))

theorem description_unique (hp : Eligible p) (hp' : Eligible p') (z : Description (m/4))
    (f : encodes p z) (g : encodes p' z) : p=p' := by
  rcases z with ⟨kk,⟨b,aa,s,ed,mi⟩,dig,id⟩
  let a := aa.val
  let k := kk.val
  let w := m/4-k
  let P := oriented p b
  let Q := oriented p' b
  let ws := decodeWord w id
  obtain ⟨A,ma,ea,ca,da,weightEq,ra⟩ := f
  obtain ⟨B,mb,eb,cb,db,_,rb⟩ := g
  have v := oriented_eligible hp b
  have v' := oriented_eligible hp' b
  obtain ⟨marks,smarked⟩ := records_same ma mb
  apply oriented_injective b
  apply fold_injective v.1 v'.1 (ca.trans cb.symm)
  intro j hj
  by_cases inner : a ≤ j ∧ j < a+w
  · exact realizes_agree ws inner.1 (by change weight ws=w at weightEq; omega) ra rb
  by_cases last : j=a+w
  · subst j; exact agree_of_quad (ea.trans eb.symm)
  by_cases norm : regular P j
  · let t := if j<a then j else j-w
    have kkbound := kk.isLt
    have tlim : t<k := by dsimp [t]; split <;> dsimp [w,k] at * <;> omega
    have jt : cellOf a w t=j := by dsimp [cellOf,t]; split <;> (try split) <;> omega
    have dEq := (da ⟨t,tlim⟩).trans (db ⟨t,tlim⟩).symm
    change ternary P (cellOf a w t)=ternary Q (cellOf a w t) at dEq
    rw [jt] at dEq
    have exterior : j<a ∨ a+w<j := by omega
    exact ternary_agree v.1 v'.1 hj marks norm (A.unpaired j hj exterior) (B.unpaired j hj exterior) dEq
  · obtain ⟨x,mk,eq⟩ := irregular_has_mark hj norm
    exact agree_of_quad (eq ▸ smarked x mk)

noncomputable def toDescription (m : ℕ) : ↥(total (m+1)) ↪ Description (m/4) := by
  classical
  let witness (p : ↥(total (m+1))) := description_exists ((mem_total _).mp p.property)
  exact ⟨fun p => (witness p).choose,by
    intro p q e
    apply Subtype.ext
    apply description_unique ((mem_total _).mp p.property) ((mem_total _).mp q.property) (witness p).choose (witness p).choose_spec
    change (witness p).choose=(witness q).choose at e
    exact e.symm ▸ (witness q).choose_spec⟩

end CyclicEndpoints.Fold

end

section

/-! The source's two finite cut masks specify ordinary block reversals.
The interval endpoints and the map reversing each interval are computed
from the cuts, with no cycle-counting assumptions. -/

namespace CyclicEndpoints.CutBlocks
open Equiv
variable {t : ℕ} (c : Finset (Fin t))

def preceding (i : Fin (t+1)) := c.filter (fun d => d.val < i.val)
def level (i : Fin (t+1)) := (preceding c i).card

theorem preceding_mono : Monotone (preceding c) := by
  intro i j le d hd
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨mem,lt_of_lt_of_le lt le⟩
theorem level_mono : Monotone (level c) := fun _ _ h => Finset.card_le_card (preceding_mono c h)

private def fiber (i : Fin (t+1)) := Finset.univ.filter (fun j => level c j=level c i)
private theorem mem_fiber (i : Fin (t+1)) : i∈fiber c i := by simp [fiber]
private theorem same_fiber {i j : Fin (t+1)} (h : level c i=level c j) : fiber c i=fiber c j := by simp [fiber,h]

def lo (i : Fin (t+1)) := (fiber c i).min' ⟨i,mem_fiber c i⟩
def hi (i : Fin (t+1)) := (fiber c i).max' ⟨i,mem_fiber c i⟩

theorem lo_le (i : Fin (t+1)) : lo c i ≤ i := Finset.min'_le _ _ (mem_fiber c i)
theorem le_hi (i : Fin (t+1)) : i ≤ hi c i := Finset.le_max' _ _ (mem_fiber c i)
theorem level_lo (i : Fin (t+1)) : level c (lo c i)=level c i :=
  (Finset.mem_filter.mp ((fiber c i).min'_mem _)).2
theorem level_hi (i : Fin (t+1)) : level c (hi c i)=level c i :=
  (Finset.mem_filter.mp ((fiber c i).max'_mem _)).2

theorem lo_eq {i j : Fin (t+1)} (eq : level c i=level c j) : lo c i=lo c j := by
  unfold lo
  congr 1
  exact same_fiber c eq

theorem hi_eq {i j : Fin (t+1)} (eq : level c i=level c j) : hi c i=hi c j := by
  unfold hi
  congr 1
  exact same_fiber c eq

def reverse (i : Fin (t+1)) : Fin (t+1) :=
  ⟨(lo c i).val+(hi c i).val-i.val,by
    have left := lo_le c i
    change (lo c i).val ≤ i.val at left
    have := (hi c i).isLt
    omega⟩

theorem level_reverse (i : Fin (t+1)) : level c (reverse c i)=level c i := by
  have l := lo_le c i
  have h := le_hi c i
  change (lo c i).val ≤ i.val at l
  change i.val ≤ (hi c i).val at h
  have bot : lo c i ≤ reverse c i := by change _ ≤ (lo c i).val+(hi c i).val-i.val; omega
  have top : reverse c i ≤ hi c i := by change (lo c i).val+(hi c i).val-i.val ≤ _; omega
  have A := level_mono c bot
  have B := level_mono c top
  rw [level_lo] at A
  rw [level_hi] at B
  exact le_antisymm B A

theorem reverse_twice : Function.Involutive (reverse c) := by
  intro i
  apply Fin.ext
  change (lo c (reverse c i)).val + (hi c (reverse c i)).val - (reverse c i).val = i.val
  rw [lo_eq c (level_reverse c i),hi_eq c (level_reverse c i)]
  have left := lo_le c i
  have right := le_hi c i
  change (lo c i).val ≤ i.val at left
  change i.val ≤ (hi c i).val at right
  change (lo c i).val+(hi c i).val-((lo c i).val+(hi c i).val-i.val)=i.val
  omega

def perm : Perm (Fin (t+1)) := (reverse_twice c).toPerm _

theorem same_or_up {i j : Fin (t+1)} (lt : i<j) :
    reverse c j < reverse c i ↔ level c i=level c j := by
  constructor
  · intro down
    have h := level_mono c down.le
    rw [level_reverse,level_reverse] at h
    exact le_antisymm (level_mono c lt.le) h
  · intro eq
    have right := le_hi c j
    change j.val ≤ (hi c j).val at right
    have ilt : i.val<j.val := lt
    change (lo c j).val+(hi c j).val-j.val < (lo c i).val+(hi c i).val-i.val
    rw [lo_eq c eq,hi_eq c eq]
    omega

theorem avoids : Avoids (Fin.revPerm*perm c) := by
  apply (Collar.avoids_iff_between _).mpr
  intro i j k ij jk h
  change (reverse c i).rev < (reverse c k).rev at h
  change (reverse c i).rev < (reverse c j).rev ∧ (reverse c j).rev < (reverse c k).rev
  have eq := (same_or_up c (ij.trans jk)).mp (Fin.rev_lt_rev.mp h)
  have leI := level_mono c ij.le
  have leJ := level_mono c jk.le
  exact ⟨Fin.rev_lt_rev.mpr ((same_or_up c ij).mpr (by omega)),
    Fin.rev_lt_rev.mpr ((same_or_up c jk).mpr (by omega))⟩

theorem cutoff (d : Fin t) : d∈c ↔ ∀ i, i.val≤d.val → (perm c i).val≤d.val := by
  constructor
  · intro mem i before
    by_contra! after
    have own : d∉preceding c i := by simp [preceding,before.not_gt]
    have other : d∈preceding c (reverse c i) := Finset.mem_filter.mpr ⟨mem,after⟩
    have lt : i ≤ reverse c i := by change i.val ≤ (perm c i).val; omega
    have strict : preceding c i ⊂ preceding c (reverse c i) :=
      (preceding_mono c lt).ssubset_of_ne (fun eq => own (eq ▸ other))
    exact (Finset.card_lt_card strict).ne (level_reverse c i).symm
  · intro good
    by_contra absent
    have eq : level c d.castSucc=level c d.succ := by
      unfold level
      apply congrArg Finset.card
      ext j
      simp only [preceding,Finset.mem_filter,Fin.val_succ,Fin.val_castSucc]
      constructor
      · exact fun h => ⟨h.1,by omega⟩
      · intro h
        have ne : j≠d := fun e => absent (e ▸ h.1)
        have nv : j.val≠d.val := fun e => ne (Fin.ext e)
        exact ⟨h.1,by omega⟩
    have loB : (lo c d.castSucc).val ≤ d.val := lo_le c d.castSucc
    have hiB := le_hi c d.succ
    rw [←hi_eq c eq] at hiB
    have out := good _ loB
    change (lo c (lo c d.castSucc)).val+(hi c (lo c d.castSucc)).val-(lo c d.castSucc).val ≤ d.val at out
    rw [lo_eq c (level_lo c d.castSucc),hi_eq c (level_lo c d.castSucc)] at out
    change d.val+1 ≤ (hi c d.castSucc).val at hiB
    omega

theorem perm_injective : Function.Injective (perm (t:=t)) := by
  intro c e eq
  ext d
  rw [cutoff c d,cutoff e d,eq]

end CyclicEndpoints.CutBlocks

end

section

/-! Inflating each site of a reverse-layered permutation by an increasing
pair. The aligned internal cuts on the two sides are exactly the doubled
cuts of the original two words. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {k : ℕ}

def half (i : Fin (2*k)) : Fin k := ⟨i.val/2,by omega⟩
def pair (j : Fin k) (bit : Fin 2) : Fin (2*k) := ⟨2*j.val+bit.val,by omega⟩
def bit (i : Fin (2*k)) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

@[simp] theorem half_pair (j : Fin k) (b : Fin 2) : half (pair j b)=j :=
  Fin.ext (by dsimp [half,pair]; omega)
@[simp] theorem bit_pair (j : Fin k) (b : Fin 2) : bit (pair j b)=b :=
  Fin.ext (by dsimp [bit,pair]; omega)
@[simp] theorem pair_half (i : Fin (2*k)) : pair (half i) (bit i)=i :=
  Fin.ext (by dsimp [pair,half,bit]; omega)

def inflate (a : Perm (Fin k)) : Perm (Fin (2*k)) where
  toFun i := pair (a (half i)) (bit i)
  invFun i := pair (a.symm (half i)) (bit i)
  left_inv i := by simp
  right_inv i := by simp

@[simp] theorem inflate_pair (a : Perm (Fin k)) (j : Fin k) (b : Fin 2) :
    inflate a (pair j b) = pair (a j) b := by simp [inflate]

private theorem pair_lt {i j : Fin k} {u v : Fin 2} :
    pair i u < pair j v ↔ i < j ∨ (i=j ∧ u<v) := by
  change 2*i.val+u.val<2*j.val+v.val ↔ i.val<j.val ∨ (i=j ∧ u.val<v.val)
  rw [Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  omega

theorem inflate_avoids {a : Perm (Fin k)} (av : Avoids a) : Avoids (inflate a) := by
  apply (avoids_iff_between _).mpr
  intro i j l ij jl il
  conv at ij => lhs; rw [←pair_half i]
  conv at ij => rhs; rw [←pair_half j]
  conv at jl => lhs; rw [←pair_half j]
  conv at jl => rhs; rw [←pair_half l]
  change pair (a (half i)) (bit i) < pair (a (half l)) (bit l) at il
  change pair (a (half i)) (bit i)<pair (a (half j)) (bit j) ∧
      pair (a (half j)) (bit j)<pair (a (half l)) (bit l)
  simp only [pair_lt,a.injective.eq_iff] at ij jl il ⊢
  rcases ij with ij|⟨eq,bitI⟩ <;> rcases jl with jl|⟨eq',bitJ⟩
  · have h := (avoids_iff_between _).mp av _ _ _ ij jl (il.resolve_right (fun e => (ij.trans jl).ne e.1))
    exact ⟨Or.inl h.1,Or.inl h.2⟩
  · rw [eq'] at ij ⊢
    exact ⟨Or.inl (il.resolve_right fun e => ij.ne e.1),Or.inr ⟨rfl,bitJ⟩⟩
  · rw [←eq] at jl ⊢
    exact ⟨Or.inr ⟨rfl,bitI⟩,Or.inl (il.resolve_right fun e => jl.ne e.1)⟩
  · exact ⟨Or.inr ⟨eq,bitI⟩,Or.inr ⟨eq',bitJ⟩⟩

theorem joint_double (a b : Perm (Fin k)) (d : ℕ) :
    joint (inflate a) (inflate b) (2*d) ↔ joint a b d := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have h := left (pair i 0) (by change 2*i.val+0 < 2*d; omega)
      rw [inflate_pair] at h
      change 2*k ≤ 2*(a i).val+0+2*d at h
      omega
    · intro i hi
      have h := right (pair i 0) (by change 2*k ≤ 2*i.val+0+2*d; omega)
      rw [inflate_pair] at h
      change 2*(b i).val+0<2*d at h
      omega
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have h := left (half i) (by change i.val/2 < d; omega)
      change 2*k ≤ 2*(a (half i)).val+i.val%2+2*d
      omega
    · intro i hi
      have h := right (half i) (by change k ≤ i.val/2+d; omega)
      change 2*(b (half i)).val+i.val%2<2*d
      omega

theorem joint_even {a b : Perm (Fin k)} {d : ℕ} (hd : d < 2*k)
    (cut : joint (inflate a) (inflate b) d) : d%2=0 := by
  by_contra ne
  let j : Fin k := ⟨d/2,by omega⟩
  let i := pair j 0
  have l := cut.1 i (by change 2*(d/2)+0<d; omega)
  change 2*k ≤ (inflate a (pair j 0)).val + d at l
  rw [inflate_pair] at l
  change 2*k ≤ 2*(a j).val+0+d at l
  -- The site sharing i's pair also occupies the upper image interval.
  have imageSize : (Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d)).card=d := by
    have eq : Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d) =
        Finset.univ.image (fun x : Fin d => (⟨2*k-d+x.val,by omega⟩ : Fin (2*k))) := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro h
        exact ⟨⟨t.val-(2*k-d),by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨x,rfl⟩
        dsimp
        omega
    rw [eq,Finset.card_image_of_injective _ (fun u v e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))]
    simp
  let src := Finset.univ.filter (fun t : Fin (2*k) => t.val<d)
  let dst := Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d)
  have srcSize : src.card=d := by
    have e : src=Finset.Iio (⟨d,hd⟩ : Fin (2*k)) := by ext; simp [src,Fin.lt_def]
    rw [e,Fin.card_Iio]
  have all : src.map (inflate a).toEmbedding ⊆ dst := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cut.1 t (Finset.mem_filter.mp ht).2⟩
  have same : src.map (inflate a).toEmbedding = dst := Finset.eq_of_subset_of_card_le all (by
    rw [Finset.card_map,srcSize]; exact imageSize.le)
  let t := pair j 1
  have hit : inflate a t ∈ dst := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change 2*k ≤ (inflate a (pair j 1)).val+d
    rw [inflate_pair]
    change 2*k ≤ 2*(a j).val+1+d
    omega
  rw [←same] at hit
  obtain ⟨t',ht,eq⟩ := Finset.mem_map.mp hit
  have e : t'=t := (inflate a).injective eq
  have h := (Finset.mem_filter.mp ht).2
  rw [e] at h
  change 2*(d/2)+1<d at h
  omega

end CyclicEndpoints.Fold

end

section

/-! Necessity of the finite return-map test. Any conserved statistic at the
collar ports extends to the entire permutation, and every conserved statistic
of the old permutation extends across the insertion. -/

namespace CyclicEndpoints.Collar
open Equiv
variable {m L : ℕ}
section Ports
variable (a b : Perm (Fin L)) (hL : 0<L)

theorem port_onto : Function.Surjective (port a b hL) := by
  intro z
  induction z using Fin.lastCases with
  | last =>
    let u : Fin L := ⟨0,hL⟩
    refine ⟨(a.symm u).succ,?_⟩
    exact dif_pos (show (a (a.symm u)).val=0 by rw [a.apply_symm_apply])
  | cast i =>
    let j := b.symm i
    by_cases top : j.val = L-1
    · refine ⟨0,?_⟩
      have eq : (⟨L-1,by omega⟩ : Fin L) = j := Fin.ext top.symm
      change (b _).castSucc = i.castSucc
      rw [eq,b.apply_symm_apply]
    · let v : Fin L := ⟨j.val+1,by omega⟩
      refine ⟨(a.symm v).succ,?_⟩
      have hz : (a (a.symm v)).val ≠ 0 := by rw [a.apply_symm_apply]; exact Nat.succ_ne_zero _
      have e : (⟨(a (a.symm v)).val-1,by omega⟩ : Fin L) = j := by
        apply Fin.ext
        simp [v]
      change (if h : (a (a.symm v)).val=0 then _ else _) = _
      rw [dif_neg hz]
      exact congrArg Fin.castSucc ((congrArg b e).trans (b.apply_symm_apply i))

noncomputable def portPerm : Perm (Fin (L+1)) :=
  Equiv.ofBijective (port a b hL) (Finite.surjective_iff_bijective.mp (port_onto a b hL))

private def liftPorts (c : Fin (L+1) → ℕ) (x : Sites m L) : ℕ :=
  if h : x.val≤L then c ⟨x,h.trans_lt (Nat.lt_succ_self _)⟩
  else if ht : x.val≤L+m then c (Fin.last L)
  else c (b ⟨x.val-(m+L+1),by omega⟩).castSucc

private theorem lift_near (c : Fin (L+1) → ℕ) (i : Fin (L+1)) :
    liftPorts b c (near (m:=m) i) = c i :=
  dif_pos (Nat.le_of_lt_succ i.isLt)

private theorem lift_center (c : Fin (L+1) → ℕ) (i : Fin (m+1)) :
    liftPorts b c (center i) = c (Fin.last L) := by
  rcases eq_or_ne i 0 with rfl|hi
  · have e : center (0:Fin (m+1)) = near (m:=m) (Fin.last L) := Fin.ext (by simp [center,near])
    rw [e,lift_near]
  · have pos : 0 < i.val := by simpa [Fin.pos_iff_ne_zero] using hi
    unfold liftPorts
    rw [dif_neg (show ¬(center (L:=L) i).val≤L by dsimp [center]; omega)]
    exact dif_pos (show (center (L:=L) i).val≤L+m by dsimp [center]; omega)

private theorem lift_far (c : Fin (L+1) → ℕ) (i : Fin L) :
    liftPorts b c (far (m:=m) i) = c (b i).castSucc := by
  simp [liftPorts,far,show ¬m+L+1+i.val≤L by omega,show ¬m+L+1+i.val≤L+m by omega]

variable (p : Perm (Fin (m+1))) (hp : p 0 = Fin.last m)

private theorem lift_preserved (c : Fin (L+1) → ℕ) (inv : ∀ i, c (port a b hL i) = c i)
    (x : Sites m L) : liftPorts b c (act p a b x) = liftPorts b c x := by
  by_cases hx : x.val≤L
  · let i : Fin (L+1) := ⟨x,by omega⟩
    have eq : x = near i := rfl
    rw [eq,lift_near]
    induction i using Fin.cases with
    | zero =>
      let j : Fin L := ⟨L-1,by omega⟩
      have E : act p a b (near (m:=m) (0:Fin (L+1))) = far j := by
        change act p a b 0 = _
        rw [act_zero]
        apply Fin.ext; dsimp [far,j]; omega
      rw [E,lift_far]
      exact inv 0
    | succ i =>
      rw [act_near]
      by_cases hz : (a i).val=0
      · have E : upper (m:=m) (a i) = center (L:=L) (Fin.last m) := Fin.ext (by simp [upper,center,hz,Nat.add_comm])
        rw [E,lift_center]
        have e : port a b hL i.succ = Fin.last L := dif_pos hz
        simpa only [e] using inv i.succ
      · let j : Fin L := ⟨(a i).val-1,by omega⟩
        have E : upper (m:=m) (a i) = far j := Fin.ext (by dsimp [upper,far,j]; omega)
        rw [E,lift_far]
        have e : port a b hL i.succ = (b j).castSucc := dif_neg hz
        simpa only [e] using inv i.succ
  · by_cases hm : x.val≤L+m
    · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
      have hi : i ≠ 0 := by
        intro e; have := congrArg Fin.val e; change x.val-L=0 at this; omega
      have eq : x = center i := Fin.ext (by dsimp [center,i]; omega)
      rw [eq,act_center p a b hi,lift_center,lift_center]
    · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have eq : x = far j := Fin.ext (by dsimp [far,j]; omega)
      rw [eq,act_far,lift_far]
      exact lift_near b c (b j).castSucc

/-- A single global orbit forces the collar return map to have a single orbit,
without a prior assumption on the old permutation. -/
theorem port_of_wrap (all : ∀ x y, (wrap p a b hp).SameCycle x y) (i j : Fin (L+1)) :
    ∃ n : ℕ, ((port a b hL)^[n]) i=j := by
  classical
  let q := portPerm a b hL
  let c (z : Fin (L+1)) : ℕ := if q.SameCycle i z then 1 else 0
  have inv (z : Fin (L+1)) : c (port a b hL z) = c z := by
    change c (q z) = _
    simp [c]
  have H := constant_of_orbit (wrap p a b hp) (liftPorts b c) all (lift_preserved a b hL p c inv)
    (near i) (near j)
  simp only [lift_near] at H
  have conn : q.SameCycle i j := by
    by_contra ne
    simp [c,ne,Perm.SameCycle.refl q i] at H
  exact conn.exists_nat_pow_eq

end Ports

/-- Restrict a conserved statistic of the original permutation along the old
sites. The entire outer collar receives the value at the original first site. -/
private def liftOld (c : Fin (m+1) → ℕ) (x : Sites m L) : ℕ :=
  if hx : L<x.val ∧ x.val≤L+m then c ⟨x.val-L,by omega⟩ else c 0

private theorem old_near (c : Fin (m+1) → ℕ) (i : Fin (L+1)) :
    liftOld c (near (m:=m) i) = c 0 := dif_neg (by dsimp [near]; omega)

private theorem old_far (c : Fin (m+1) → ℕ) (i : Fin L) :
    liftOld c (far (m:=m) i) = c 0 := dif_neg (by dsimp [far]; omega)

private theorem old_center (c : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    liftOld (L:=L) c (center i) = c i := by
  by_cases hi : i=0
  · subst i
    exact dif_neg (by dsimp [center]; omega)
  · have h : 0 < i.val := by simpa [Fin.pos_iff_ne_zero] using hi
    unfold liftOld
    rw [dif_pos (show L<(center (L:=L) i).val ∧ (center (L:=L) i).val≤L+m by dsimp [center]; omega)]
    congr 1
    apply Fin.ext
    dsimp [center]
    omega

variable (a b : Perm (Fin L)) (hL : 0<L) (p : Perm (Fin (m+1))) (hp : p 0 = Fin.last m)

include hp in
private theorem old_upper (c : Fin (m+1) → ℕ) (inv : ∀ i, c (p i) = c i) (i : Fin L) :
    liftOld c (upper i) = c 0 := by
  by_cases hi : i.val=0
  · have E : upper (m:=m) i = center (L:=L) (Fin.last m) := Fin.ext (by simp [upper,center,hi,Nat.add_comm])
    rw [E,old_center,←hp,inv]
  · exact dif_neg (by dsimp [upper]; omega)

theorem old_of_wrap (hL : 0<L) (all : ∀ x y, (wrap p a b hp).SameCycle x y) :
    ∀ i j, p.SameCycle i j := by
  classical
  intro i j
  let c (z : Fin (m+1)) : ℕ := if p.SameCycle i z then 1 else 0
  have inv (z : Fin (m+1)) : c (p z) = c z := by simp [c]
  have keep (x : Sites m L) : liftOld c (act p a b x) = liftOld c x := by
    by_cases hn : x.val≤L
    · let z : Fin (L+1) := ⟨x,by omega⟩
      have E : x = near z := rfl
      rw [E,old_near]
      induction z using Fin.cases with
      | zero =>
        change liftOld c (act p a b 0) = _
        rw [act_zero]
        exact dif_neg (by dsimp; omega)
      | succ z =>
        rw [act_near]
        exact old_upper p hp c inv (a z)
    · by_cases hm : x.val≤L+m
      · let z : Fin (m+1) := ⟨x.val-L,by omega⟩
        have hz : z≠0 := by intro e; have := congrArg Fin.val e; change x.val-L=0 at this; omega
        have E : x = center z := Fin.ext (by dsimp [center,z]; omega)
        rw [E,act_center p a b hz,old_center,old_center,inv]
      · let z : Fin L := ⟨x.val-(m+L+1),by omega⟩
        have E : x = far z := Fin.ext (by dsimp [far,z]; omega)
        rw [E,act_far,old_far]
        exact old_near c (b z).castSucc
  have H := constant_of_orbit (wrap p a b hp) (liftOld c) all keep (center i) (center j)
  simp only [old_center] at H
  by_contra ne
  simp [c,ne,Perm.SameCycle.refl p i] at H

theorem transitive_iff :
    (∀ x y, (wrap p a b hp).SameCycle x y) ↔
    (∀ i j, p.SameCycle i j) ∧ (∀ i j, ∃ n : ℕ, ((port a b hL)^[n]) i=j) :=
  ⟨fun all => ⟨old_of_wrap a b p hp hL all,port_of_wrap a b hL p hp all⟩,
    fun ⟨old,cap⟩ => wrap_transitive p a b hp hL old cap⟩

end CyclicEndpoints.Collar

end

section

/-! Contract an increasing pair at each original site. The even and odd
port rows each acquire a cyclic return permutation on the half-sized
ground set. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {t : ℕ}
private abbrev n (t : ℕ) := t+1
private def ev (j : Fin (n t)) : Fin (2*n t+1) := (pair j 0).castSucc
private def od (j : Fin (n t)) : Fin (2*n t+1) := (pair j 0).succ
private def nextEv (j : Fin (n t)) : Fin (2*n t+1) := (pair j 1).succ
private abbrev P (a b : Perm (Fin (n t))) := port (inflate a) (inflate b) (by dsimp [n]; omega)

private theorem step_next (a b : Perm (Fin (n t))) (j : Fin (n t)) :
    P a b (nextEv j) = ev (b (a j)) := by
  simp only [P,nextEv,port,Fin.cases_succ,inflate_pair]
  have nonzero : (pair (a j) 1).val≠0 := by change 2*(a j).val+1≠0; omega
  rw [dif_neg nonzero]
  have eq : (⟨(pair (a j) 1).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (pair (a j) 1).isLt⟩ : Fin (2*n t))=pair (a j) 0 := Fin.ext (by dsimp [pair])
  rw [eq,inflate_pair]
  rfl

private theorem zero_to_odd (a b : Perm (Fin (n t))) :
    P a b 0 = od (b (Fin.last t)) := by
  change (inflate b (⟨2*n t-1,_⟩ : Fin (2*n t))).castSucc = _
  have eq : (⟨2*n t-1,by dsimp [n]; omega⟩ : Fin (2*n t))=pair (Fin.last t) 1 :=
    Fin.ext (by dsimp [pair,n]; omega)
  rw [eq,inflate_pair]
  rfl

private theorem step_odd (a b : Perm (Fin (n t))) (j : Fin (n t)) :
    P a b (od j) = if a j=0 then Fin.last (2*n t) else od (b ((finRotate (n t)).symm (a j))) := by
  simp only [P,od,port,Fin.cases_succ,inflate_pair]
  by_cases z : a j=0
  · rw [if_pos z,dif_pos (by simp [z,pair])]
  · rw [if_neg z,dif_neg (by
      change 2*(a j).val+0≠0
      have := Fin.pos_iff_ne_zero.mpr z
      omega)]
    let prev := (finRotate (n t)).symm (a j)
    have pv : prev.val=(a j).val-1 := coe_finRotate_symm_of_ne_zero z
    have eq : (⟨(pair (a j) 0).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (pair (a j) 0).isLt⟩ : Fin (2*n t))= pair prev 1 := by
      apply Fin.ext
      change 2*(a j).val+0-1=2*prev.val+1
      have := Fin.pos_iff_ne_zero.mpr z
      omega
    rw [eq,inflate_pair]
    rfl

theorem port_doubled_transitive (a b : Perm (Fin (n t)))
    (evenOrbit : ∀ i j, (b*a*(finRotate (n t))⁻¹).SameCycle i j)
    (oddOrbit : ∀ i j, (b*(finRotate (n t))⁻¹*a).SameCycle i j)
    (i j : Fin (2*n t+1)) : ∃ s : ℕ, ((P a b)^[s]) i=j := by
  classical
  let ret := portPerm (inflate a) (inflate b) (by dsimp [n]; omega)
  let f (z : Fin (2*n t+1)) : ℕ := if ret.SameCycle i z then 1 else 0
  have keep (z) : f (P a b z)=f z := by change f (ret z)=_; simp [f]
  let E := b*a*(finRotate (n t))⁻¹
  let O := b*(finRotate (n t))⁻¹*a
  have first (z : Fin (n t)) (nz : z≠0) : f (ev (E z))=f (ev z) := by
    let u := (finRotate (n t)).symm z
    have e : nextEv u=ev z := by
      apply Fin.ext
      have pred : u.val=z.val-1 := coe_finRotate_symm_of_ne_zero nz
      change 2*u.val+1+1=2*z.val+0
      have := Fin.pos_iff_ne_zero.mpr nz
      omega
    change f (ev (b (a u)))=_
    rw [←step_next,e,keep]
  have allE (z : Fin (n t)) : f (ev (E z))=f (ev z) := by
    rcases eq_or_ne z 0 with rfl|nz
    · exact missing_edge E 0 (fun k => f (ev k)) first
    · exact first z nz
  have even (z : Fin (n t)) : f (ev z)=f 0 :=
    constant_of_orbit E (fun k => f (ev k)) evenOrbit allE z 0
  have endE : f (Fin.last (2*n t))=f 0 := by
    have e : nextEv (Fin.last t)=Fin.last (2*n t) := Fin.ext (by dsimp [nextEv,pair,n]; omega)
    calc _ = f (nextEv (Fin.last t)) := congrArg f e.symm
         _ = f (P a b (nextEv (Fin.last t))) := (keep _).symm
         _ = _ := by rw [step_next,even]
  have startO : f (od (b (Fin.last t)))=f 0 := by rw [←zero_to_odd a b,keep]
  have allO (z : Fin (n t)) : f (od (O z))=f (od z) := by
    by_cases zero : a z=0
    · have e : O z = b (Fin.last t) := by
        change b ((finRotate (n t)).symm (a z))=_
        rw [zero,←finRotate_last,Equiv.symm_apply_apply]
      rw [e,startO,←keep (od z),step_odd,if_pos zero,endE]
    · change f (od (b ((finRotate (n t)).symm (a z))))=_
      have e := step_odd a b z
      rw [if_neg zero] at e
      rw [←e,keep]
  have odd (z : Fin (n t)) : f (od z)=f 0 :=
    (constant_of_orbit O (fun k => f (od k)) oddOrbit allO z (b (Fin.last t))).trans startO
  have all (z : Fin (2*n t+1)) : f z=f 0 := by
    by_cases last : z = Fin.last (2*n t)
    · exact last ▸ endE
    · have small := Fin.val_lt_last last
      let k : Fin (n t) := ⟨z.val/2,by dsimp [n] at *; omega⟩
      rcases Nat.mod_two_eq_zero_or_one z.val with hz|hz
      · have e : z=ev k := Fin.ext (by change z.val=2*(z.val/2)+0; omega)
        exact e ▸ even k
      · have e : z=od k := Fin.ext (by change z.val=2*(z.val/2)+0+1; omega)
        exact e ▸ odd k
  have ij : ret.SameCycle i j := by
    by_contra notIJ
    have eq := (all i).trans (all j).symm
    simp [f,notIJ,Perm.SameCycle.refl ret i] at eq
  exact ij.exists_nat_pow_eq

end CyclicEndpoints.Fold

end

section

/-! The finite shifted-product model from §2 of the folded-path argument
injects into the genuine collar alphabet. -/

namespace CyclicEndpoints.Fold
open Equiv Collar

private theorem reverse_rotation (t : ℕ) :
    Fin.revPerm*(finRotate (t+1))⁻¹*Fin.revPerm = finRotate (t+1) := by
  apply Equiv.ext
  intro i
  change ((finRotate (t+1)).symm i.rev).rev=finRotate (t+1) i
  rcases eq_or_ne i (Fin.last t) with rfl|neq
  · rw [Fin.rev_last,finRotate_last]
    have e : (finRotate (t+1)).symm 0=Fin.last t := (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    rw [e,Fin.rev_last]
  · have nzero : i.rev≠0 := by simpa [Fin.rev_ne_iff] using neq
    apply Fin.ext
    rw [coe_finRotate_of_ne_last neq]
    have prev := coe_finRotate_symm_of_ne_zero nzero
    have h := i.isLt
    change t+1-(((finRotate (t+1)).symm i.rev).val+1)=i.val+1
    change ((finRotate (t+1)).symm i.rev).val=(t+1-(i.val+1))-1 at prev
    have := Fin.val_lt_last neq
    omega

/-- An ordered pair of half-sized block reversals. Inputs u,v are
involutions; reflecting their entries recovers the ordinary left and right
avoiding permutations. The cycle test is precisely S*u*v as in the source. -/
def HalfDiagram (t : ℕ) := {uv : Perm (Fin (t+1)) × Perm (Fin (t+1)) //
  Function.Involutive uv.1 ∧ Function.Involutive uv.2 ∧
  Avoids (Fin.revPerm*uv.1) ∧ Avoids (uv.2*Fin.revPerm) ∧
  (∀ d, 0<d → d<t+1 → ¬joint (Fin.revPerm*uv.1) (uv.2*Fin.revPerm) d) ∧
  ∀ i j, (finRotate (t+1)*uv.1*uv.2).SameCycle i j}

noncomputable instance (t : ℕ) : Fintype (HalfDiagram t) := by
  classical unfold HalfDiagram; infer_instance

def doubleDiagram {t : ℕ} (D : HalfDiagram t) : Letters (t+1) := by
  let u := D.val.1
  let v := D.val.2
  let J : Perm (Fin (t+1)) := Fin.revPerm
  let S := finRotate (t+1)
  let a := J*u
  let b := v*J
  have hu := D.property.1
  have hv := D.property.2.1
  have ha := D.property.2.2.1
  have hb := D.property.2.2.2.1
  have nocut := D.property.2.2.2.2.1
  have cy := D.property.2.2.2.2.2
  have ju : J*J=1 := Equiv.ext Fin.rev_rev
  have iu : u⁻¹=u := Equiv.ext (fun i => u.injective (by simpa using (hu i).symm))
  have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
  have prodE : b*a*S⁻¹ = (S*u*v)⁻¹ := by
    calc _ = v*(J*J)*u*S⁻¹ := by dsimp [a,b]; group
         _ = _ := by rw [ju,mul_inv_rev,mul_inv_rev,iu,iv]; group
  have prodO : b*S⁻¹*a = v*(S*u*v)*v⁻¹ := by
    calc _ = v*(J*S⁻¹*J)*u := by dsimp [a,b]; group
         _ = _ := by rw [show J*S⁻¹*J=S from reverse_rotation t]; group
  refine ⟨⟨inflate a,inflate b⟩,inflate_avoids ha,inflate_avoids hb,?_,by omega,?_⟩
  · intro d hd ds joint2
    have even := joint_even ds joint2
    have eh : d=2*(d/2) := by omega
    exact nocut (d/2) (by omega) (by omega) ((joint_double a b (d/2)).mp (by simpa only [←eh] using joint2))
  · apply port_doubled_transitive a b
    · rw [prodE]
      exact fun i j => (cy i j).inv
    · rw [prodO]
      intro i j
      exact Perm.sameCycle_conj.mpr (cy _ _)

theorem doubleDiagram_injective {t : ℕ} : Function.Injective (doubleDiagram (t:=t)) := by
  intro M N eq
  have extP (p q : Perm (Fin (t+1))) (same : inflate p=inflate q) : p=q := by
    apply Equiv.ext
    intro i
    have H := congrArg (fun f : Perm (Fin (2*(t+1))) => half (f (pair i 0))) same
    simpa only [inflate_pair,half_pair] using H
  have leq := congrArg (fun o : Letters (t+1) => o.val.1) eq
  have req := congrArg (fun o : Letters (t+1) => o.val.2) eq
  change inflate (Fin.revPerm*M.val.1) = inflate (Fin.revPerm*N.val.1) at leq
  change inflate (M.val.2*Fin.revPerm) = inflate (N.val.2*Fin.revPerm) at req
  exact Subtype.ext (Prod.ext (mul_left_cancel (extP _ _ leq)) (mul_right_cancel (extP _ _ req)))

theorem halfDiagram_card_le (t : ℕ) : Fintype.card (HalfDiagram t) ≤ Fintype.card (Letters (t+1)) :=
  Fintype.card_le_of_injective _ doubleDiagram_injective

end CyclicEndpoints.Fold

end

section

/-! The only finite numerical input needed for Question 4.13 can be
given in the paper's exact cut-set model: disjoint cuts of the line and
a transitive shifted product of their block reversals. -/

namespace CyclicEndpoints.Fold
open Equiv Collar

def MaskDiagram (t : ℕ) := {ab : Finset (Fin t) × Finset (Fin t) //
  Disjoint ab.1 ab.2 ∧ ∀ i j, (finRotate (t+1)*CutBlocks.perm ab.1*CutBlocks.perm ab.2).SameCycle i j}

noncomputable instance (t : ℕ) : Fintype (MaskDiagram t) := by
  classical unfold MaskDiagram; infer_instance

def toHalf {t : ℕ} (D : MaskDiagram t) : HalfDiagram t := by
  let u := CutBlocks.perm D.val.1
  let v := CutBlocks.perm D.val.2
  refine ⟨⟨u,v⟩,CutBlocks.reverse_twice _,CutBlocks.reverse_twice _,CutBlocks.avoids _,?_,?_,D.property.2⟩
  · have hv : Function.Involutive v := CutBlocks.reverse_twice D.val.2
    have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
    have e : (Fin.revPerm*v)⁻¹ = v*Fin.revPerm := by rw [mul_inv_rev,iv]; rfl
    exact e ▸ avoids_inverse (CutBlocks.avoids D.val.2)
  · intro d pos small h
    let j : Fin t := ⟨d-1,by omega⟩
    have disj : j∈D.val.1 → j∈D.val.2 → False := fun h₁ h₂ => (Finset.disjoint_left.mp D.property.1) h₁ h₂
    apply disj
    · apply (CutBlocks.cutoff D.val.1 j).mpr
      intro i hi
      have it : i.val < d := by dsimp [j] at hi; omega
      have val := h.1 i it
      change t+1 ≤ t+1-((u i).val+1)+d at val
      have sz := (u i).isLt
      change (u i).val ≤ d-1
      omega
    · apply (CutBlocks.cutoff D.val.2 j).mpr
      intro i hi
      have r : t+1 ≤ i.rev.val+d := by
        change t+1 ≤ (t+1-(i.val+1))+d
        dsimp [j] at hi
        have := i.isLt
        omega
      have val := h.2 i.rev r
      change (v i.rev.rev).val < d at val
      rw [Fin.rev_rev] at val
      change (v i).val ≤ d-1
      omega

theorem toHalf_injective {t : ℕ} : Function.Injective (toHalf (t:=t)) := by
  intro L R e
  apply Subtype.ext
  exact Prod.ext (CutBlocks.perm_injective (congrArg (fun h : HalfDiagram t => h.val.1) e))
    (CutBlocks.perm_injective (congrArg (fun h : HalfDiagram t => h.val.2) e))

/-- A direct finite combinatorial bridge from the distinct cut pairs to
actual larger permutations, for every half-size. -/
theorem mask_card_le (t : ℕ) : Fintype.card (MaskDiagram t) ≤ h (t+1) :=
  (Fintype.card_le_of_injective _ toHalf_injective).trans (halfDiagram_card_le t)

end CyclicEndpoints.Fold

end

section

/-! A binary mask provides an executable form of the same adjacent block
reflection as the interval definition. The scan stops at the first set bit
on either side of the given site. -/

namespace CyclicEndpoints.CutBlocks
variable {t : ℕ}

def cutMask (t mask : ℕ) : Finset (Fin t) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

theorem mask_injective {m n : ℕ} (hm : m<2^t) (hn : n<2^t)
    (eq : cutMask t m=cutMask t n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<t
  · have h := Finset.ext_iff.mp eq (⟨i,hi⟩ : Fin t)
    apply Bool.eq_iff_iff.mpr
    simpa only [cutMask,Finset.mem_filter,Finset.mem_univ,true_and] using h
  · have pow : 2^t ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le pow),Nat.testBit_lt_two_pow (hn.trans_le pow)]

def lower (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if mask.testBit i then i+1 else lower mask i

def upper (mask : ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | r+1,i => if mask.testBit i then i else upper mask r (i+1)

def mirror (t mask i : ℕ) := lower mask i + upper mask (t-i) i - i

private theorem level_lt_at {c : Finset (Fin t)} {i j : Fin (t+1)} {d : Fin t}
    (mem : d∈c) (low : i.val≤d.val) (high : d.val<j.val) : level c i<level c j := by
  have bef : d∉preceding c i := by simp [preceding,low.not_gt]
  have aft : d∈preceding c j := Finset.mem_filter.mpr ⟨mem,high⟩
  have lt : i≤j := show i.val≤j.val by omega
  exact Finset.card_lt_card ((preceding_mono c lt).ssubset_of_ne (fun e => bef (e ▸ aft)))

private theorem no_level_change {c : Finset (Fin t)} (d : Fin t) (no : d∉c) :
    level c d.castSucc=level c d.succ := by
  unfold level
  apply congrArg Finset.card
  ext z
  simp only [preceding,Finset.mem_filter,Fin.val_succ,Fin.val_castSucc]
  constructor
  · exact fun h => ⟨h.1,by omega⟩
  · intro h
    have nv : z.val≠d.val := fun eq => no ((Fin.ext eq : z=d) ▸ h.1)
    exact ⟨h.1,by omega⟩

theorem lower_eq (mask : ℕ) (i : Fin (t+1)) : lower mask i.val=(lo (cutMask t mask) i).val := by
  let c := cutMask t mask
  induction i using Fin.induction with
  | zero =>
    have le := lo_le c 0
    exact (Nat.eq_zero_of_le_zero le).symm
  | succ d ih =>
    change (if mask.testBit d.val then d.val+1 else lower mask d.val) = (lo c d.succ).val
    by_cases bit : mask.testBit d.val=true
    · rw [if_pos bit]
      have mem : d∈c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩
      have le := lo_le c d.succ
      have same := level_lo c d.succ
      change (lo c d.succ).val ≤ d.val+1 at le
      by_contra ne
      have lt := level_lt_at mem (show (lo c d.succ).val ≤ d.val by omega) (show d.val<d.succ.val by simp)
      omega
    · rw [if_neg bit]
      have no : d∉c := fun mem => bit (Finset.mem_filter.mp mem).2
      exact ih.trans (congrArg Fin.val (lo_eq c (no_level_change d no)))

theorem upper_eq (mask : ℕ) (r : ℕ) (i : Fin (t+1)) (endAt : r+i.val=t) :
    upper mask r i.val=(hi (cutMask t mask) i).val := by
  let c := cutMask t mask
  induction r generalizing i with
  | zero =>
    have le := le_hi c i
    have hiBound := (hi c i).isLt
    change i.val ≤ (hi c i).val at le
    change i.val = (hi c i).val
    omega
  | succ r ih =>
    let d : Fin t := ⟨i.val,by omega⟩
    have origin : i=d.castSucc := rfl
    change (if mask.testBit i.val then i.val else upper mask r (i.val+1)) = (hi c i).val
    by_cases bit : mask.testBit i.val=true
    · rw [if_pos bit]
      have mem : d∈c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩
      have le := le_hi c i
      have same := level_hi c i
      change i.val ≤ (hi c i).val at le
      by_contra ne
      have lt := level_lt_at mem (show i.val ≤ d.val from le_rfl) (show d.val<(hi c i).val by change i.val < _; omega)
      omega
    · rw [if_neg bit]
      have no : d∉c := fun mem => bit (Finset.mem_filter.mp mem).2
      exact (ih d.succ (by change r+(i.val+1)=t; omega)).trans
        (congrArg Fin.val (hi_eq c (no_level_change d no).symm))

theorem mirror_spec (t mask : ℕ) (i : Fin (t+1)) :
    mirror t mask i.val=((perm (cutMask t mask)) i).val := by
  unfold mirror
  rw [lower_eq mask i,upper_eq mask _ i (by have := i.isLt; omega)]
  rfl

end CyclicEndpoints.CutBlocks

end

section

/-! A proof-producing checker for the already reported finite coefficients.
Each certificate block contains distinct increasing binary mask identifiers.
Only positive witness orbits are used, so an incomplete certificate still
gives a true lower bound. -/

namespace CyclicEndpoints.Fold.Certificate
open Equiv CutBlocks

def next (t u v i : ℕ) : ℕ :=
  let j := mirror t u (mirror t v i)
  if j=t then 0 else j+1

def visited (t u v : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | r+1,i => 2^i ||| visited t u v r (next t u v i)

abbrev step (t u v : ℕ) := finRotate (t+1) * perm (cutMask t u) * perm (cutMask t v)

theorem next_spec (t u v : ℕ) (i : Fin (t+1)) : next t u v i.val = (step t u v i).val := by
  unfold next
  rw [mirror_spec t v i,mirror_spec t u]
  change (if _ then _ else _) = (finRotate (t+1) _).val
  rw [coe_finRotate]
  congr 1
  apply propext
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem visited_sound (t u v r : ℕ) (i j : Fin (t+1))
    (hit : (visited t u v r i.val).testBit j.val) : (step t u v).SameCycle i j := by
  induction r generalizing i with
  | zero => simp [visited] at hit
  | succ r ih =>
    simp only [visited,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with h|h
    · exact (Fin.ext h).sameCycle _
    · rw [next_spec] at h
      exact (ih _ h).of_apply_left

def accepted (t code : ℕ) : Bool :=
  let u := code / 2^t
  let v := code % 2^t
  decide (u < 2^t) && (u &&& v == 0) && (visited t u v (t+1) 0 == 2^(t+1)-1)

def accepted_diagram (t id : ℕ) (good : accepted t id=true) : MaskDiagram t := by
  let u := id/2^t
  let v := id%2^t
  have conditions : (u < 2^t ∧ u &&& v=0) ∧ visited t u v (t+1) 0=2^(t+1)-1 := by
    simpa [accepted,u,v] using good
  refine ⟨⟨cutMask t u,cutMask t v⟩,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro d hu hv
    have U := (Finset.mem_filter.mp hu).2
    have V := (Finset.mem_filter.mp hv).2
    have bad := congrArg (fun x : ℕ => x.testBit d.val) conditions.1.2
    simp [Nat.testBit_and,U,V] at bad
  · have all (j : Fin (t+1)) : (step t u v).SameCycle 0 j := by
      apply visited_sound (r:=t+1)
      change (visited t u v (t+1) 0).testBit j.val=true
      rw [conditions.2]
      simp [Nat.testBit_two_pow_sub_one,j.isLt]
    exact fun i j => (all i).symm.trans (all j)

def goodSet (t bound : ℕ) := (Finset.range bound).filter (fun id => accepted t id=true)
def count (t bound : ℕ) := (goodSet t bound).card

theorem count_le (t b : ℕ) : count t b ≤ Fintype.card (MaskDiagram t) := by
  let f (z : ↥(goodSet t b)) := accepted_diagram t z.val (Finset.mem_filter.mp z.property).2
  have inj : Function.Injective f := by
    intro i j eq
    have bound (z : ↥(goodSet t b)) : z.val/2^t < 2^t := by
      have g := (Finset.mem_filter.mp z.property).2
      simp [accepted] at g
      exact g.1.1
    have hu := congrArg (fun h : MaskDiagram t => h.val.1) eq
    have hv := congrArg (fun h : MaskDiagram t => h.val.2) eq
    have a := mask_injective (bound i) (bound j) hu
    have b' := mask_injective (Nat.mod_lt i.val (by positivity : 0<2^t))
      (Nat.mod_lt j.val (by positivity : 0<2^t)) hv
    apply Subtype.ext
    have fi := Nat.mod_add_div i.val (2^t)
    have fj := Nat.mod_add_div j.val (2^t)
    rw [a,b',fj] at fi
    exact fi.symm
  simpa [count] using Fintype.card_le_of_injective _ inj

theorem count_mono (t : ℕ) : Monotone (count t) := by
  intro i j ij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ij))

private theorem count_step (t id : ℕ) (g : accepted t id=true) :
    count t (id+1) = count t id+1 := by
  unfold count goodSet
  simp [Finset.range_add_one,Finset.filter_insert,g]

/-- The integers packed into one natural number use exactly 2t binary bits
per entry. Their strict order proves distinctness across every accepted pair. -/
def checkChunk (t bound : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,lo,_ => decide (lo≤bound)
  | n+1,lo,data =>
    let code := data % (2^(2*t))
    decide (lo ≤ code) && accepted t code && checkChunk t bound n (code+1) (data / 2^(2*t))

theorem chunk_sound {t bound n lo data : ℕ} (check : checkChunk t bound n lo data=true) :
    count t lo+n ≤ count t bound := by
  induction n generalizing lo data with
  | zero => exact (Nat.add_zero _ ▸ count_mono t (of_decide_eq_true check))
  | succ n ih =>
    let code := data%(2^(2*t))
    have c : (lo ≤ code ∧ accepted t code=true) ∧
        checkChunk t bound n (code+1) (data/2^(2*t))=true := by simpa [checkChunk,code] using check
    have h := ih c.2
    have a := count_mono t c.1.1
    have stepN := count_step t code c.1.2
    omega

theorem append_bounds {a b c m n : ℕ} (l : a+m≤b) (r : b+n≤c) : a+(m+n)≤c := by omega

theorem final_bound {t hi n : ℕ} (g : count t 0+n≤count t hi) : n ≤ h (t+1) := by
  have lo := (count_le t hi).trans (mask_card_le t)
  omega

end CyclicEndpoints.Fold.Certificate

end

section

/-! Positive binary-mask certificates for the original coefficient table.
Each packed natural lists ascending identifiers, low-order digit first.
The Lean kernel checks every visited orbit using chunk_sound. -/

namespace CyclicEndpoints.Fold.Certificate


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_0_0 : count 0 0+1 ≤ count 0 1 :=
  chunk_sound (data:=0) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_0 : 1 ≤ h 1 :=
  final_bound (t:=0) (hi:=1) check_0_0


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_1_0 : count 1 0+1 ≤ count 1 1 :=
  chunk_sound (data:=0) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_1 : 1 ≤ h 2 :=
  final_bound (t:=1) (hi:=1) check_1_0


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_2_0 : count 2 0+4 ≤ count 2 10 :=
  chunk_sound (data:=37920) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_2 : 4 ≤ h 3 :=
  final_bound (t:=2) (hi:=10) check_2_0


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_3_0 : count 3 0+7 ≤ count 3 50 :=
  chunk_sound (data:=3405393215616) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_3 : 7 ≤ h 4 :=
  final_bound (t:=3) (hi:=50) check_3_0


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_4_0 : count 4 0+22 ≤ count 4 196 :=
  chunk_sound (data:=73200231630774717121875672158064070045274261642543616) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_4 : 22 ≤ h 5 :=
  final_bound (t:=4) (hi:=196) check_4_0


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_5_0 : count 5 0+40 ≤ count 5 774 :=
  chunk_sound (data:=1951199053338433070595899615739021711544210770931047108317638411807716416030053560910316108747030910856291329173975205888) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_5_1 : count 5 774+1 ≤ count 5 838 :=
  chunk_sound (data:=837) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_5 : 41 ≤ h 6 :=
  final_bound (t:=5) (hi:=838) (append_bounds check_5_0 check_5_1)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_6_0 : count 6 0+40 ≤ count 6 514 :=
  chunk_sound (data:=391076000812175865035832779744761273602432436268237627016777694508817773230603550938082687269244605067598017984458417910206422655177548084813824) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_6_1 : count 6 514+40 ≤ count 6 2185 :=
  chunk_sound (data:=1664932001637731245101388280284096212023106703712930853529710920126766172733532542547453631536578627075017914787481496859647383206688703868060162) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_6_2 : count 6 2185+33 ≤ count 6 3588 :=
  chunk_sound (data:=141368336089566461131524158827554935396499424399308426759352602999458444924524441198914551407979524308212839168701192336) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_6 : 113 ≤ h 7 :=
  final_bound (t:=6) (hi:=3588) (append_bounds (append_bounds check_6_0 check_6_1) check_6_2)


end CyclicEndpoints.Fold.Certificate

end

section

/-! Positive binary-mask certificates for the original coefficient table.
Each packed natural lists ascending identifiers, low-order digit first.
The Lean kernel checks every visited orbit using chunk_sound. -/

namespace CyclicEndpoints.Fold.Certificate


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_0 : count 7 0+40 ≤ count 7 817 :=
  chunk_sound (data:=187972281221359796345849757858416461253235421894790581787148991216492437444505642438039000017473579679508461293802349872052641124945068273128610255342778434107272626176) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_1 : count 7 817+40 ≤ count 7 2572 :=
  chunk_sound (data:=592251537169193380756857596304687618925692139114170504175174743201575559412236534353449850765062832792461526215514706310075798269068765057379136898096433886628794090304) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_2 : count 7 2572+40 ≤ count 7 8205 :=
  chunk_sound (data:=1889860678927145048496060336509277652631395014817399910196870855063246409686595305090509780629719336682653461877067466809907777602021956281219036253277062651762011294272) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_3 : count 7 8205+40 ≤ count 7 8962 :=
  chunk_sound (data:=2064239027961853319278720098331472701538818618185939051401275656021417637163779639094318365029742086946758020071885930698705561658084113845650596396167674784559791349774) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_4 : count 7 8962+40 ≤ count 7 10282 :=
  chunk_sound (data:=2368315143657635779689207305929001647141837739272420119562442079647800506001924150430726465645315480650991796180347168898899325102397501627656479486668824441261956277001) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_5 : count 7 10282+40 ≤ count 7 12309 :=
  chunk_sound (data:=2835251714194977032615689814021741300055750447973624024824871718165401691110230446544578792286703965262458421159723287943695008637017707580148624651782615916985933588524) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_7_6 : count 7 12309+21 ≤ count 7 14344 :=
  chunk_sound (data:=27865341399272005528516101518751334169223978619280941831866336623819143337757606075052053) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_7 : 261 ≤ h 8 :=
  final_bound (t:=7) (hi:=14344) (append_bounds (append_bounds (append_bounds check_7_0 check_7_1) (append_bounds check_7_2 check_7_3)) (append_bounds (append_bounds check_7_4 check_7_5) check_7_6))


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_0 : count 8 0+40 ≤ count 8 553 :=
  chunk_sound (data:=38429329473455587104764073782278085064311526954805745949530267694142358144007778767203235911487023307560965952738211405179413548886624371138771968965395513026156220036107766968773837198589952) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_1 : count 8 553+40 ≤ count 8 2054 :=
  chunk_sound (data:=142926535719201357216895579751493155765659449160089173015904176976133704085437045451418130927627686745881390314415896999912273130871020745674267875467811732356178465934008859628887369700606528) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_2 : count 8 2054+40 ≤ count 8 4225 :=
  chunk_sound (data:=294067983066500374891786487764279317860655476252206451438215044909758096173503406873268887111754789656300801075870489452682231689640443588063399721886166671374887466464144940342975641178605600) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_3 : count 8 4225+40 ≤ count 8 8210 :=
  chunk_sound (data:=571497290919919246484882979383707992276729244754644199991882491025715820963995443365920570282795218310994769281542330355106069107691338258307245525688726651124557846831605004669942041644372104) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_4 : count 8 8210+40 ≤ count 8 10770 :=
  chunk_sound (data:=749720335328623411871552539720586830996091004557221017741403284611722709753395630184819334233718660311949245079886661842051821571534970113494514836626275767773949266977810035195515467260567572) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_5 : count 8 10770+40 ≤ count 8 17409 :=
  chunk_sound (data:=1211916560477239402884239735468290324351462813891553454964119386125010281898083969311362542624723906685888328988919487209833589249935518808928081434798487630051897474529696850367736219200137749) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_6 : count 8 17409+40 ≤ count 8 32770 :=
  chunk_sound (data:=2281320387325552543442859268797135678941479777698585350233745822841026137644770895758482202686276488562574321404930843223340644555418235849508892291119576619585477231252697199670261038184416257) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_7 : count 8 32770+40 ≤ count 8 33796 :=
  chunk_sound (data:=2352752738797430506289035807849401747870937933117285007714767982354231241060839772721695687776607627125663907487673108623198122786413588668410368738542082947464324839543281469304524338020843522) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_8 : count 8 33796+40 ≤ count 8 34902 :=
  chunk_sound (data:=2429751124223892450799297528062388802345551145473218446473078820922891302091047408682419274194593421286631216212046507338154145864661650585223442183164059944546802644048637911035327246643201033) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_9 : count 8 34902+40 ≤ count 8 37414 :=
  chunk_sound (data:=2604632494828849746738617585119369550667300115569939381391194401933642041867644898654349001771571831842365888172749485969733605474050776306528721153054409718558126770775142573960543419714865444) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_10 : count 8 37414+40 ≤ count 8 40962 :=
  chunk_sound (data:=2851636990430833437914965592710081175979674265370318629175079770423372740784846834744868165007499241203862383781628433200838875216602100183784801703057948042384603913773790304265911606459601449) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_11 : count 8 40962+40 ≤ count 8 42060 :=
  chunk_sound (data:=2928079496411549498857012874326368135204458755486260294274575103753792615146838100318951409902938788717148427735779619822767960381045651813820029509107681009870770656358853552671981197542662148) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_12 : count 8 42060+40 ≤ count 8 45578 :=
  chunk_sound (data:=3172996492245000314436369504755789061774219599887417337299131966069034666048831193121085932465046308717117018606036755960452512130261000805572506904737040883099510636684261610964409784028734547) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_13 : count 8 45578+40 ≤ count 8 50210 :=
  chunk_sound (data:=3495469299648840483965076452721843348968159260473844947434678809031317814174283815970665741202519152436760572688747912376177305907713862153046799430066451752183310354773666138059015877879771661) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_14 : count 8 50210+40 ≤ count 8 55332 :=
  chunk_sound (data:=3852054652847900659052684286659700483207476658067143863481187333399856308348251151934667221195365043067181718965934570748021701421769596405803172619622652050253198634073282715347578187181442089) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_8_15 : count 8 55332+8 ≤ count 8 57870 :=
  chunk_sound (data:=300477611513514826317579169520918321188) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_8 : 608 ≤ h 9 :=
  final_bound (t:=8) (hi:=57870) (append_bounds (append_bounds (append_bounds (append_bounds check_8_0 check_8_1) (append_bounds check_8_2 check_8_3)) (append_bounds (append_bounds check_8_4 check_8_5) (append_bounds check_8_6 check_8_7))) (append_bounds (append_bounds (append_bounds check_8_8 check_8_9) (append_bounds check_8_10 check_8_11)) (append_bounds (append_bounds check_8_12 check_8_13) (append_bounds check_8_14 check_8_15))))


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_0 : count 9 0+40 ≤ count 9 1057 :=
  chunk_sound (data:=22218896880183754260801514043077945783143360108405313793933293157562589947497637266703666794263498966687754551816931620025215868349139304992381458479760499146841207566729389617600443962808425915783376665716755791872) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_1 : count 9 1057+40 ≤ count 9 2307 :=
  chunk_sound (data:=48519678563489647745975161561359951303052770793851287098815379787959158576464171885231174409933209283943765610584284396810590832725548149502406967616307439022201068330279131654820329639309592520429252787259175863432) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_2 : count 9 2307+40 ≤ count 9 4993 :=
  chunk_sound (data:=105034789542242909984461553986753291372684464182525578133963563131559457179384064443674440809973355149755734982709949757627755752802914516672602419535513654764444323710745221157976948938384621394529222177870357989664) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_3 : count 9 4993+40 ≤ count 9 8386 :=
  chunk_sound (data:=176425631068025949442969890382873367652878674293705240939346670934573711115601968022005706603347322063033019340614351067881314522266981658975744831381480292918790917323958411616512296577694275776598881414293741376544) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_4 : count 9 8386+40 ≤ count 9 10378 :=
  chunk_sound (data:=218338553415352548736247494197088617329068346406007804869040289308839086938142778849809301899766739810181897518902835328280127225867033164070236246210050320602336134145420823985727523642079764077928056203474663121090) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_5 : count 9 10378+40 ≤ count 9 16921 :=
  chunk_sound (data:=356007354913915151643898073978500539198771275895134288282081561252023025201836176907385217609873854204664303928971389553387869818468578390384585846994763986720818838484677394949259301423330175719029829963622947760267) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_6 : count 9 16921+40 ≤ count 9 21253 :=
  chunk_sound (data:=447155338159939548787431100429383821205043997883053044510440826445861698639584880145018644435771884650351920730934874192336716524813399168023741589565425122228573495163942134254969275384729075920806996868416873185924) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_7 : count 9 21253+40 ≤ count 9 32781 :=
  chunk_sound (data:=689711650211377115747154468739068640102608340615107554536522689344908149356864998868249244207078554066394613826418950157675327563061577651058553218856644337401210099436471816301556742408742565939518324579364355462272) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_8 : count 9 32781+40 ≤ count 9 34049 :=
  chunk_sound (data:=716391145225566618868127907780773540323603260603537615299084944414541915710987740460715523213175932246595044512967075064609743448980942937683634958309920036850549452364470738546182036981773797951132207992740532748301) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_9 : count 9 34049+40 ≤ count 9 37141 :=
  chunk_sound (data:=781448770363986987232903153151566601353691184344318254383444110962468460594212438855794078371279757866101905715990617030898324947358037262996301062568261137822390425773384602123511148809631103038200899185077626373381) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_10 : count 9 37141+40 ≤ count 9 42241 :=
  chunk_sound (data:=888755935324891076767385994023108576123223644606843744340385057701747502379344228373782709510225230761203167764535997522922607265201303119740726342694021764170374424981018318061801891466170137406053092391815282200853) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_11 : count 9 42241+40 ≤ count 9 51226 :=
  chunk_sound (data:=1077805957248880465100652496581693451739486005374453966755140623575780301691140793584953121997614117271373081645089463866103354290564875394285290139094555916518563707670000117869665873560850053511340570226514006418693) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_12 : count 9 51226+40 ≤ count 9 67626 :=
  chunk_sound (data:=1422872188553371016113776390261816662212826903282353867766354864551699526866099589784433956119983562127910873925210351239294876746291520504668411595797557277359473331507264357133844610320487300564937081987261983410203) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_13 : count 9 67626+40 ≤ count 9 74794 :=
  chunk_sound (data:=1573691380773182730598389352055498847560744371056944622579727993513575793190869430434561095158311918004933060666120847186908728832894016596668866405173799011620302666641916175181291636600965597099409911702034936039467) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_14 : count 9 74794+40 ≤ count 9 98314 :=
  chunk_sound (data:=2068566854271233510781523502170786536834823535776321152297307042174510187443468675892724584633835476492553384400390181097692753801765862777485075789093563865090064203193774120844303484665256777597414177926123192656941) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_15 : count 9 98314+40 ≤ count 9 131111 :=
  chunk_sound (data:=2758636195409453570218837738220028701281236197725725179026190589638929201945365849094181521766652502434409261078029947691155205977327635214838014527724669834046700060415647692748163151227951549862847090681339701461003) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_16 : count 9 131111+40 ≤ count 9 131589 :=
  chunk_sound (data:=2768693589700662085049697744981933596587076025479157478968974400487947552718779012199034930400244295674884406748627942668457212947025752867413109604965325211515619666335880111605881070820207780277520270255813304909872) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_17 : count 9 131589+40 ≤ count 9 132290 :=
  chunk_sound (data:=2783443091032212842827977622948351922855169045700819269709958957797247240859886392540740948512622914193472098720335203718227711285707477099323038252608548582516800464692205993702743510399087773482634408296077731168780) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_18 : count 9 132290+40 ≤ count 9 135174 :=
  chunk_sound (data:=2844124250272730170169938038531058587740781518729741282287452805758642353197226396098950159873900903189288572104941855876759890010020569506407489883617558514819115529094292109177018285157024005772503535543259142423749) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_19 : count 9 135174+40 ≤ count 9 136242 :=
  chunk_sound (data:=2866595635682776362816048521452612043022603286939447335843774032727026293639004207092388077495750646833063011573383382889761162811325448427010544404062986378136400169553500392846591591882009905494422636130174193242129) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_20 : count 9 136242+40 ≤ count 9 139397 :=
  chunk_sound (data:=2932978804874894017202565830868354328773810214673051261228420888706595218734904667811905405110173271689238320708993965662964969641055202873767781919245973040764388383594053464186294601601163024737353492590140720550965) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_21 : count 9 139397+40 ≤ count 9 141482 :=
  chunk_sound (data:=2976848505242134418307094245087337694222067843011454235820003207312692632577514487540393615487926709269375221500454179370799246995830686786385205837467588941998269420892839553037656300066514851853091558266277422571653) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_22 : count 9 141482+40 ≤ count 9 147525 :=
  chunk_sound (data:=3103996995608413754208246484619819834512992981017800810116443039928574036495801342095253365961688580602295315919227547441807729919962457285873249433080486431408212235888733491189916348914687487540266889112771149310123) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_23 : count 9 147525+40 ≤ count 9 148550 :=
  chunk_sound (data:=3125563634914422300908915539212234976303406638314467657950385299382917127679063822023681040264070238469252803579390684464410428621298775676687536198859653344718355452709519169621020070455349311402508950516698118766662) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_24 : count 9 148550+40 ≤ count 9 151558 :=
  chunk_sound (data:=3188853831755596239136372967444280257314359254457960523781787583430942193894118332544461515175851872396498153129032611492661760592573679959653629429234925864477621661807753752412507727422271142938527188502461183837256) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_25 : count 9 151558+40 ≤ count 9 153684 :=
  chunk_sound (data:=3233586196898830651357090936441988155485565579928095383970313184639647647134787337981804930526124858099543336854144605431986382135109855123713854950148142691857052636851331749782940454157630730728166056524193393692689) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_26 : count 9 153684+40 ≤ count 9 163882 :=
  chunk_sound (data:=3448158480086267898871860094069193184840635617407989024474482656160388088012392461730468135604544469212065814188105817585280002554376322144653910152762444671094660261783570935685138658308105208897975721506087866620051) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_27 : count 9 163882+40 ≤ count 9 164902 :=
  chunk_sound (data:=3469619916433465363378904004440010333472793387987147926259890274226544033541797548152381598805248203249363303649508125014333329258339100120384462778988438433390345029912690011700252148927180026430285224182730691346476) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_28 : count 9 164902+40 ≤ count 9 167955 :=
  chunk_sound (data:=3533856941348766390880298913559152231149332993791975016417964464397485782229697512143572233689092864728979284457146196117430362237091372576522190039087427551307237451950236577474084274683999021884715878699973876286512) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_29 : count 9 167955+40 ≤ count 9 169142 :=
  chunk_sound (data:=3558832161641432714605970832392184829207127319592538434818638270089027356964284519666790194022554817684660816604986586851474627107649562114716687527788712935188642768522597739693628881138679102182401293097204534644756) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_30 : count 9 169142+40 ≤ count 9 173102 :=
  chunk_sound (data:=3642153032165858359437506299583321709863017512005920553166255631938605725520373466830578422704902610503350509999495635185788046161544162533242477265824049518018177520272828501208935967242582994267974952007243416901651) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_31 : count 9 173102+40 ≤ count 9 177190 :=
  chunk_sound (data:=3728167099976918823732060361772639619632434831417384413896803322576321081179737030975693057079096335950129724311877016791723494904301878416286694119655879444531641488963409367651000462932432337058591420256507984782465) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_32 : count 9 177190+40 ≤ count 9 184326 :=
  chunk_sound (data:=3878312994721060775232013208366753944832032705993248154169331948612256260128986025751326464411808099853309747067102908185008944517701371817106995623534534551808580977043168509020820189343277855908718484071677397742721) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_33 : count 9 184326+40 ≤ count 9 196681 :=
  chunk_sound (data:=4138269902472227565989414472833231775445539372573678124038624750456754056966416273674607904093401142869704835006230188952990147123719613771511994828845444077193397615112822912802660388951204480640812090569063056199697) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_34 : count 9 196681+40 ≤ count 9 200740 :=
  chunk_sound (data:=4223673794840021583590494727350622774742508780915269254280131927166850323755545983910952501527647557233955671942846704455180095461462891769208261026061443281083745038383457825069700617558425841435672878594275820109904) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_35 : count 9 200740+40 ≤ count 9 205930 :=
  chunk_sound (data:=4332874632563778727472387356748679386644993793633180059429217429425402503695032809751066156322330450150581220695441535398554771083732823696688264082700602333506698843002476021964838517034457241350476133365732836053028) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_36 : count 9 205930+40 ≤ count 9 214097 :=
  chunk_sound (data:=4504713407387412530824552153114254904285183969818219995526954674407929655234424405605163092726245562179116125139787766710021634555600568475004407022062478161617388124606187007569281740060103077507165363240399727436909) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_37 : count 9 214097+40 ≤ count 9 230430 :=
  chunk_sound (data:=4848369917373661046591068229387127190437270826735872227563682404555144728711376732466161771753609966368007164201090233095269908513365342749564820649084293553804694864762419364912985783766983043729840954136186913244245) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_9_38 : count 9 230430+5 ≤ count 9 245768 :=
  chunk_sound (data:=1160606031272594042322913299) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_9 : 1525 ≤ h 10 :=
  final_bound (t:=9) (hi:=245768) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_9_0 check_9_1) (append_bounds check_9_2 check_9_3)) (append_bounds (append_bounds check_9_4 check_9_5) (append_bounds check_9_6 check_9_7))) (append_bounds (append_bounds (append_bounds check_9_8 check_9_9) (append_bounds check_9_10 check_9_11)) (append_bounds (append_bounds check_9_12 check_9_13) (append_bounds check_9_14 check_9_15)))) (append_bounds (append_bounds (append_bounds (append_bounds check_9_16 check_9_17) (append_bounds check_9_18 check_9_19)) (append_bounds (append_bounds check_9_20 check_9_21) (append_bounds check_9_22 check_9_23))) (append_bounds (append_bounds (append_bounds check_9_24 check_9_25) (append_bounds check_9_26 check_9_27)) (append_bounds (append_bounds check_9_28 check_9_29) (append_bounds check_9_30 check_9_31))))) (append_bounds (append_bounds (append_bounds check_9_32 check_9_33) (append_bounds check_9_34 check_9_35)) (append_bounds (append_bounds check_9_36 check_9_37) check_9_38)))


end CyclicEndpoints.Fold.Certificate

end

section

/-! Positive binary-mask certificates for the original coefficient table.
Each packed natural lists ascending identifiers, low-order digit first.
The Lean kernel checks every visited orbit using chunk_sound. -/

namespace CyclicEndpoints.Fold.Certificate


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_0 : count 10 0+40 ≤ count 10 545 :=
  chunk_sound (data:=3459361227253991047694735455129640230833082881754813404700618546362442401513479522394896979942982669725424669656975260296675745427366637807672153050009147513530662399761996652402920151196623418049992726491676386092991402731665132206686208) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_1 : count 10 545+40 ≤ count 10 2113 :=
  chunk_sound (data:=13430461654744262608865462881200435725420599773253003619085088132991652531488152811755368050657232870427607703704253149472397963362068292406177076614917636993754676559004079816207365723479935445747045842423993569929251352547086180573774376) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_2 : count 10 2113+40 ≤ count 10 4115 :=
  chunk_sound (data:=26161420375756240910660695024459878531241877234723541128244605194096420256755640565120411319935732296460228397407806794242727840399717272939935099614990213274843271723407723101066131641299648835502879868447794456741975958102461325873514561) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_3 : count 10 4115+40 ≤ count 10 6273 :=
  chunk_sound (data:=39884401327895716815882582730351704150906798985113970963950220370920110294909392000287230080955019546799875829495465767027402900418891724768318927455526082397587725584624950160646360065195014239719140122995347732026207741581875512067756064) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_4 : count 10 6273+40 ≤ count 10 9637 :=
  chunk_sound (data:=61276481769771396606017780114189121610001853115620730382061335952639755528537389992286622691342130222677545859832129485491763246814467086555782494596950239493639363294518428077500276026769632569341727122057462310696710889123583396256160016) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_5 : count 10 9637+40 ≤ count 10 12995 :=
  chunk_sound (data:=82630407484559738968541661582981905517181622941905014654244171239007026318181629329061596777801419654283228616910095475933597502131568133764284720474582077384001666706382971024295416058250396324026920021161613403488562066251257017593243140) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_6 : count 10 12995+40 ≤ count 10 17409 :=
  chunk_sound (data:=110699561649424743872727289592954879176104365629896518033169626299627519497270475584051048818309359436658042945818202275966356836535021802646165911063750078776351217660161237547406083763833439305709057082152720615967462850633285820334748416) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_7 : count 10 17409+40 ≤ count 10 21121 :=
  chunk_sound (data:=134304617238799449514233632528317703867984487544136350904340124055481049543489160943718127673537773681236204608104587792123068207357733316209392670748397850788628110620206240064592522845705893108533450350998314306254177479653646801731339268) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_8 : count 10 21121+40 ≤ count 10 32790 :=
  chunk_sound (data:=208509191267518689166882081676507264710871614867852324004782880640442161838197202756780162163976641945424552866611732318522288372255848743107322526268914881443757603818984028737123196847975619395580494741638304686654673772410352459375989378) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_9 : count 10 32790+40 ≤ count 10 35329 :=
  chunk_sound (data:=224654996610459182523389942171244110653094424009688684003589656895794251286215027453458430638955446646382011902193687020951222280838108962751920457483433501129098616370859810205305281822304530805864025868799119576222900511107952065399259160) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_10 : count 10 35329+40 ≤ count 10 39313 :=
  chunk_sound (data:=249989732103910882152181269693626824156777074900986088496446877040488040176861118189260017328279605615470032022589867899116004705967230562518616353976697638823075454893684014723812674897509892687464650098433695238490895787315216258128972296) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_11 : count 10 39313+40 ≤ count 10 49160 :=
  chunk_sound (data:=312607988441923857590455742832170035901281618644629080290351718948795632083171254184549752310301379635446801457879195715860177684259553816808000895744982512060158671099512417783562789885264862962463742813462407090252065998809466859040053761) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_12 : count 10 49160+40 ≤ count 10 57474 :=
  chunk_sound (data:=365477712800368317582154216346127412821529164755303399168055882481770110738317029209553201730881562293934560893125160050942690171383420469719768386430788642687377503995805072102408380812057992084287815188161774216963557303192591365706924163) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_13 : count 10 57474+40 ≤ count 10 66821 :=
  chunk_sound (data:=424916408464846778479117920591426215160946603980806484072055849634547033435508890942320256751075249918998539663767921386376967074030920161980665997224758267256763031591612344008929929301619214668721927457974113872935775834933160888529641857) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_14 : count 10 66821+40 ≤ count 10 70689 :=
  chunk_sound (data:=449513483525988062565335357686143592909558572539087527363649151652883665162968096023077187079173006794274546694571859870687996388975488184373896173507924746345299167446233975912038864760481009965380494802763529924451747785293074099213501712) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_15 : count 10 70689+40 ≤ count 10 77858 :=
  chunk_sound (data:=495102019036977917355502984089285668018405948133267559597678546944724073066159900862996815219640087699508977365850737950536260876395674455014051834569042533262826918555207164478272375137156847141329974104308262075848778825182100572822639904) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_16 : count 10 77858+40 ≤ count 10 98322 :=
  chunk_sound (data:=625235054286837852884712155658349177399762380666980076601218315697764553690777080719789071151593299105338361697282765220774951834518952731395266555544901443296409935152461074917212805372339452415271947578610201901098921166360320964926976275) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_17 : count 10 98322+40 ≤ count 10 108037 :=
  chunk_sound (data:=687013900515878300424317836875492044426768818236151064523729742715303565588444778006023538715564566898645456739606030397561832182503531025690506951073686418857467464869532534138323596972828907852145006040315051803203473919033344470925017108) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_18 : count 10 108037+40 ≤ count 10 131617 :=
  chunk_sound (data:=836961960190869956678325691832606525675362647103234076801027019885706224454666595028405405644935781731518063470501837223960559253521486673629253178564882286031405173702822372431531677878036772236011334933840156436697162315033585953553885201) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_19 : count 10 131617+40 ≤ count 10 135690 :=
  chunk_sound (data:=862862656779113722480926785287974583446577570341015225744766501279619437641420203016399788062577343516239395100721791087733219405009667041964613353998547095385143143813538412879685643625480574456566568184690578385147251348484708167313392168) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_20 : count 10 135690+40 ≤ count 10 140869 :=
  chunk_sound (data:=895796540166873691067215407135239343505442351970964972259826972578719939852985615700800526541563623423861230265838506153147347514965176374777430978527029590763057759278855682538003053056483746594058649523362759033771429401077317401313415691) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_21 : count 10 140869+40 ≤ count 10 148033 :=
  chunk_sound (data:=941353276978039161548613212509416599912617396571758176938056738264259757368283545485923872440585726370898049123169076909130037065520645562489438081092566584627367409393580356414265792793988794628905752895681826732651169875125690298518349825) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_22 : count 10 148033+40 ≤ count 10 152130 :=
  chunk_sound (data:=967406592426121268769919884639120118293357276704108414812768932941913396133297022817178844518026499594651494885073893989240226019945395788370393112288773169324898397508626062691624391823170068103538060240187311993282732823053875964234842689) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_23 : count 10 152130+40 ≤ count 10 163926 :=
  chunk_sound (data:=1042418773958439767855326345977157353653082712741324783651584378455947137956013312601944957012738373863020537384475944775267441681707978730421571613577627680452792255730943024712113916523529712848615891995951076553764285341232528498885810185) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_24 : count 10 163926+40 ≤ count 10 172101 :=
  chunk_sound (data:=1094404581346975103786985565897314713822800996242501354045123720902361421325570305325304723038850662588472534746022112498435580778218997836639158630353175522359744382657732094946273690814063668257737305164424255531060780650962901096598765656) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_25 : count 10 172101+40 ≤ count 10 196650 :=
  chunk_sound (data:=1250514622402740863223644289343484360084454444863091997831504338235515828121553651084435302233231626580324968412257134673458497776892427649951331597535961200950027358104032275671448538019355156429705008724841985269496105131205954200575057989) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_26 : count 10 196650+40 ≤ count 10 204853 :=
  chunk_sound (data:=1302678485174246642802932732912649561251278290614949036146943246847436900818334007648848786429818088755687805839494307318642412076778328412966379736810130842695239281369686786435812642193853512639040261284361695164376880921065436707302866988) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_27 : count 10 204853+40 ≤ count 10 219178 :=
  chunk_sound (data:=1393772881581608146123330006000872053161123311301146392343599623212105874813473316860330309072611507451956170595424408913732132178506575386692738258357420034975093915669708164426914916301327675705778784532856615290568813438986485963945091125) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_28 : count 10 219178+40 ≤ count 10 264198 :=
  chunk_sound (data:=1680060471679906633179637780119453355032251465864452519451682462756846303751473412024555702271172522312920334918313314626033125739997487213684468250871120349517458538128003719178646610580972966787069148117913653711129657707979135826265333793) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_29 : count 10 264198+40 ≤ count 10 270419 :=
  chunk_sound (data:=1719620558285430438404191502938267705678786484322882366757469703332085482400657950219631965401626824349237447925496431263754156528871024685235761712488872707889309523516434178262480992580574762623401766614751343606587356609182303523016280080) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_30 : count 10 270419+40 ≤ count 10 286849 :=
  chunk_sound (data:=1824100901924147477543140326669101996069700983307330891384146534236948809143472263564270273777341406403284518674559699491555295045624713673407758508483825144103275211064108499017252439848227431225583441534827357855714225434286160822289047636) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_31 : count 10 286849+40 ≤ count 10 299138 :=
  chunk_sound (data:=1902248130240311489236269778657681275246079114785008790157105079427732834925333489061340867290191105881097115891661831290674903884529040330116643702638958550856186883347450492366340492476856762906563273376879099898498111880843862080286385284) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_32 : count 10 299138+40 ≤ count 10 317514 :=
  chunk_sound (data:=2019103310317558302438101857803041164258086872638144294122676350680977545477610435671520531713700820851380782504870762849538666298674587103364827211495649992991205750938211982270468577283399957375707092921472495744406334106042286031500513417) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_33 : count 10 317514+40 ≤ count 10 393217 :=
  chunk_sound (data:=2500507635592542676809387998033302597640968537173608668146684263266431884059428052495564508141618039371690710351386065296997595812446207176539814283999067670208081022112293590962722110452276549630449129208993346207326571128534872153023373379) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_34 : count 10 393217+40 ≤ count 10 411694 :=
  chunk_sound (data:=2618005260367803318767263453669516016742086843311763982715980104578767907047582631267728868000188147481221412486914500077222864164363480017909941330591189804981595175163850424478877325679522883588709119421760701077883822740516804352121634820) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_35 : count 10 411694+40 ≤ count 10 524353 :=
  chunk_sound (data:=3334417379557510741587223706283303405929137432555559175460573392239210031546267908917909619212642574189801363117065053113543118709350541337904952631646014521046419836373665193732034444522881107832097929235287589654737522122997666334652125217) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_36 : count 10 524353+40 ≤ count 10 525361 :=
  chunk_sound (data:=3340827372750113941878945985397114628054688317168045751776489381785836083619883631756487793969597394373892013625251348327176805795061455898137046098224058931825597253477728112958474831689146044529193674533701478975897414231200404375433904193) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_37 : count 10 525361+40 ≤ count 10 527409 :=
  chunk_sound (data:=3353850846499092331143339740941079950710492660331785317540680240950431436253298506829962533466433816661223622428375127657059052613007242768790438281753595544901293252350865627633122592789638531571750798542890978818388985436424887438403961908) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_38 : count 10 527409+40 ≤ count 10 528738 :=
  chunk_sound (data:=3362302121505562298215840369063969689303894005217287027780864479496395691526482846798719170065479872812136500024066594837579484239134979049629412419197921128424433227422354156543552358796652771199483072668327836975585823133791115730889477568) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_39 : count 10 528738+40 ≤ count 10 532577 :=
  chunk_sound (data:=3386714783810147278872847225542125120927119833879530511910681117605250016189297001764809266554745825579111691204521285738128071907650574485276688995758043683200920499765829200310595666326971250122776303193638111202998542163131017469305033065) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_40 : count 10 532577+40 ≤ count 10 536674 :=
  chunk_sound (data:=3412768099130874189693112159098065492403349519334328462070819544856984080523882135175534268105977345445323100439655098687287865531268801581904060403658593391995032728294212290430889659117536285523529914075981271817499760155056752125094142112) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_41 : count 10 536674+40 ≤ count 10 540842 :=
  chunk_sound (data:=3439272912165649492945087042632634357864573685247505679737520592266847705755929174216554825784303010467235420770148344828767326801852577692444888031066022771112285493940179424768802078943300247985466510607188159153399486916528212537599602817) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_42 : count 10 540842+40 ≤ count 10 542762 :=
  chunk_sound (data:=3451482422887124054046099476678147094379781400440686778399234076628655490384383413123064651770769635821736348341921725140212635142831434076722903869732509213507063746004557789045406480327856077632781518922403446042899770373506063032496177324) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_43 : count 10 542762+40 ≤ count 10 544868 :=
  chunk_sound (data:=3464874729978522468229172041713144572920138662250452983885146741363892197531548650320343907878639961882683830656603872868905357217113897847516293335188200106195806278966680805562907018306430463453851296761289431992417737473304977709131647021) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_44 : count 10 544868+40 ≤ count 10 548901 :=
  chunk_sound (data:=3490521061632589833629203193412318970558287222019396010822953819013236520002175170238156928916518953085527657114665400072796067149894083389875000565133838967201233128178002682171782398703850973326177589553242385977574474192356620388655452265) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_45 : count 10 548901+40 ≤ count 10 557081 :=
  chunk_sound (data:=3542538664615913855109717068767580162259490187305451929514008537198247975085671641068483493289521974849995692202741636827621138429770255076325005468468817139207460972793465780731669858468277264461765057232915539404705946432247984615409082405) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_46 : count 10 557081+40 ≤ count 10 559170 :=
  chunk_sound (data:=3555822866403637492400151081160677566169010022428155147312111146511508855109403713094505596223091048990639055144144209600286664022760210508121388000459516603646906592394088387648490517425118940830465299777086492639532151644691210630236504129) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_47 : count 10 559170+40 ≤ count 10 563226 :=
  chunk_sound (data:=3581615457985360825392460274152132966715279714452110770025983034344498964713848884020789883452787510431259212631385774937624163620400746370613860620875145678805239263939194403545611491557882212294363871310284331829237098515321636071154419781) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_48 : count 10 563226+40 ≤ count 10 567638 :=
  chunk_sound (data:=3609671896250802576236608066903711748294774935547299055425076219606852397502745391012502810949395533085593775286114986331340462744957594133986526976158517666649090849342514176356843778223446677773238596069472821346952614331629356799036528713) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_49 : count 10 567638+40 ≤ count 10 581636 :=
  chunk_sound (data:=3698686849979904153297832006404971695889217315894205246985367294053979000611499368282472079244338227415897113539244568706871535907201571451856181027469436858264162584011791110961049189308514399163618759548851389101929054155608082404609667075) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_50 : count 10 581636+40 ≤ count 10 590009 :=
  chunk_sound (data:=3751931773568951422207050800329556594924058700051579609668745704194232679060835528239182643054598677618350174378998752129213805940006637907314264784304841367438743063364607344843878832106015018587223544911162084550791525980942594618722672707) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_51 : count 10 590009+40 ≤ count 10 590989 :=
  chunk_sound (data:=3758163711330067849663768992536744793927741578133224795754020030188652177939607006790704223201605400141739944417181682219278439542643899577564661997664294591847666473172238000763759462574474828554460372476840208944895294720538431712721961219) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_52 : count 10 590989+40 ≤ count 10 592281 :=
  chunk_sound (data:=3766379694620797485039892407000249318003155798906128117557122292568008452462346592726663975629908832932577039571681607130211578791923347930326419022236162735211612531626610589503803563198887986313657505631114089986016269805376190705606132884) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_53 : count 10 592281+40 ≤ count 10 594346 :=
  chunk_sound (data:=3779511277742749907933735906195071333655026983753381463650645146028838256971627058011288128728420138979548677515758376816169933575186319107536882444175792095898560746436375457313915488835598328765655433800539459606054453978078900113790011809) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_54 : count 10 594346+40 ≤ count 10 598198 :=
  chunk_sound (data:=3804006608682327025684026434074482233312504887757833741613073385382164211095673231933507848922190871173427736805581276419909435494576345548314888105085420617772768028690416762437960287516280478579150864562193787957545894150653275856654897579) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_55 : count 10 598198+40 ≤ count 10 600454 :=
  chunk_sound (data:=3818352783768991460893100298918977900261313111368397001816740551915786586792333387542425786158426691353154530861506634628357890537668212102082972439335248059708449869507975288502608767200206538576210653234661634115986414085923577941762580739) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_56 : count 10 600454+40 ≤ count 10 606502 :=
  chunk_sound (data:=3856812742572869138347165261079581885225757469643548332680067575366142089635659567160071755664680528457039396237187898480297780600040450737209058427705445393830744946397748206700736440109174869177514434470619562771498849415066933451153811857) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_57 : count 10 606502+40 ≤ count 10 608550 :=
  chunk_sound (data:=3869836220670114468424272182814773596608309648058404594959618777654730352228701343345801085056731442246901684579951617322920313472840719684929354822740822785885698681413502223924404470716590165485891446351719102350106706405176421755750269222) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_58 : count 10 608550+40 ≤ count 10 612522 :=
  chunk_sound (data:=3895094645963453411931458304218040738610250726166364329499398234174062571815300636631518391396690378907522592999197881007258551994748018580299720902415280369342247224431754478017764316914691840342583699393014771107921736468397774507345529129) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_59 : count 10 612522+40 ≤ count 10 622726 :=
  chunk_sound (data:=3959983108220574601229781598989597946848967625836272472458454910191096677525106913906859852052719338074425317104800115333958829426167425435497141781822559544203279421850396189302491881112927952280303613976097680473274582205210550418361899297) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_60 : count 10 622726+40 ≤ count 10 627092 :=
  chunk_sound (data:=3987747025393510608353362887579371029608687274950581905423431065474723473335833875841642323980734668273827083646277138411319342952120095917262716529055684530033272100042935561981425140314952738223693924274081205729784538934547087576150933638) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_61 : count 10 627092+40 ≤ count 10 655433 :=
  chunk_sound (data:=4167970851634104664126050266985177437325753302221697086850317997912351068488802453198746092940977837886966243672689984326496000357858007017317540079310232024325342969252107108608324163958007164932972175792740215809629223088537974001955869081) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_62 : count 10 655433+40 ≤ count 10 657425 :=
  chunk_sound (data:=4180638218965410234703360977427078668105586974366365767754461603155464324351533338914132539928478727371956100938169857198565313220453875155928001751228095699619721342429297152165779110182071857405059578289023317713978404447492498956042764368) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_63 : count 10 657425+40 ≤ count 10 659722 :=
  chunk_sound (data:=4195245118027584803286577316534312898827864576975512938643306768046614618997190819135118525679812932145341922864349988552264114623090767510062171544175174944395740282388219806321687578198056975517566258602254364662178903547431687457914619925) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_64 : count 10 659722+40 ≤ count 10 663638 :=
  chunk_sound (data:=4220147432645951624492681514696027188315808919559109775622264119013603916474407486178130076228086980105222091055873733902676864635150797059284397515656615278940142373316641072889473272284874708345147306055527496173662394320758630029561827595) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_65 : count 10 663638+40 ≤ count 10 671780 :=
  chunk_sound (data:=4271923389068857520811081328404907059987301093639288738114525449719497529857679996892830975457897615009810928150024807141459215927007772379001585094000735113028718950086168367190833210053610726801209189983011141692159408433147709267208970497) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_66 : count 10 671780+40 ≤ count 10 672805 :=
  chunk_sound (data:=4278441483040996748195603858120943850741007963844288161342259742882740491197424480782717263386713975554612151252788168051331554016929802332479898561778321080704361096755548019331568619311643432448282641163312711087716112847663764049557602341) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_67 : count 10 672805+40 ≤ count 10 675948 :=
  chunk_sound (data:=4298428201939890415470683370484263602999673700973640289543668359409054360907841411236348763667359360517044548789070115425329478449922684554171352786441335989760014374692763714356098072626010216219435672607819506642243941785821981898829349988) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_68 : count 10 675948+40 ≤ count 10 680260 :=
  chunk_sound (data:=4325848727945681862894733522839932607204458753858071341832480274437938266062065273730219075812379369064247928345054211439243284141263746035588934734802005202017339517473334177265335441932982677440441541828574098211257031182716199728427192579) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_69 : count 10 680260+40 ≤ count 10 688455 :=
  chunk_sound (data:=4377961717913500659529541994827699140888903911829808154185431121950982157129269936252073546159546962571789475620591985500942641400975179535261339002701332450766818259624169373042269473259132274494633998840129603588641835051829112318790885729) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_70 : count 10 688455+40 ≤ count 10 692500 :=
  chunk_sound (data:=4403684358967163321620705582649095954259416996773264338472725015344618015125952088567683582653061730502342881769214122018515010301700229444261763367957609310636156231570692456788759632677054384078613779213112562517574097692168531829014036808) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_71 : count 10 692500+40 ≤ count 10 696661 :=
  chunk_sound (data:=4430144658033389165585436368314066102211932225013150831820329139467070611284895364273976798589769305067587178382261095518725006489556540144335109690743061849127889328237006001660098674931915500464000591445411548681837013924912038749304164633) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_72 : count 10 696661+40 ≤ count 10 706830 :=
  chunk_sound (data:=4494810551036022144471149482557542195954520802550618309555390232301838750182161764517310140728407791470457400957053558253218008445871523823092793745979988057849492325347207452139003364446688548941606879662668581968033983529664343726739857749) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_73 : count 10 706830+40 ≤ count 10 721198 :=
  chunk_sound (data:=4586178389665301128296887337231605273828088290394934616232481334428627229307628201218128860557731332640466733724268229192271976429542299582134875104133898613631071422298035239312621200223332843058622504669372289357018273294169327989713193289) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_74 : count 10 721198+40 ≤ count 10 729141 :=
  chunk_sound (data:=4636688881174259076485575687068210019920835594783686847332653145505363638002491884609999502231724035167710407527189755472860444672230269338571517587414488813193128327281272633412054869279694677016458309546213054812235376516718699372664783153) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_75 : count 10 729141+40 ≤ count 10 739342 :=
  chunk_sound (data:=4701558266022347842180675614054303555993322740044264931999002639122928104003830574929107454020087738878575171165910199966332051338021920864722927890535254572154266587700295175600893372393182008671620938507040538317659584997264054280385142837) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_76 : count 10 739342+40 ≤ count 10 786436 :=
  chunk_sound (data:=5001034486671346528099586934055927035215185024264065275688090072049545894931331592176909810478001538025612827364879094141084542185618936872087380077476767403230283319253342891796489593669933265667033016110278155939545220831470114481645504545) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_77 : count 10 786436+40 ≤ count 10 786625 :=
  chunk_sound (data:=5002236545006062730145713621638490406305054869943029612024959304393382953628984854021039871677568270167468230579329705198975316526083348184880476903589470343013365869263487613307193377125496765746251271941076769774163063190152218944326074375) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_78 : count 10 786625+40 ≤ count 10 790572 :=
  chunk_sound (data:=5027335992373975165070977991038715015583106425999829781937804210512296952254525959641945834157682054952781595107568346663938984553457579501750913410339946778254576524699049503002275156819875667682067672756576711926528234028135993616435511489) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_79 : count 10 790572+40 ≤ count 10 794757 :=
  chunk_sound (data:=5053948910281843500329613254372842402831561849870588929190503352672420131316426417312267509240460048361391021602716606102294741249836496351067630991205071846158018961706194922658123133510929047792091606712076135527252890492797567350226030640) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_80 : count 10 794757+40 ≤ count 10 802922 :=
  chunk_sound (data:=5105871126474737739518624993959174894760549901648386127239113790533576109197040890679362124312123519003437571769815540215215900421672547060575476562376340910690744857664710049806329464954823623389390756446496232170285168455144813451517108357) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_81 : count 10 802922+40 ≤ count 10 807020 :=
  chunk_sound (data:=5131930800939893523891344109023153717667063027271321155861726959010942178194267902391772842266809001217635132773806660628619384313797383363675491586280765508308909067602073558669950288324472316331355731503240300928095187416796868301949780076) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_82 : count 10 807020+40 ≤ count 10 819345 :=
  chunk_sound (data:=5210306957024262201256275058797225402758005366995113346598961346037434046113238845300373093406179106103853758730465908019753127466054006243820799243510283716603420520286203718509041065936655491344054198537696545956645800228280919521410961569) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_83 : count 10 819345+40 ≤ count 10 825562 :=
  chunk_sound (data:=5249841607058130565346314665434000498633226653057950433820455783218722972720521503595790715791295080554472583081740118618367551556883056775937335039020865803418737010066723727594869162080970890892646389300172651679231466290923910226850381969) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_84 : count 10 825562+40 ≤ count 10 851996 :=
  chunk_sound (data:=5417938589732497129576200283844740799526672552839014855251544939131138363543563928593874451680675588798684903712880779748107794876998546569297529962634651758768061548758795695025201398724841527002430035383081347508960089226864563924345069571) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_85 : count 10 851996+40 ≤ count 10 856074 :=
  chunk_sound (data:=5443871070423248117374694253285497756529022378317751532564071264413364710300721709211538425988033439087986058402072918040908697927968565484122850846741599740841613167087253914840611633466019079189289476443669241573267068287804252442242908289) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_86 : count 10 856074+40 ≤ count 10 862354 :=
  chunk_sound (data:=5483806356398857095842623338003284733746573197982091884563262368058339024201788889587636155300327021957163245977012476994010686337672294632658390274586073979487845570780361000984666762978221874985461038175031821116966055819040270582988738571) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_87 : count 10 862354+40 ≤ count 10 874658 :=
  chunk_sound (data:=5562048970905050899847308201490740639557012180954002550552792546095249237449614244698791275007929512303094052945925339738483802888990185329845821036214365762440477049709439371154432520297575618635796644116362780542602381662766763007478147221) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_88 : count 10 874658+40 ≤ count 10 893075 :=
  chunk_sound (data:=5679164887226363185237280226781154840831392123741938250855827704440266085130836416499348948721077651925440752644956929544344437511931869100273727361041918462388616757214723211427860892777519520011175279157860380440555427532958356299443951785) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_89 : count 10 893075+40 ≤ count 10 950280 :=
  chunk_sound (data:=6042938232656478325522506937873065484644781956421361418865024805227644933315694607965966664885186809275789017467588069230077641630911660467978357656958894875658835030312395395110192081263261597959892039560968202292268895748694256672642539668) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_10_90 : count 10 950280+1 ≤ count 10 983056 :=
  chunk_sound (data:=983055) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_10 : 3601 ≤ h 11 :=
  final_bound (t:=10) (hi:=983056) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_10_0 check_10_1) (append_bounds check_10_2 check_10_3)) (append_bounds (append_bounds check_10_4 check_10_5) (append_bounds check_10_6 check_10_7))) (append_bounds (append_bounds (append_bounds check_10_8 check_10_9) (append_bounds check_10_10 check_10_11)) (append_bounds (append_bounds check_10_12 check_10_13) (append_bounds check_10_14 check_10_15)))) (append_bounds (append_bounds (append_bounds (append_bounds check_10_16 check_10_17) (append_bounds check_10_18 check_10_19)) (append_bounds (append_bounds check_10_20 check_10_21) (append_bounds check_10_22 check_10_23))) (append_bounds (append_bounds (append_bounds check_10_24 check_10_25) (append_bounds check_10_26 check_10_27)) (append_bounds (append_bounds check_10_28 check_10_29) (append_bounds check_10_30 check_10_31))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_10_32 check_10_33) (append_bounds check_10_34 check_10_35)) (append_bounds (append_bounds check_10_36 check_10_37) (append_bounds check_10_38 check_10_39))) (append_bounds (append_bounds (append_bounds check_10_40 check_10_41) (append_bounds check_10_42 check_10_43)) (append_bounds (append_bounds check_10_44 check_10_45) (append_bounds check_10_46 check_10_47)))) (append_bounds (append_bounds (append_bounds (append_bounds check_10_48 check_10_49) (append_bounds check_10_50 check_10_51)) (append_bounds (append_bounds check_10_52 check_10_53) (append_bounds check_10_54 check_10_55))) (append_bounds (append_bounds (append_bounds check_10_56 check_10_57) (append_bounds check_10_58 check_10_59)) (append_bounds (append_bounds check_10_60 check_10_61) (append_bounds check_10_62 check_10_63)))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_10_64 check_10_65) (append_bounds check_10_66 check_10_67)) (append_bounds (append_bounds check_10_68 check_10_69) (append_bounds check_10_70 check_10_71))) (append_bounds (append_bounds (append_bounds check_10_72 check_10_73) (append_bounds check_10_74 check_10_75)) (append_bounds (append_bounds check_10_76 check_10_77) (append_bounds check_10_78 check_10_79)))) (append_bounds (append_bounds (append_bounds (append_bounds check_10_80 check_10_81) (append_bounds check_10_82 check_10_83)) (append_bounds (append_bounds check_10_84 check_10_85) (append_bounds check_10_86 check_10_87))) (append_bounds (append_bounds check_10_88 check_10_89) check_10_90))))


end CyclicEndpoints.Fold.Certificate

end

section

/-! Positive binary-mask certificates for the original coefficient table.
Each packed natural lists ascending identifiers, low-order digit first.
The Lean kernel checks every visited orbit using chunk_sound. -/

namespace CyclicEndpoints.Fold.Certificate


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_0 : count 11 0+40 ≤ count 11 2337 :=
  chunk_sound (data:=4489616243305057511123673702805685304463128714987715225137703757637488513467958810633555326690786825245967632175192073198869905188602095717450338813608208805803081564858281456686657803062049022963375912898851282020801785551475689648616199124444320145073164517376) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_1 : count 11 2337+40 ≤ count 11 3465 :=
  chunk_sound (data:=6657547376134613327835127821795986900487763071889058172791663554645909395132269678930048754619719348202616161442515889247784378185431936696974813052659741902592407291059514759044862937504189445148825831268138233975401387998176237801312162312358634355331008825640) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_2 : count 11 3465+40 ≤ count 11 8241 :=
  chunk_sound (data:=15836660069150884382245196231927510219949469667630592928656430228328791084522172809784447486820662941487247538629229462979997535641869758816300598210781154542834622205931764886131143644500311279397209912255768356239917021128779872137783787777711730821815259369480) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_3 : count 11 8241+40 ≤ count 11 8849 :=
  chunk_sound (data:=17005190304667097828525146260803546542695120328599713716623714756144929211866988615413729427248803550799265989328669382419463869056711733238285072779217538220133474924437901412441637479836813546932152378388113659604018257698594087012596975606050699980125012762673) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_4 : count 11 8849+40 ≤ count 11 11361 :=
  chunk_sound (data:=21833065316938846208476315872388107523685390039676654553073966096698721061103075851521310553462993270246971257413036273735962554575639034912423740787353322520341358915644610746411737564260692346214376215181430712758179827139743089921838260445175413082550123373201) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_5 : count 11 11361+40 ≤ count 11 16385 :=
  chunk_sound (data:=31488815313988977945342934854384020861433642765122360503300285425234329043447096361582548039786490422185405099704571991739120993643964456243616307681181666279255169942597474083299068227492365048294840794987157619223146206698642686109943222762011698929051140893824) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_6 : count 11 16385+40 ≤ count 11 24610 :=
  chunk_sound (data:=47296646561590154813681897265344521787317984115433486483231487254837959523169342882929963121868768878552879926463886607674380361852558295590077628570144637589959861648136413455032102596914215336263416521023068735224765201257471654426651939612312176209150355718176) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_7 : count 11 24610+40 ≤ count 11 32513 :=
  chunk_sound (data:=62485616832035585036536644587465912029045415939305893801927573516539835724431448218327506792894877401497509084699444190663375723861597913309808147429917798875089950838992513132652732829223033155589835013895031719950497172525314869283177816360773950801349594603584) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_8 : count 11 32513+40 ≤ count 11 33345 :=
  chunk_sound (data:=64084659384150494185777194112656422665522911974840294866434836819350353955576301966526190848000568113855310033622647392292464284621153084733709617932115398115096010247434444850860019169636963957324101037370406397804539850634409425654774064568383789068004764975105) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_9 : count 11 33345+40 ≤ count 11 35401 :=
  chunk_sound (data:=68036136699279613755860812125712160806098154578401929510457775240643488131290522848195369430864454681492625496300055419238839568536546479619749685632495759922017539031091018583311583683347038631910409776142320150400440156927530432959309025369424704538046850171457) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_10 : count 11 35401+40 ≤ count 11 37890 :=
  chunk_sound (data:=72819807473541595202088087963520634726574586511602704406016027682330255042872623983458450611881957663456174898251271647720775796793596931877960565385700690994350794997823381147303114137473181305929191691910649212613336642342269411470582878019537666684700749499136) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_11 : count 11 37890+40 ≤ count 11 44161 :=
  chunk_sound (data:=84872197332157727835181521988189066471923040384035836014107764633830305867793502435301491951645644467414324731982810985363381448228283549465116541642363137855869706655887707178294821898178654692239836441263072196452123786814518616473836895494842328926055028528133) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_12 : count 11 44161+40 ≤ count 11 50305 :=
  chunk_sound (data:=96680503390619052277923249318353477751246223311211885652173580134244931139670934474213391605654723541166219389306243907000066161766249302989550027817901577629894102152252554518188007535365422119362766435566708912816857172539435828724673508408615383321689444101504) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_13 : count 11 50305+40 ≤ count 11 67609 :=
  chunk_sound (data:=129937489601040984603730854945109679966335843160787597447596032216008159590773779494720572045112977066891266870826736931435040499448675729105876085030063345242323998466336397707177794579033471697061625749121994031478475899232585585702205124814830708359169610663170) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_14 : count 11 67609+40 ≤ count 11 73875 :=
  chunk_sound (data:=141980270192322373883439466242947741779561560589256217757653748634879216795927140698272049253955881379100326301638759258830437628034541147680471946129674324232744480388211667245998382847470782296276458659783936307774567814975933875593059506146750853222942296311940) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_15 : count 11 73875+40 ≤ count 11 78474 :=
  chunk_sound (data:=150819202137993513954346299902257010743101727316874358882692799276104783738770323308473966036790170122680689889084930929746608249323424317450050447141456768986507078794303236147254813096450714471927414561774641036454524310036206601478874663133203752547455003074816) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_16 : count 11 78474+40 ≤ count 11 98821 :=
  chunk_sound (data:=189924605299837472690093332502642172019469630394582482417731045715006346951898681516106918333145204829706554187390701969445073292110017684459772820248601900767719782635827449879035630317184046428280268593490508281601048144424603667220657689572686017352330572280464) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_17 : count 11 98821+40 ≤ count 11 110594 :=
  chunk_sound (data:=212551425220418109654345085786594932376277948669677685075137940376877119136201972102393488246458066894161594211278690933514918975923665957990406290272945831003170371210417345115835336091793958410168608606369010591618395943325555627705114060820415095352662910140933) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_18 : count 11 110594+40 ≤ count 11 131369 :=
  chunk_sound (data:=252479412708319509850542271923111061383012000359397555149414289696871962759509003954243045906887406691385356360293539562276705872296617554821410002169272238781578806041705419987673364330541196271668284095374619653034084387298622713090190980738233534730488623771657) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_19 : count 11 131369+40 ≤ count 11 133169 :=
  chunk_sound (data:=255938877276836003926716090053311046451420842200967666212055421187138402694366097949788635784767002147228984712596937987056239147912670586381645311328424641671697556454188686583685125641041941970921152891950412262248547515638616877515234613865103116982486351086081) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_20 : count 11 133169+40 ≤ count 11 135718 :=
  chunk_sound (data:=260837863519211105587990068811215162447076675806280477884885013566970764776846239005836063237581282013687823575652563924738698925347258016755692504637218621642276010403456527999404391018701901962480759423394940772136432123078796768022014193671286590212130220411140) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_21 : count 11 135718+40 ≤ count 11 140034 :=
  chunk_sound (data:=269132890812353369594285260586365332309266881314699791812686315610235756090514111044183388794951680812741087148084236718594398215845961771408558748838408611913427995519920013716524085370915613288529367863555293422497371390572356271670640324952650097166713234788912) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_22 : count 11 140034+40 ≤ count 11 147714 :=
  chunk_sound (data:=283893273018279068247706235358527198658020630244843703982743570806703382005629828493229176141361922276768498065022708959361851737700413727487691880715501510251296794447469615092377164686114552112074255458091307294480513395732411275002748408102711616221065060164384) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_23 : count 11 147714+40 ≤ count 11 151809 :=
  chunk_sound (data:=291763554844112105912743012744987137266129089880825789930508338436571237112595455092975085605294493163351085913152108358453570120368926838363592994928452321773980154929729987290858742132302192031929101140327358831336395145817205379264358152438793072452936415723793) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_24 : count 11 151809+40 ≤ count 11 164099 :=
  chunk_sound (data:=315384010315686975021147298379816513052913271517146613211641126072684484878259176139019478035837446312840688402592827180692842316229001866222589445090424976600284651008533864354444061276501074379365443051092300579685586260001456957535807344114539828749159610077457) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_25 : count 11 164099+40 ≤ count 11 168462 :=
  chunk_sound (data:=323769368070100564152336214142734114056305646686823297488125945363176704449347635743532300804978528818037109427100023672791022045486153376430196255385453622364365152762440910089585662544609185797141180724941829772519295228310503693851597600501677016164035442409732) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_26 : count 11 168462+40 ≤ count 11 180262 :=
  chunk_sound (data:=346448080314954820031226097573287126669802024103025825446676705252081319990106913992594070227097543816333007127553106781217041668211821915340011970548939903944893274071536907071412451141475989143054281558158277312259226869552538907543271515900500864862303109157409) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_27 : count 11 180262+40 ≤ count 11 197650 :=
  chunk_sound (data:=379866508153058469119032347834214750142733565096725028779334089562720368256233117190519896276401506921105229066239448098812984525691358945213644281703715929155365971404449876890762478854251853320313893618543469898561880211642688657408317738648919902618170849149441) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_28 : count 11 197650+40 ≤ count 11 210449 :=
  chunk_sound (data:=404465223008140474969128733716425602490086125562481552755482635733822468342680071837492606169895169135423565472465278656847360064749427394244035121610599747219972052205906068889973748168615210270821364328010204233716733557318931808692757469232103593715113098675220) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_29 : count 11 210449+40 ≤ count 11 238602 :=
  chunk_sound (data:=458573169311942475236354107919244333327730270846465304345818789773589650065886802661393801852465606085414041527248657209151213054017452698311260813660508022383847829352918917606502170599010486640379738350060001361681731080225218198285954513344213732220477771038721) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_30 : count 11 238602+40 ≤ count 11 268881 :=
  chunk_sound (data:=516767130961432743216530334982387620114807252912865084827925486951604133278805561660986366914488776665449214264963900366698017231232783786581699511275977879575037822565500601023685284550336955045493152385313688059861014152601621679194985185375906033120421209154571) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_31 : count 11 268881+40 ≤ count 11 271459 :=
  chunk_sound (data:=521721853235565062883041037286289068869017067616817223054492802831002756783710836607171048807090502406111903340347175137221757201425543079364037175528212666444339734592925891849988859007734352707052791493502069349660844041513241894226380275621010953858294353238624) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_32 : count 11 271459+40 ≤ count 11 287234 :=
  chunk_sound (data:=552040216221561995476471572800179095476248666336707802411848058771654166236774519750701712631881690002098386354508350497326872272224213913680613432343756233450598366560852382100375953795279554874390307378005272738830201252288951665994194131831723444829021901432928) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_33 : count 11 287234+40 ≤ count 11 295489 :=
  chunk_sound (data:=567905705364284984680713050810752088024922088301982949507825875321839342057202172460279897787816416321830507590406118000030288887978241414736560427293034866601984493259478191725510316937847512739375536146945311380463011529201732820685337964817054185047406865048128) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_34 : count 11 295489+40 ≤ count 11 299590 :=
  chunk_sound (data:=575787518837692453629970259139190070138359765439378948878131784739337920593694097876013402546503008561174565983521206169522401055162169582897820274391558161205361698024075134072940712625697909173720042224517446237179413130445392144321348866928307577109908921025089) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_35 : count 11 299590+40 ≤ count 11 311333 :=
  chunk_sound (data:=598356681371320328386700073635674048054375091131510104296288079603332992410855779815078745053435521888241753231223926573851231786618998063576955320739191326972109264029302481673438020350675259335992711484438940613523229076699950544585184538380798617360194318144072) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_36 : count 11 311333+40 ≤ count 11 336396 :=
  chunk_sound (data:=646525881791059469478218190962215847427441211295564064542110950912426121659283732599733260264408459204135933743742891615551344861365515273625343737130510195762766148976783535637384632239419538333705534169416973122414544439049675541464869128460923127442131390873637) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_37 : count 11 336396+40 ≤ count 11 393221 :=
  chunk_sound (data:=755739256642003078629617853138293118893348093763752992346308255296278062205533438419249778481653654813175562357750945282035068038735727994473398977871101988266149002521750666822843875192182727427658510017486638952443925557589775234046893508543780674425071568495616) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_38 : count 11 393221+40 ≤ count 11 397361 :=
  chunk_sound (data:=763696025170302674033650118697546869200390002735495554273944481413174512105819415089698509080405412255156383586364187620924517473164678893248052284747850090039101428520070062338129525239168386590449638455551775561230264166775641062588501076933839143741136054910981) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_39 : count 11 397361+40 ≤ count 11 409654 :=
  chunk_sound (data:=787322246328197998945100973319442795355231013817730077187651076073057068754862752405615813008260722948668986265766905020436381408391790120280330400972002182991288692196206572358793753249890318299103927661580014186889357257956568314461244338128508925638913774981173) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_40 : count 11 409654+40 ≤ count 11 430118 :=
  chunk_sound (data:=826652514746362843348009745049948282785379334502004546177375647805381234264998469152677275098302481607424122125913973238695612897606415422240021909072418657555182508692799019891933017240453573613428679466532183391949090529423839880205756421231641476554325565522433) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_41 : count 11 430118+40 ≤ count 11 479250 :=
  chunk_sound (data:=921080520495745505075060290674706229476087404305454777248461780843050004690118242217099280450641349884316515292481805375182057839930266194478923692604384002719828295289718581866634112132550096100101047119085442952568338356264624620387874810560468363322866297901097) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_42 : count 11 479250+40 ≤ count 11 524481 :=
  chunk_sound (data:=1008011101474635314198093035781458065998017333132040071182836432966576938669646028829164457883710053117939530406560892536996830035952977316134928148939876841795055896723324666624902771350931235647308150577655993290088392295458712255373898581213800586759951744454677) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_43 : count 11 524481+40 ≤ count 11 527457 :=
  chunk_sound (data:=1013730749577140404008539859538308599256314517443964305503987822559746766279439177075108311944151171168570154326196119348430875400704554928108751302020968239582665955741078889373345292953786730565698217363343215057905417931428233871855918750146355233863369031680193) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_44 : count 11 527457+40 ≤ count 11 531681 :=
  chunk_sound (data:=1021848959775736417112761246871963330673889064241863573413097681771802391694776314073303152738494632372153522488330651310983651129387654803996928815414838955889939417682679130538843381662678146774297627323255937133606785691955265914178740024557278212869212577729672) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_45 : count 11 531681+40 ≤ count 11 536641 :=
  chunk_sound (data:=1031381706628518995184244715887633054653622469451692002986183742372470836973310384429830846822998244323845034186778023731009849087959315835279338830455283828112383179559445838961082761292956328577768199965891620127160509497007248726725585909323824604287636056055811) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_46 : count 11 536641+40 ≤ count 11 541761 :=
  chunk_sound (data:=1041221961428345458606873225023912829739311582908928622943402041236918933042330136054659869945518121769165962200203330861168019404078793708495439805493059448910606498759687245980177696237942271597577873925799798241391477200659904452736266442252131246458440277045328) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_47 : count 11 541761+40 ≤ count 11 550081 :=
  chunk_sound (data:=1057212375471476505669291419256305964988334334729428504843155105888029190091395438974465368524095764938929230314469265390397122873717588321318389499869253675764220283598964964567333329218319574481524753982978649765537743020741671374008287570918710184735012827972673) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_48 : count 11 550081+40 ≤ count 11 560257 :=
  chunk_sound (data:=1076769881469555725938147599758641150330136199900054739481468903597985197571361968173938384580839829720284304544907095609015938749783919138378420324323556469054256057044201960337648915329480984017846019234702977795910634855616029755322135521983458795340782725784770) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_49 : count 11 560257+40 ≤ count 11 569409 :=
  chunk_sound (data:=1094359337373801973301477847397063259215227209288768645108247085842907550623706030017579970442216984464912880108719993715929236982314434604636957097917190884309144700562737425309485543303794841315595891684742618715023943314513695539453557347502021261534532133751944) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_50 : count 11 569409+40 ≤ count 11 589974 :=
  chunk_sound (data:=1133883720204828439485263041023377136959163521700016150065370916442955604089745683705639571553989724983782810487454870608252612659890499735868833115369162567699353547782980576397517747896889387924204018234501715234993770172391980720188091417239842321510308386484385) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_51 : count 11 589974+40 ≤ count 11 594058 :=
  chunk_sound (data:=1141732860949417372991372143432336511263605073703844150256580076571209717040177756210009983811345786651056457586468945915705637634264889096756143942099418943541286319130886491012498033125442224525827183842542663630225065574270624143395334885196076590072092194046104) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_52 : count 11 594058+40 ≤ count 11 599180 :=
  chunk_sound (data:=1151576959603817087688161209994499817210457612577390913343162241038712276145127995848227308536304997919685975913922874405104217448736151464200582339580685224227619477808470239931880719601995853128549164280032873323409220021610436925997311211379890629786210755219597) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_53 : count 11 599180+40 ≤ count 11 607318 :=
  chunk_sound (data:=1167217583353210639919619300273760153783478984223772790498692160773055110438429536921847854784703158855250308131532298495038939419334412447725283190287446560431328507123684022596661660210548299529158121502625146816853150095415409138495916884343269334677600495805584) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_54 : count 11 607318+40 ≤ count 11 627846 :=
  chunk_sound (data:=1206670854932597294016402354606851380136129671391066355779752718971147737176459946938426970185889926504214878927508285160054721239928408311362329677249476957433886460686079720159954246037124603184720160035638025913526529737187711217499115124516435425759209932279809) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_55 : count 11 627846+40 ≤ count 11 655533 :=
  chunk_sound (data:=1259883185964105067981763525623761407361036966076194468550503130692876960073454322936540073428361707716031812854190754159167734511171315929615953667264043523692607549844989576442016938067677964705228548759108878296436660461985531768840292624043203338647051646378185) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_56 : count 11 655533+40 ≤ count 11 660502 :=
  chunk_sound (data:=1269433230127413204585811540251906904895000593430335530457150090454696201727643992238078504944682940173041380755201752804732681948044783508282478064071163585145360052604552216573216639654295160239862479242904178274804097473066921249535742300865688196271906073739437) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_57 : count 11 660502+40 ≤ count 11 671893 :=
  chunk_sound (data:=1291325875142811261206566854575119004193530198134233862589676388073086678842842841705143193680521099527858730454265479612139423375857806836027988383348753147224551150190433922009083700059695320891656604948513091753439030389711067575200694380263959083279485944602633) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_58 : count 11 671893+40 ≤ count 11 688170 :=
  chunk_sound (data:=1322609044564990093217866198774204960171437118622846447710176367133480691481074502852993621949407464652575112102868780503391782067681691413546226946990721396385846099611656903530602143169264474193753367820459414396201460012326745753386647426131425554251182569570453) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_59 : count 11 688170+40 ≤ count 11 696324 :=
  chunk_sound (data:=1338280417704819138834726302126241995639413605768227620584570577016161522319683533533919389217920553031061717711014031136463347452195483648305606378452747916294706902854064992016474508099532543277461957217232024049729567649066148799300030989143609541009835853250604) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_60 : count 11 696324+40 ≤ count 11 721028 :=
  chunk_sound (data:=1385759648539706970380485187897535515455497336780256031404768256763444777122999408646172291833323522728356460412069907531347044062588902010400951815246328364450073220005328588040274589675689443590700371134084350795425160118024121292303414437216528722716475450368009) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_61 : count 11 721028+40 ≤ count 11 753800 :=
  chunk_sound (data:=1448744963236710905862555229551650068150618829416365328225243989287793091396190866928410458746112484080186075305758877371241288407678424634793477665872657931276897914749745959442458022114846800609060626762331081649901820800163408724601048092650185488088034777432197) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_62 : count 11 753800+40 ≤ count 11 791558 :=
  chunk_sound (data:=1521313001882011769694465298610132574547461928915183436759633587593260883229608056339473805135785900362837717427927930798955412812639702555017776978685710438176543468363780174135844943902640981909852784202314322996914867431406991034222381277671596743328064860848129) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_63 : count 11 791558+40 ≤ count 11 806998 :=
  chunk_sound (data:=1550987520705904102451620471457597912952037378977239737566086196436410320776873159918275306052080469425427857308987870115211420610132135036728678374476738238439018839826571037486751795290304013220855943953430149767427617757189469818037087163504584518259222298498056) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_64 : count 11 806998+40 ≤ count 11 827492 :=
  chunk_sound (data:=1590375446869351963962296696913564318925199005464224948440473688341041151878727320488547485624593459498459949857018808448418319045736888509233203131876905137207898765837948067790081503966532511474230110945244639080491255368098725158653544259373081834741632368137233) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_65 : count 11 827492+40 ≤ count 11 852057 :=
  chunk_sound (data:=1637587528755425613552327101624605462728655650322299038344046373514786828300597887907854098477482817824347094945507159845585459746772506606881081967731105285407419478203944105185026921684427471052704210177913545176840082990325727541257227571861498974378316756983913) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_66 : count 11 852057+40 ≤ count 11 872518 :=
  chunk_sound (data:=1676912031400207711516312256662597275929237346842611372900923699271315471865404296184903981862647288008584771499278594684419586465719469390261612564995333286437851194474553518428443005359984681184495901486481097381703935389562359633350693298332692023552745361179649) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_67 : count 11 872518+40 ≤ count 11 1050721 :=
  chunk_sound (data:=2019404790535379262918760648012697099229654415478249233818338352204650853693280670621224442245665970659256895536892049996924354353316169794582384971310135273899940695712692303195751952734769216129057541511819406116100681712770921815647958320314243972574891295461457) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_68 : count 11 1050721+40 ≤ count 11 1057027 :=
  chunk_sound (data:=2031524448124648071332229190972567366782047682202703420819754939416319680951881631422869820633421644600298132351723646567025960947396441847338103530811494336215656905494713802866763042621488383757764786601414387393439855019304794357148338609757996313749191885064336) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_69 : count 11 1057027+40 ≤ count 11 1073539 :=
  chunk_sound (data:=2063259269838520305719913679866629002260017073095020411040862164037067007820220376582847425362578386408066488875578389718234390792074207548587667131052506846028788010250213363025261701214794231323693747685311508514028097099619757249017297079874677776565608507253024) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_70 : count 11 1073539+40 ≤ count 11 1083653 :=
  chunk_sound (data:=2082697616911192135190939923186615376665621166429906358731205253090138210356040730681617801032111566361705372396661585581632572826955711649093658172230647691786835639493535282397097065522056395052022431143608983784049177840868148342806943445819657019696056607205632) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_71 : count 11 1083653+40 ≤ count 11 1097764 :=
  chunk_sound (data:=2109817897332886716686353562283086289818909568109543640926092553006781516762029101931422186894179692815123198499383674101934194921861593752262376267764012254354086816163460415413227529594251148425214309365351354532687611341541670748615324318671616866418021895276928) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_72 : count 11 1097764+40 ≤ count 11 1132801 :=
  chunk_sound (data:=2177156374318295166710489477391378401082391158758660288598727080930728003370947940743222838079178023591879729885620860270233535680241557369468133581694459827401603819108578394667225528607388643499581437864812450908957690410937472266138238942035829361751063358652452) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_73 : count 11 1132801+40 ≤ count 11 1179818 :=
  chunk_sound (data:=2267519512113875276171662380883255808708075597832065748769203998123579329660674467261906112496211295092107930938910246726620086682815366470921718286556741601116756793324473927546192791591483691852849107557692112523163754579311128757038069230515064719737694253566212) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_74 : count 11 1179818+40 ≤ count 11 1183926 :=
  chunk_sound (data:=2275414779053774183442166902492112328995409770347573696638839072017957475635652248575320427697709571822404230262610549197828240393231381481012123470850079897841013012483427524577539435716098224649005970597614766145810237400047695152482431577471996477286372632297644) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_75 : count 11 1183926+40 ≤ count 11 1196166 :=
  chunk_sound (data:=2298939138196301155310169488509942648004574190578416634122522889340914673364616832982717790557362708999180649288580183009310027958450221351523556194223374574661481306682148763948116354620310723694263277122984634033308917793967878167530373502454775998090637063885056) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_76 : count 11 1196166+40 ≤ count 11 1212421 :=
  chunk_sound (data:=2330180025274076621627378667350532019072992786493828050242156647316174082273217977710476606825025777460480284212991131538821551238358063155729973882488047765865063044657573695611091947325718401119837159533611062765397371285406767534364065031640672848711031660363921) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_77 : count 11 1212421+40 ≤ count 11 1220780 :=
  chunk_sound (data:=2346245394395928234244690860886153004090926044011242114571069279014515251187078825665823929849202076454777236689532646501709081484112949844316337698278028489672537443019715090443180653174392913214875059335026621398129888349368340471055637169567300350381858200125445) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_78 : count 11 1220780+40 ≤ count 11 1253532 :=
  chunk_sound (data:=2409192274344948865301316918477058655738062211675769350137876538151770762603439188119934679776245887543669121297535525864763618366121399883514874254773190743630918968043484646872629377243244347999460668677545203928969666830085794489182236750546834993066021320040705) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_79 : count 11 1253532+40 ≤ count 11 1343493 :=
  chunk_sound (data:=2582090548254291602685825949637665634183030041860548121149649672099725878058616090663319131631174898654743133195954620497713630088543193215750080632021656289715966271426248468720014057074007008322237664635907052814721635705116599041738168784594625771238147189055753) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_80 : count 11 1343493+40 ≤ count 11 1443857 :=
  chunk_sound (data:=2774982604575519439127429736881900915343460265191234372080344924892306559851634294657942141411898933481320518510413807519521789863818015712418435610137419415444906275313838727917459391784325079482178766888857621708028796724599790765503120519864653018869521318182917) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_81 : count 11 1443857+40 ≤ count 11 1576998 :=
  chunk_sound (data:=3030869590827143012031114632817059914793437020536513806912273966426197557839612619621769573142223517868709899968306463310464343458557537377036136206242092703827211246154337592904915525661017787181339692011755878852797217978061910159236259212434852174986409923710981) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_82 : count 11 1576998+40 ≤ count 11 1605668 :=
  chunk_sound (data:=3085971173884773268449652112158353775270566950665498363559820340246066581289417353141305477325367881916749158646731334113615874294737058884938238999653758982927582011973768156860683020000736270336735896282779547749562010039459064597540793419263160295735546078564393) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_83 : count 11 1605668+40 ≤ count 11 1642569 :=
  chunk_sound (data:=3156892119689115070293385103641448333182404283410759685020740028499576248627362537999087618995678920225380637664060740706733386610364519953438510645620756602059931361662265838452463630308382583779876987477702080631726367866358689175148587212109933425162845135863845) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_84 : count 11 1642569+40 ≤ count 11 1708042 :=
  chunk_sound (data:=3282726298980041543549825250049485406870091914859106415968171785034493762701947204849563842115642263808403075675936674312477473958458001566994465504198076307977869695059855042223891897007469290853630917201778721663250497404700044933652175001972239425126051937325136) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_85 : count 11 1708042+40 ≤ count 11 2097173 :=
  chunk_sound (data:=4030606806192063744317809770864287225950927714755629129564066117888396446189082169817856395830990230981674512192814314041228579295074911962695668023765857008152507937788000944539826616433596458747474240819066363254961087306521469257125981266728067336212275632148493) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_86 : count 11 2097173+40 ≤ count 11 2097333 :=
  chunk_sound (data:=4030914314155145418922273612546786451349695790059366888543220596769399961067444471929665870041105606846983889448546921017505467473371637327921552517219816686316355556140783192421392198487099405907423273690681015600279307785523732189009317583470797279403453771153429) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_87 : count 11 2097333+40 ≤ count 11 2097701 :=
  chunk_sound (data:=4031621582468721134823387434989188400800769588905710826509262786230535599008243720532105273147629914708226664993632038608459364610952466683826878369794960215005465845760498569111023462965418696726899301352739324718049680276586920008793282070747247614001134000144566) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_88 : count 11 2097701+40 ≤ count 11 2099237 :=
  chunk_sound (data:=4034573658903949380463272032801086467972658871950466593156549222012626296935101962844183491161307835837800963414261672485998414649823869066682234119673625940560630928321768334111153430232548887927145395914495707835658362428078014350256426612179594309108523671224869) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_89 : count 11 2099237+40 ≤ count 11 2101302 :=
  chunk_sound (data:=4038542433551598757095638069260182594720588698953116956420630403008295350859949680177365339759359809665646723572688499121677671383132452355810926386263462696272399574788536893081192123854008505908213935169970724683855883257045292174706067818841019197686515345917996) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_90 : count 11 2101302+40 ≤ count 11 2101826 :=
  chunk_sound (data:=4039549522125983005154021088463615350169169258853691491220784657983454868312097212465210021013310620039871260810047984405601546682456453674149686968780050512579911886469069413094491500655762105968978863678161037268199195675079237527144554660882596504795607501639745) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_91 : count 11 2101826+40 ≤ count 11 2105474 :=
  chunk_sound (data:=4046560703665091482956267501569888478362470134441999870468584461316140654562449985497566548465339319050277243144470796958953763640978158180220590293111485368815632985800774167227821542054076173620543277246313936367593988912616509588573984868332952379718979855323717) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_92 : count 11 2105474+40 ≤ count 11 2107457 :=
  chunk_sound (data:=4050371879934778582200687308059072085222297406581177825405484090911751267648209531630518057564999221489907874263640754135974968485028008419029368661846511428655482872281607917902599887459901798834794371960453466161008150072303413025301615455283693938031393660477577) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_93 : count 11 2107457+40 ≤ count 11 2113589 :=
  chunk_sound (data:=4062157123157688145426248606926237661999561576895364819042006044366859006991103999287038376731810851593229754900818368181560110511161625798927279438814231916660722869176302916733007845684518454429805902338870795608009689716146700041633115049857983870173714615117920) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_94 : count 11 2113589+40 ≤ count 11 2114050 :=
  chunk_sound (data:=4063043130431465808385635391075472773698065035201371545851915204185438805895581905764155280872317870276020206683279541061265609053731249153753745134497596006773371465654748667261737002811624972089164070879053107638561505878919218871008152020523624549114488960335925) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_95 : count 11 2114050+40 ≤ count 11 2117670 :=
  chunk_sound (data:=4070000498122937452495730059759113812530643789071388619363825598072128829534447053890936632534415119242864650925408994237262514031508854422607550633034311770824166282121963763022641915509809795803587719994323246694433866810792749193211397682560435505076079337423363) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_96 : count 11 2117670+40 ≤ count 11 2121876 :=
  chunk_sound (data:=4078084113668406761288288730212701736348552051817623374167698144128029074413639301752268601801588139021452531641883940290278433454590310649244357765781489790785957803040626848297061633237757663448170853718354380495085424749503754170037417922449084429543916928258097) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_97 : count 11 2121876+40 ≤ count 11 2130113 :=
  chunk_sound (data:=4093915007975172248059419866329634735317829122415332629831625057776224298269023170445545098650072030360152326015649423002938258089525276952773496144585552597326712262202508206201312527461531689848651530068490982727275873667625863826442001950298457710188675171639475) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_98 : count 11 2130113+40 ≤ count 11 2130690 :=
  chunk_sound (data:=4095023958550261727077528764589584683921351824009787086943928403147050809941513774782333616140593319262359159839915561290157731570147401200980312721369761118616741059587963233091026330581819631548328644897310778581923912755573260620933311055769957651986648433459393) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_99 : count 11 2130690+40 ≤ count 11 2134566 :=
  chunk_sound (data:=4102473338981472656245135410492140596543533150017143119905305228769380375311215275497870746138549061769277270082138615924207466872624572636871652094831005743500733745702025838852242365555600648042503327385525361088237423864031762962945289645971749886750746403177224) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_100 : count 11 2134566+40 ≤ count 11 2142250 :=
  chunk_sound (data:=4117241408884631049382022244119809356737826638100930803402727635563313150163550694354936230151066083106788083186320430351285079022159244751928197947221057728442325249202151517212051907774101024674406208384121844165843488457609479567644072964583691462786399248355881) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_101 : count 11 2142250+40 ≤ count 11 2150406 :=
  chunk_sound (data:=4132916627281194045960363005844569948792131942857928048546651372023382850497957279483880573072440772673918531146995253946307496665037655631363605637394360363668254340771807356907141555232821171082124807588884287169294222384312631532919416232007402543464612515328064) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_102 : count 11 2150406+40 ≤ count 11 2162841 :=
  chunk_sound (data:=4156815761751794044764601621408116493317459118963802781688793405087011003125815601643181417308925711348971187604327512579469493630161828209114607906615791537429799764748661664585561486035185978086212515802036784639997309391334045999129978228712300523313825553895461) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_103 : count 11 2162841+40 ≤ count 11 2163217 :=
  chunk_sound (data:=4157538405460293376465467370437474703851525740554257175814642988088025772624896010086222943078855633151737571897711769745742500881760132044291856879130752011387165685526402189434026130896930786708531608736422819190926177434360340942066175998155842082810925548634305) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_104 : count 11 2163217+40 ≤ count 11 2166794 :=
  chunk_sound (data:=4164413130351068462147782103224965703982962483718459217934962489275899661043868530900334821446256793982201293225846123941012501675484815246479094445761470864945309217706744805384579546586151908080740958596674178711346491597045297507058017153433048809142574618051089) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_105 : count 11 2166794+40 ≤ count 11 2167622 :=
  chunk_sound (data:=4166004484059477841793696613520380198722035073849838700686481811470877193949362311418690810047783318194909245408070308238474758009312991508667768004168258884519200480159275648629280354345622024025642082564328545695400435374566261713815013987497354293962688952340493) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_106 : count 11 2167622+40 ≤ count 11 2171283 :=
  chunk_sound (data:=4173040650630630377774297361968020906879300131838584407152412936043941084516513521245467009228179487939447274134248979474950560601924143768229768652200150759518599274578790291553592905954781878794410053390377273631099472359540161836515193514239703564106856132580168) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_107 : count 11 2171283+40 ≤ count 11 2179091 :=
  chunk_sound (data:=4188047039206654835759509703453780540698784014136980349149373890648251074777045817936156808836993684156303229193126808840012354710603039439157261756109147469822931360353508905759063129598358539105460091049496666665340272760387519716370825765956649574028699278320147) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_108 : count 11 2179091+40 ≤ count 11 2179605 :=
  chunk_sound (data:=4189034908536124454043770269303889711351371984748390551349514933184084630888207565146092553747506165778107898221704776481717557935870256372525078859065146369344584485698835762641825842824001618170608853644369326848755057465251730883849531546632325461324413190357012) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_109 : count 11 2179605+40 ≤ count 11 2183553 :=
  chunk_sound (data:=4196622667495071007168721841044793101622440913821183804429434772488318561236472584693760718207459432019727258282435733074529240544444494244100967212018872799208197978713006562519313948229716695162050799860087443532898602596463226385619981611989312247317894019498517) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_110 : count 11 2183553+40 ≤ count 11 2195784 :=
  chunk_sound (data:=4220129729305994180228210865191439616016968129831143083027002598196692470146428463727664605448139802856782640800061635484893298369209438871056744184532086128326826086282584752621491348954560782780710981707259589152620343536743726146463266164121985483461641950548485) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_111 : count 11 2195784+40 ≤ count 11 2204490 :=
  chunk_sound (data:=4236862006232431139737322393308147935130786994080182546328223376783577625438143966722432278195907507776764136290793129470031989475999565803565939363663674485020878709405292526938269676525868495373363306949495720328819199427752603459644251834824613613477490377982281) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_112 : count 11 2204490+40 ≤ count 11 2228365 :=
  chunk_sound (data:=4282747960146079683416765947658732526245147364833847719486616136955813931120517383677905763599520936308698868289540466134623596322549242720173343432482564857202486112092169018459841790447732152839141230026281111601123264416081875864709992434742913373035294091223883) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_113 : count 11 2228365+40 ≤ count 11 2228881 :=
  chunk_sound (data:=4283739673325082093649696851520073134819027542209780390708414894073741251172223124629359155986522078753846765615039162324049598189176351145421960033249907571618079868758513707694717788408333939247502003983047375868680271414475025886090602404962530829233797736824974) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_114 : count 11 2228881+40 ≤ count 11 2232454 :=
  chunk_sound (data:=4290606710514500603622598468796328417840721552489502975242607791222681899701165769077799849561217689688025198281071410744616273554040918243142114124667674100112847708420830734157965357617953513398197491968451974063168144371752376385558185530435308964578484866384529) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_115 : count 11 2232454+40 ≤ count 11 2236458 :=
  chunk_sound (data:=4298302097277319607112795352406816851276054637955670708855009939287520108312192209014780998708550036125262653553494295499961654265275765147373058817432860929020557394229823019693960318644391230837116580305113188673470182715006960767787318783021203117558970502484105) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_116 : count 11 2236458+40 ≤ count 11 2241162 :=
  chunk_sound (data:=4307342831378449085397738739102766902032955642378974399431776431570804218764172814492950701227712718032686341336629306278290612292732519553530681394281354040047423974414087008104534286711254473754610282486446246503285712103707275817301684378058763923046183102193707) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_117 : count 11 2241162+40 ≤ count 11 2244886 :=
  chunk_sound (data:=4314500079211717502349601632078856974522103015714262671823103236676685570711512225483619644682478047449375455820505235145779973455859844845589675650618006903805839978954604411847699915174433825209477962647534915603027563856428127341527722744231462463171380847456912) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_118 : count 11 2244886+40 ≤ count 11 2248993 :=
  chunk_sound (data:=4322393424222726010771393347543736395261574887618330237723122163570274415669998272035298225934945896715144346254870287162717486542855081437413969963259935665496748661158047304222914844254321397713716984363749215445215496346829967655939774823926113690922882984722720) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_119 : count 11 2248993+40 ≤ count 11 2261165 :=
  chunk_sound (data:=4345787092482970904830114060420670997809053907854079716521698185058175990439184498196035256246245700510584197190847174814159428461971735438585059567839713652908850034771785337958825952125061129638134352562347524526858869033685635435884463642098421178032075229516305) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_120 : count 11 2261165+40 ≤ count 11 2265262 :=
  chunk_sound (data:=4353661218250439450756621788953022477977491650480294583377035997072270532639158597154968794186962623910162688026121614695291877614935599360743393834631133686325189810151375467971365961072329291471941130561893500450810320342707241255052449019503944783228095997051053) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_121 : count 11 2265262+40 ≤ count 11 2277382 :=
  chunk_sound (data:=4376954946420540610263460021825715472283629869147827382991785138879790308349222889169112572049414360042928007421291014541916326585759946689602134778725270347329943890710956794214162241397665592612538268196118113805630054238928642428660220422456249859928723193762048) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_122 : count 11 2277382+40 ≤ count 11 2293898 :=
  chunk_sound (data:=4408697455861430001176479624100526917075059407309260358414661989016462040431027082512209019976827939121595066166894046927371014679955927921671034810768993666591396873588569407474798509356067554347517808859018883847139201857076740467991792139180346422419170437283873) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_123 : count 11 2293898+40 ≤ count 11 2298518 :=
  chunk_sound (data:=4417576748281265733253092155461381382037308118018505792195531624812937917615917346791262573031194456088814641701209415147197927697381020187446311957183851339094312781610779650890663485133870648116424185362717483462969931847578224012174344100336848951036426515054731) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_124 : count 11 2298518+40 ≤ count 11 2314902 :=
  chunk_sound (data:=4449065563654365388784396233446970311902561016360904127677129580300932830226009946052878760316510541553068612644242341968583220907897333197652581771821842566987341058745922500500044048979717722081908221748846758587115798980816855523566654539042364252433770751402003) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_125 : count 11 2314902+40 ≤ count 11 2359561 :=
  chunk_sound (data:=4534896801797786541319199615984458646606687475036901063640600541080189215213746587295360389897085058588110662879658172884462576635329014982238996895880485706780296636545247124755948603749743014920224404738557586137582186959313349143200590105183320833822438465953811) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_126 : count 11 2359561+40 ≤ count 11 2359878 :=
  chunk_sound (data:=4535506051949192478012075636891829838875081385885811999149982588510384854501245134746643383230882538268250042342585446845111162515868209068030446645887528743792366451238871505692439227768242499835948618211467063057672520891804406234512885967747480415609453694681354) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_127 : count 11 2359878+40 ≤ count 11 2362149 :=
  chunk_sound (data:=4539870743090471523831992790870433793382620699405664164364390223769596972320932251079403337056121239276665729627825916496364700882941975228781518408819755493653878721504692187181512291882024244408445623674429940890360614829574226549295021717344605777343167926108744) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_128 : count 11 2362149+40 ≤ count 11 2363985 :=
  chunk_sound (data:=4543399396960200986543116048731572320189002395917629299060845492534649903656698886486079910554915618841441768481147116575774266740811315646862133817051939864217255721407850373377531449327976246194463890876063398452053445026672713846416280385554296083180067525757748) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_129 : count 11 2363985+40 ≤ count 11 2367818 :=
  chunk_sound (data:=4550766134592090170736648220608044468380704763136394301814915800901174461789161014429188988004499556251114647619273837928682692368134370754694509438225623302029816077069870431939127442019200875136986639540011979209564482068000508569941621705271510769175970086916693) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_130 : count 11 2367818+40 ≤ count 11 2371882 :=
  chunk_sound (data:=4558576836841809408201991872975066882812739234499281103898389936578634283253926772671688802474695755664854433562857885169269010456214997151814762951634672335764409125649407696817362992457947691551467693893811642783648914519538294566576374133512383583881940743496011) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_131 : count 11 2371882+40 ≤ count 11 2375955 :=
  chunk_sound (data:=4566404836418550216571430821702594213851682625934524202388684983973429087137091803998383088273932508304057735464944021485099642833780022328997310155770515980055404220081940088569243866502899134528162914689820886063791579909330979986747942976398053591189716887417136) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_132 : count 11 2375955+40 ≤ count 11 2376514 :=
  chunk_sound (data:=4567479192362965899925069870511368484220229202192119845069037151895898465839431732836850822787505771009977683037548366593109012352813388691977903256240241877867976506824572069118114397787349006957686937986743559824078306475420208606138036879180795260250656988217620) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_133 : count 11 2376514+40 ≤ count 11 2384212 :=
  chunk_sound (data:=4582274169192233831780865001487504204338842223864153009265297837595006787928281111378040809834399434278851689621432536550570718892473642848410409556153180025371395535153572120548918620683734471614685438905238622194663033122818722641624838971876975226756584008074065) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_134 : count 11 2384212+40 ≤ count 11 2392426 :=
  chunk_sound (data:=4598060859244951762801951848269596554014990692637008115464987692124047828840978166858674585910687854165679686510486220695710077872817132846214003880032580255692940560988287904466716983593274042794518130603079485003987448567405758488639657857640624170886160944751123) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_135 : count 11 2392426+40 ≤ count 11 2394469 :=
  chunk_sound (data:=4601987351514748368187028676461191924163685810844486582547380917611210648946418637813098418037122194856738905864035886026377004194521576766785638372197046813408685596149820774286672441437179012723182997262160630232425550814263989930885979462825223150807640806031724) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_136 : count 11 2394469+40 ≤ count 11 2400330 :=
  chunk_sound (data:=4613251751091456253755620155590919847913589672773459686810371164378895706018458006590476153125791099248749950352037451027968081859249331800264223981174124406498450867312245244515586985825080207675846309981633527077801034071704417835724659783963925842535861142719076) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_137 : count 11 2400330+40 ≤ count 11 2404458 :=
  chunk_sound (data:=4621185458031944240274884437358632386788612003164515441668398865097088588418229753854678426979426241500071973451266326377626262284133111361159954969723034033543095609016861201530595250566166677577647936393232008189604530781165122359743435458652819811505339696980043) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_138 : count 11 2404458+40 ≤ count 11 2409254 :=
  chunk_sound (data:=4630403009214789775466072881178585806505766081369895184318371656833723320173989096083774060369794511211062585400251978062554918353310316165845395900438773586015849127325345673744420568981714703832244414487982242636003361017597046628809411815825059687909046119346441) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_139 : count 11 2409254+40 ≤ count 11 2425110 :=
  chunk_sound (data:=4660877048310773871670252034738150248747571229909057984908887075282219162918246761970285385559305459983885719559454436327936925395962522266007625353187949361528422260125923378140590749247469667184806859161775036035093580262969270029432307728166440486151818100130627) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_140 : count 11 2425110+40 ≤ count 11 2425667 :=
  chunk_sound (data:=4661947560405656759907006857626346146926273829227130482584040907306170139778983290196528848106479711687366471724250117005818897949055784528660337415859921640002594373581532407170259189417549942788440734832388043561361572506710172192585011667287353533983754304160024) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_141 : count 11 2425667+40 ≤ count 11 2429513 :=
  chunk_sound (data:=4669339283056301547037007571452962646495338203975194972046452462198961098980601856275926087869325947022991974899081222944877611825556667886899565379820210324942167429094534837289928712036076000065251497139983445307614445588149357064818835385183002848498135473652548) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_142 : count 11 2429513+40 ≤ count 11 2433802 :=
  chunk_sound (data:=4677582418378001772451101016789098718372630822575792435304172573382009495292447357251831412549399304052442120692874081748743433195192783067633185008729184633917343304367995894468666350154168511607255061533992869885546829039179623105890708849879959035699407612088912) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_143 : count 11 2433802+40 ≤ count 11 2441493 :=
  chunk_sound (data:=4692363941758190740871592511135544764188798145132406081180342722589633101109609602961516732960314012681034083601213132667682703066827909777543512230627861253809284926930430555544645513196757736623220884673724189173836086718654616504636642171871075007348924951634699) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_144 : count 11 2441493+40 ≤ count 11 2445634 :=
  chunk_sound (data:=4700322632196593610438826285582137599840134594676375663643760810797231442449735764963924206152612426950168457169813378332800582374376533592408946423199825202110373046501104725682736861034719253848237339046255664697903267605435015376954747043237151817320267558240533) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_145 : count 11 2445634+40 ≤ count 11 2458184 :=
  chunk_sound (data:=4724442788005706157917405844001828561091709924103210689307274233194493333013820443829424868271770891902243455693226874070831851150500526936039706054372125242874526090551212709210135415015621863007189869875140594333010021168086300458808649190721702180349197181866309) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_146 : count 11 2458184+40 ≤ count 11 2470218 :=
  chunk_sound (data:=4747571230644522543257695102795352090009259431580658479293734107004910137657715338242509850910301585822588407029382623153548667193530843906434509538538141187315492247078617305934583746207194288555068375647274927548886889094037950289199130460055365498446602226205257) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_147 : count 11 2470218+40 ≤ count 11 2491174 :=
  chunk_sound (data:=4787847086077997215897529399403469044892586393070805230415582526344742688595145593388507971636297370702008832355548324586481990947074675034298037915305740874162178901460820110259371945610602357519761453023983324059811637644318729704383950594881937902151488250425929) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_148 : count 11 2491174+40 ≤ count 11 2499338 :=
  chunk_sound (data:=4803537679762260106415266075757581941433782018198187546959460693887714127031609341848786917334936199567996690904831624871312864324663904589375721835407652500139336578603399352779063360380352949561261560425566557384591254663832921878044649721498000233006082315125545) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_149 : count 11 2499338+40 ≤ count 11 2515252 :=
  chunk_sound (data:=4834123188962398923399247041370412299962698980231103544130317404265865508995651185495600057070476369156120602821400688423063944079664312993356091706780783087043794862321262343174232967903813280746318754305731767154736835514131680613554523240436385255996292109574923) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_150 : count 11 2515252+40 ≤ count 11 2536234 :=
  chunk_sound (data:=4874449016048619281818570478227172705140466971062329087938524295057396368920303983826792291390100256016594933070817290928767400201162145615065533369099574310125484235206002832868996563532119306546142451212754034470785443669951860893067063188597333619892075876475699) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_151 : count 11 2536234+40 ≤ count 11 2621478 :=
  chunk_sound (data:=5038281570838536551399860406573100132865613332519345225162425798781997466878996593712716617458876950434509522706840110564310148423553532831539774600585042320322638049218695593924760726224597757539572354556358018182755779901408587636162933879903388612689421924745475) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_152 : count 11 2621478+40 ≤ count 11 2621957 :=
  chunk_sound (data:=5039202172801640510812959026923687017387748162267624980319318978915484694580638198220785790644222652680078828342104566100422028123103945644988373427230221310189311750869098791452329966574275942557446196258727508608416894695522583859338892124789259742781461188050993) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_153 : count 11 2621957+40 ≤ count 11 2622102 :=
  chunk_sound (data:=5039480851892768014108188706379868354198753162239848968756811960931002847888853338918983568639090160089968136210686182351841607314474659276964467959335691883879795405992817557893792480075846507110022140771243592796667518490789413971742555409159553111891946645225990) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_154 : count 11 2622102+40 ≤ count 11 2625558 :=
  chunk_sound (data:=5046123023884059910185526673647997064577077345157031523828596383213266130478676485504822464724835577140591847740853302784087575715606431807090121738519345133427572420079964759489724955523942690968969563469617413040789832429525303362660230549250230706476392334754456) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_155 : count 11 2625558+40 ≤ count 11 2626182 :=
  chunk_sound (data:=5047322304926835808376747530075804360313595238144005257901488252603951818453245551732744726779854736809553638669839482148383597442385671490598937713881598084663272672142978117956168836913434043579291849876001703990191901569309907709461242560703687271111447078768664) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_156 : count 11 2626182+40 ≤ count 11 2630195 :=
  chunk_sound (data:=5055034989027215497446559955414001474961255532311134760651249876063464375468090260148217073677698706655918544547407326285172659038512718650255378148551865831303021509718870173847908142450323847136841511155498607314734800762865588958303836446440435864584298483421840) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_157 : count 11 2630195+40 ≤ count 11 2637858 :=
  chunk_sound (data:=5069762698507072004937650141978568260013566893801010478169586432015885082703359364370797390466428563474136390260101440867743509024805843863429608275070580324162928111988765406648438941599373538987573695597727831663963225374659394674428883004303131819851969137746496) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_158 : count 11 2637858+40 ≤ count 11 2638386 :=
  chunk_sound (data:=5070777474783729396644964325771127975250573107894235278236097001931431877517846809506349489029446524657837790699126811146432729408775013796768511573261664415814728458194992570455281964578836934436794426289769631192579578943957147536517405510680091128857433419038755) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_159 : count 11 2638386+40 ≤ count 11 2642054 :=
  chunk_sound (data:=5077827094830537811570066473884824317643786105029689537772016327175254610536677868227161913804621947582337350147501303260323316528994569592401243593975696071275661727391053823157719702966557688220425532155287782464489642595437615040570175547033787164336096625050162) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_160 : count 11 2642054+40 ≤ count 11 2654221 :=
  chunk_sound (data:=5101211153463743167589628291966655088540427980271192232792354273296468483126606928667814712193731444017264546961773744603827501996478425551399562537180051619759096680828694028272571579160958512358966164874434630644743090239931183701141794059899625650241937175236753) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_161 : count 11 2654221+40 ≤ count 11 2654882 :=
  chunk_sound (data:=5102481545722875740046608786965942894972918964857338827328476544878556795917434527009312511860078862631613542997589975667669987752879171925151182948699592789302269136135611398552667036994188174202395070725478403778307672054611841110059104320785939014580937962323981) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_162 : count 11 2654882+40 ≤ count 11 2662404 :=
  chunk_sound (data:=5116938262264169149794032633316160844249472672222920421092647912843485624623197691534202912023254568112215477585372600848577457114883487768654521085859837358684537309179029690486980612665772454221523228255875834475672031051604312693179262034849966640552101724848803) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_163 : count 11 2662404+40 ≤ count 11 2671106 :=
  chunk_sound (data:=5133662852986262553121880533270002889863771704369609198331257979252927070364964954487354258859372660225139792814669755811158481726064122925221508363160564353345124120337881991138286033232813117745757644451854794330210656710053795571332140183425335982354383506022409) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_164 : count 11 2671106+40 ≤ count 11 2687108 :=
  chunk_sound (data:=5164417493256685555047033535199292661333392462175588249282100627185961070866555195552220346561014107338500435198978861161244028313768737172085566097538685400505030149306389642488075227643732991050460468339446050474294827091098869163042309156384527325650185676702211) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_165 : count 11 2687108+40 ≤ count 11 2687573 :=
  chunk_sound (data:=5165311188272601744314549691333677111990698378066127586404218602585170463473292699203479461192499699909958741206642690802514889045819797626927827489074732504046114300606486924176868934424772756692509099933041100352446922118348779004566591272596879364661698273804421) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_166 : count 11 2687573+40 ≤ count 11 2691217 :=
  chunk_sound (data:=5172314682121350864027433705535084284199333120667090583403457086628961649526184928563972298913604009797430411231596945983400870473856378120901423856936979557798573002980788086973340697816494638356295277853369465845571177589538362034566722625011855049381206454501973) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_167 : count 11 2691217+40 ≤ count 11 2695364 :=
  chunk_sound (data:=5180284904110643226451852649001826835647602798354031408540235864057463129298424211014318540460740309346084196858206476584315240435111587487036150244581666384638143131667380356703453253709249167958402235358350760670819051345562334719062606118829825267667468284399765) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_168 : count 11 2695364+40 ≤ count 11 2703381 :=
  chunk_sound (data:=5195692974980257027699414752967199812294236341322793081842360439038821464964081664079832838958307802740086582594938070144000659848244629178872026604803016904022190519116862421866047724715827085666619411971201008777924041037927163209322654990846799287096364109471945) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_169 : count 11 2703381+40 ≤ count 11 2704021 :=
  chunk_sound (data:=5196923006830750835829492467837716414124863056413662792318854557830861337176347240707162061309305334662550605470530143758298828487230621582423131140018924384144769423128037694177567202802936030646000073068998274611376678648666682408809086060066394213522757755944981) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_170 : count 11 2704021+40 ≤ count 11 2711748 :=
  chunk_sound (data:=5211773719479618927232864211720044946561824602920071600988499199716855633513034972638239062045566831550284385439309404034735008006509059304949965827376993900889779487170179669683536911891206352209258555582446538148441071135403269203431109348183692821446961096376981) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_171 : count 11 2711748+40 ≤ count 11 2728524 :=
  chunk_sound (data:=5244015929381766076410858946231836290599392400133210645653502474252771549437453342775211235925770652217038278643350390147533853422919897602889978761915751293803127697856729410667347444969618407281630934399069961956975522562307022773976004979767812161076062235222227) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_172 : count 11 2728524+40 ≤ count 11 2752677 :=
  chunk_sound (data:=5290436178264084375691217992883340822525376859376348602906802483481405220514749204809370449500238831902690383602155276687616590584316343726559091378106460597511491198216689696883220549394020881121503051755957172018010427933590958853861405939650839093481801526125257) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_173 : count 11 2752677+40 ≤ count 11 2753189 :=
  chunk_sound (data:=5291420203744479422195280206454859209725450028800364273541857865278874523486834057278217808599384106285687306740727959995857260926995118896297608084164473505960122006144705654214600859683969555334027973159948878113587318196195472218875862130448148677232573983359141) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_174 : count 11 2753189+40 ≤ count 11 2757134 :=
  chunk_sound (data:=5299002196947455689127889589439155538205166458492751998293107740360529883274312770035376134446716643884847224934156248726320605820851796886071126105111411136174669191921846644246240906397033373230567709972912756386258004801406555833798924510069677005039510074557093) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_175 : count 11 2757134+40 ≤ count 11 2761348 :=
  chunk_sound (data:=5307101187913967293219859675930502481141348588344337336512150742107746486905722570698957675716018406554270631907684553143425728908034115596751347562313023497622506738212315545338882712243603228064985853062288674975123958204880314317060659281538231528345069811274257) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_176 : count 11 2761348+40 ≤ count 11 2769061 :=
  chunk_sound (data:=5321924993637642309511341187067813625834692646232394993756027385964356570279921349913250938789656347154442319008235376438542187114606609962501129612503934301000705579242774439579956604567323348676523800139966559528266348885520149527644327084142610107905788183454345) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_177 : count 11 2769061+40 ≤ count 11 2773046 :=
  chunk_sound (data:=5329583863830357992887957145157355868797331204794858305045298844498978626064226698470007422298836540136842986780369394287456446341123080235554680948958833222194823304871972520826054671095351707317079666722237355503571029825408232956324664529468979006397472360251557) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_178 : count 11 2773046+40 ≤ count 11 2785410 :=
  chunk_sound (data:=5353346541605427444147084369168722316014917224969825911521158403307518138000187577292004742384508943722878433549057144225690071396550169177284435042690916713530354207853181525045839409866698863987444576408105016213362886975985758982732808300245061183507010043924609) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_179 : count 11 2785410+40 ≤ count 11 2787365 :=
  chunk_sound (data:=5357103903921170066562579626659736536244800677499418004685564878605261099004534597354844813287425376362263469174803512739077826189342236263833469224621635324658686933416931960253836289730777856129084061834079856956066926415447465888494727994030709556748673358659715) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_180 : count 11 2787365+40 ≤ count 11 2793514 :=
  chunk_sound (data:=5368921819948046650096605987720284771299389993298048529595801439157118933898599905531035468207451651810018907465131372725708185664281230340947819469748259219704004248034330742341792165872456700877358943845481935208193048756660646401918440902786197577654672881780868) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_181 : count 11 2793514+40 ≤ count 11 2801798 :=
  chunk_sound (data:=5384843044715166981779886470406541605738604959277825724741650613553888509501528924084131541733065117816537893179604404668348431303976954137345449925227730008888165368367899457070419999515931506888331635842161600510212940633777741239216626294713473664609684376166443) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_182 : count 11 2801798+40 ≤ count 11 2818577 :=
  chunk_sound (data:=5417091020365952901665100689884905726586253798145561974746363660045953966938969667027386089858179255856882460411045347987490256802438429666381738207752446685726328680521242052396075789975817109451692257391270144157832638402645743898401378143545076821031161413943457) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_183 : count 11 2818577+40 ≤ count 11 2831002 :=
  chunk_sound (data:=5440970935534818265805572980609531167085784725997805749070920802969857597012868053453569238780256944761151414274568536961268199756163236656844063859740375663138576101262149201278052512018792552353998231449851375101295358037589657407762800626266119438020707208593937) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_184 : count 11 2831002+40 ≤ count 11 2883606 :=
  chunk_sound (data:=5542071866004538016057964157798202884148657131968527601263451167202930326476899571145831231902526660675783575006078345851871386742094484390542562677663954556234698479317747715677009552168432487811189559078376568265808268147217101707375003384585221997253562309754884) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_185 : count 11 2883606+40 ≤ count 11 2886257 :=
  chunk_sound (data:=5547166888522222817019618395734039187253263597942389391005797365007597788426560859611145775059962693953301481518757999485264737922650779945888359176116831320339877155922481982893678483169218614478010157815500048820086201737847111861939341133335047790110385359290432) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_186 : count 11 2886257+40 ≤ count 11 2895898 :=
  chunk_sound (data:=5565696163628847494188265987293526404462086740728235767822064896625362672434813060967369662927849541698072114544324048078991963879282306507035273975147899098067849572675953418111867063468686216457256134646409892723051509193975746293238396400443713351717700592472065) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_187 : count 11 2895898+40 ≤ count 11 2904626 :=
  chunk_sound (data:=5582470724589153577118583687088514887066940018649003216867674228413031546628999073749298430983170679572151763715360642153828597839681969581368728331839524104974525017276943700175433639050768604015396597952859565689600210503346052405945358098231027600675989420257353) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_188 : count 11 2904626+40 ≤ count 11 2921038 :=
  chunk_sound (data:=5614013353858919899675384137829707062444915704589720587731107206125283729682696612799789463178862310457334053371440938199585518877989892038173754325176521108350824723480805657610882772049754063816337277628446247831877575411055006939234197302901654799514104033464885) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_189 : count 11 2921038+40 ≤ count 11 2949145 :=
  chunk_sound (data:=5668032893268486713378146113867479635815018971118623937063717346436797402376636847675760585717414762245239137794574176631355921487838390243567891914217522772601857332270167681431933409983306508437787412403358172882937160411154178237207061010302985149669790207218273) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_190 : count 11 2949145+40 ≤ count 11 2953742 :=
  chunk_sound (data:=5676867981419153546687768452814959034563627470204726889023965277452179798102840159536315771381013698377620250710008462170183137010826202888913892805506706152791768035007111051979482895361728881367637843355030043303906617767118906741971346700462160731657605103812673) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_191 : count 11 2953742+40 ≤ count 11 2966086 :=
  chunk_sound (data:=5700592220736927538930983665172133736382957317225060087799696525449079913571943787393070349045586500129530535590234601383299558249246727813384533274761287146461059346642749154670084338573788737412348549333413738221700592330162383558919473369596827102262857984447041) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_192 : count 11 2966086+40 ≤ count 11 2998852 :=
  chunk_sound (data:=5763566007398525597103354419035206131164473418906959270775531024879522567502691583431352993845470786165956897633867016490169535585545318501372884178371948521422631036432324448806154452909413291252558141333643997008756786255726934929539511824337366836389343262491217) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_193 : count 11 2998852+40 ≤ count 11 3145815 :=
  chunk_sound (data:=6046017837076617603526028633810639474295867323061483434347375869445045385925045230776629316697558862805173496268302708429262879371435788057426506832687062428133254208217173283604196245722975366204278116771914051641586886633484893098835504948738692156020564897431559) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_194 : count 11 3145815+40 ≤ count 11 3148209 :=
  chunk_sound (data:=6050618924953166094672184107108670219161522990116392769533813398791556502052277857099844355372307895685577176827542012558281484332183782059389430190298123487554431277854422561795918889354044061320408421840279262367762870360300276253189319238389817216155291315339362) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_195 : count 11 3148209+40 ≤ count 11 3154026 :=
  chunk_sound (data:=6061798761331208769769412118765669158491687739089921280179255947389111743309451799812603623448587669725279756292578149877783818966118639717076710023614747051830038103290725997332047280734430315010742086112285419850769125715493425660616540068724578230074664899578336) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_196 : count 11 3154026+40 ≤ count 11 3158346 :=
  chunk_sound (data:=6070101476310128184499419411840350321569671879326566797366247847207573696696681335429331501283856180918767921402686992738684195076257234881796346524069644002362360093023102141129807345470922262383156642083910866511495364457850586886284151690923646035384218007117931) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_197 : count 11 3158346+40 ≤ count 11 3162371 :=
  chunk_sound (data:=6077837223508621072153121755026024563033619454048212717564005471510038043716565442639439857764808407306065826708073484048199238915325190990281537043939021748718327224523428140367320913080933706731919858220376514947347665222092851465065045793063122555202915026350441) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_198 : count 11 3162371+40 ≤ count 11 3170402 :=
  chunk_sound (data:=6093272201302053303192739302879171532459334743361499607969768244410578750468435852191267624755018937886289192467693540909217797836164773951544134377628128268156652902677038865162680750471761371578185011218834241690825009665705647486271878388877041744876785149952260) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_199 : count 11 3170402+40 ≤ count 11 3180837 :=
  chunk_sound (data:=6113327486216490236806892202503664702380147664418748693587983052664786208752207977480823581442916785729241093976265497615348947427736676852924525850558352236876740911616831334062953519587620786846032358318855019906170295661088058258591959321716202148013290587971731) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_200 : count 11 3180837+40 ≤ count 11 3191074 :=
  chunk_sound (data:=6133002230068421078326827253015800654397880445349221207434891865712184248204243518228342138068967582023006805642644923232313720348672681032146960076357449870290942498164782728065059546868355388295849375797257948147929706446777682001196631305541668408527343265548708) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_201 : count 11 3191074+40 ≤ count 11 3211399 :=
  chunk_sound (data:=6172065350955970591764996578002371493350239730998053128204246003677283760001244131310619921030541104118037273693335575788776311101334337184705362685111648264121818839581462775179294368661446074272910576855256628741956087463746783815962162809968587800420837066060073) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_202 : count 11 3211399+40 ≤ count 11 3215426 :=
  chunk_sound (data:=6179804941966880248720809607568776194659480044501551761341996904970008332679255496124484486646130276987065179085046497330064430676344341689213421408938041307467167017794755044098750313098122653527135814131851762956942684700812494567659253076259395853272798108647561) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_203 : count 11 3215426+40 ≤ count 11 3219788 :=
  chunk_sound (data:=6188188377820813238136090679300530551006301942387815053728550142567838295897501573001743893384459183744114554667688213093506790479365650419387720594059138046759936058293116795402820808675664925083192844709739011326719349876879460371143107939712645096034239895375941) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_204 : count 11 3219788+40 ≤ count 11 3227989 :=
  chunk_sound (data:=6203950082830031551924160333684227302157338782131973591456804291007326826884825466431960338879796686500640995837503333873148169625750677452800416128017212840876937161732121947395506414179329974286378311825274732464508139356629772690959986060615299511204294650044755) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_205 : count 11 3227989+40 ≤ count 11 3248330 :=
  chunk_sound (data:=6243043954447401134028338069366878554382272048796048234125448545885604305926008691055720946823458163885270063775496424866517775829970151913838591024189439873876819946312884628063826728039797202548744846681287504548138265777238422186638724143753876293172830749671765) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_206 : count 11 3248330+40 ≤ count 11 3277196 :=
  chunk_sound (data:=6298522234810107827622565357619085535921042492341025576436738091989545891493949850777270117293307133175891213842097456800132656229882834279966454346389211172900796754720159402806710083495880389955510520965095941365302149929502242853384839331337339927517592592421069) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_207 : count 11 3277196+40 ≤ count 11 3281334 :=
  chunk_sound (data:=6306475159492082187333024798217185494095148315827768453143210605350957100781259089375476045413907199123654448879760859583911326763910647707979388099125607624260066061988687947994870076556735400140846731381301397032964369894058235726796872757449860692797192563458444) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_208 : count 11 3281334+40 ≤ count 11 3293572 :=
  chunk_sound (data:=6329995674784618135285018454723252033965064412178535814296607177094262008210169758122984661719178382797225977259170129562211033728945955271112847319002594540806446868636113615736357911899996794812861880430386029189168900313715682829763175704824834222495592577376275) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_209 : count 11 3293572+40 ≤ count 11 3309959 :=
  chunk_sound (data:=6361490255932017043796972690519393996191744646159433682612700677718736347337632499286116558154848047353650105332488162929266124727433438806739240017314142127692716714885792864902760908084480785511686316305255510152847991557896721924614963589789253423811529364619652) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_210 : count 11 3309959+40 ≤ count 11 3322274 :=
  chunk_sound (data:=6385158759419651738000847911717525209630956372439990470471442484130493010476730182978491737783958946325329841994848783235697156187346692271279433572352744463756672000965055904881687634495981632827334817601407308984687011021450540461477534650271472002204843430281609) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_211 : count 11 3322274+40 ≤ count 11 3350938 :=
  chunk_sound (data:=6440248810931890739145104195968084804939988098369050292521472853019491142139135669506690428774960569492371124385179510513950373928657701275441667154854190617560848511796998158802024213006753440870449230128308484583751421460525738236782650947318944271743565748679081) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_212 : count 11 3350938+40 ≤ count 11 3408163 :=
  chunk_sound (data:=6550230955686185866765204932323622553452632150511408354619019902337076118336549192256544736917618244427713789288619042154893774846129934418792124565625761900457989138035559668210275657691346985848677740697455056782742371321443985759242579803906478137036312040120731) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_213 : count 11 3408163+40 ≤ count 11 3416124 :=
  chunk_sound (data:=6565531398756051227240599963787746547037539335908307236812635805043502800142491608621697168104990127714471716185614308407414452932319379172176071363025673463324358719689852671711900188625544408103826753959259284232551037529954507259645016534811937881346645530247464) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_214 : count 11 3416124+40 ≤ count 11 3424310 :=
  chunk_sound (data:=6581264274894231814863414482419706629386052582421998776393739099572312968390474088978736458616084857140759552740598757008129409038539558070137722429893558510707896101620171871601355964255358733953947920214187736048528587336910863030271452026976910915977061296513283) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_215 : count 11 3424310+40 ≤ count 11 3440930 :=
  chunk_sound (data:=6613206664503036665983677111702120212913598288081562378570039910340889475433212746538440379084997122017921737400368063135099103914447709706431168876280908730495862712666861302497165655062122291658987361132560387798408766776508163377088037595496595031944764731965697) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_216 : count 11 3440930+40 ≤ count 11 3449164 :=
  chunk_sound (data:=6629031793037794069333993177509586053495662641845389373423219870073706005626990872639634396426746074811703437849190238899809352300745312254281689472788491368930441025169982387261317773212689053717818695325458008089582679784097599354053375885824058229875510682616099) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_217 : count 11 3449164+40 ≤ count 11 3473737 :=
  chunk_sound (data:=6676259250322457114862335375836605460105215860037960032032945492974472310936053712904564769830432222424078220058008567785259588642250883155590350772824358997859657575725479632894646821994288136544837063352924388239150255981536726243376929313184532621773948872597857) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_218 : count 11 3473737+40 ≤ count 11 3490067 :=
  chunk_sound (data:=6707644281758171409410807553325021186822519915139800827145498291056268556897994607584003366594059367217681864739787663823186879600754153611024298085795295856054064805415615795938638662806643342696811112570041671278842235267672662752415086985744609722465502471979338) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_219 : count 11 3490067+40 ≤ count 11 3522884 :=
  chunk_sound (data:=6770716084943335715494162228374072831184279658170173384983898523216865563290857210241729321213092500926891784063253885037466965305831978370599262999951212912328888845692996941333454637414860710398310511944678886754932949965149070970788691567381266881857396357284116) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_220 : count 11 3522884+40 ≤ count 11 3551258 :=
  chunk_sound (data:=6825248778387875796365699712593378508059373329030198183535224349935993207580219269495425065314662457087250130845338194779520794022772097756604192785037914989344743446878158422863579768904062966439869865387381621201852586771068183417712335205630192241099359670108179) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_221 : count 11 3551258+40 ≤ count 11 3588389 :=
  chunk_sound (data:=6896611768639815477636897986020041879940209083924133679581554430100635239089991466376111795390735792545077393755384479978614278017630583916858883891943880439021032828052101335007308303071388920446364650311287357847293285612138957316129136938808922512407325174018313) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_222 : count 11 3588389+40 ≤ count 11 3682378 :=
  chunk_sound (data:=7077251555501789402285644886339082559483542473703837932236426047377012157009418106652689378887099591539004508303434171785436187958838967929643150039193896931887243489703322328067666781720676686514146670836676663751186492897617763834891455911536456211512463312994597) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_223 : count 11 3682378+40 ≤ count 11 3715170 :=
  chunk_sound (data:=7140275312437800115774949480021329692855163144709263619435605063347272899727863027448620721745161505156472780970439309898167155037899852377835398249664951175679680074921096377170394135482824846273467155459252378686038705457595313894214201170660168391944678151827545) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check_11_224 : count 11 3715170+15 ≤ count 11 3936286 :=
  chunk_sound (data:=2052699153876201041837271316573887170416368986431057677333660541491320208859496626130600934654914665) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem coefficient_11 : 8975 ≤ h 12 :=
  final_bound (t:=11) (hi:=3936286) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_0 check_11_1) (append_bounds check_11_2 check_11_3)) (append_bounds (append_bounds check_11_4 check_11_5) (append_bounds check_11_6 check_11_7))) (append_bounds (append_bounds (append_bounds check_11_8 check_11_9) (append_bounds check_11_10 check_11_11)) (append_bounds (append_bounds check_11_12 check_11_13) (append_bounds check_11_14 check_11_15)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_16 check_11_17) (append_bounds check_11_18 check_11_19)) (append_bounds (append_bounds check_11_20 check_11_21) (append_bounds check_11_22 check_11_23))) (append_bounds (append_bounds (append_bounds check_11_24 check_11_25) (append_bounds check_11_26 check_11_27)) (append_bounds (append_bounds check_11_28 check_11_29) (append_bounds check_11_30 check_11_31))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_32 check_11_33) (append_bounds check_11_34 check_11_35)) (append_bounds (append_bounds check_11_36 check_11_37) (append_bounds check_11_38 check_11_39))) (append_bounds (append_bounds (append_bounds check_11_40 check_11_41) (append_bounds check_11_42 check_11_43)) (append_bounds (append_bounds check_11_44 check_11_45) (append_bounds check_11_46 check_11_47)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_48 check_11_49) (append_bounds check_11_50 check_11_51)) (append_bounds (append_bounds check_11_52 check_11_53) (append_bounds check_11_54 check_11_55))) (append_bounds (append_bounds (append_bounds check_11_56 check_11_57) (append_bounds check_11_58 check_11_59)) (append_bounds (append_bounds check_11_60 check_11_61) (append_bounds check_11_62 check_11_63)))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_64 check_11_65) (append_bounds check_11_66 check_11_67)) (append_bounds (append_bounds check_11_68 check_11_69) (append_bounds check_11_70 check_11_71))) (append_bounds (append_bounds (append_bounds check_11_72 check_11_73) (append_bounds check_11_74 check_11_75)) (append_bounds (append_bounds check_11_76 check_11_77) (append_bounds check_11_78 check_11_79)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_80 check_11_81) (append_bounds check_11_82 check_11_83)) (append_bounds (append_bounds check_11_84 check_11_85) (append_bounds check_11_86 check_11_87))) (append_bounds (append_bounds (append_bounds check_11_88 check_11_89) (append_bounds check_11_90 check_11_91)) (append_bounds (append_bounds check_11_92 check_11_93) (append_bounds check_11_94 check_11_95))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_96 check_11_97) (append_bounds check_11_98 check_11_99)) (append_bounds (append_bounds check_11_100 check_11_101) (append_bounds check_11_102 check_11_103))) (append_bounds (append_bounds (append_bounds check_11_104 check_11_105) (append_bounds check_11_106 check_11_107)) (append_bounds (append_bounds check_11_108 check_11_109) (append_bounds check_11_110 check_11_111)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_112 check_11_113) (append_bounds check_11_114 check_11_115)) (append_bounds (append_bounds check_11_116 check_11_117) (append_bounds check_11_118 check_11_119))) (append_bounds (append_bounds (append_bounds check_11_120 check_11_121) (append_bounds check_11_122 check_11_123)) (append_bounds (append_bounds check_11_124 check_11_125) (append_bounds check_11_126 check_11_127))))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_128 check_11_129) (append_bounds check_11_130 check_11_131)) (append_bounds (append_bounds check_11_132 check_11_133) (append_bounds check_11_134 check_11_135))) (append_bounds (append_bounds (append_bounds check_11_136 check_11_137) (append_bounds check_11_138 check_11_139)) (append_bounds (append_bounds check_11_140 check_11_141) (append_bounds check_11_142 check_11_143)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_144 check_11_145) (append_bounds check_11_146 check_11_147)) (append_bounds (append_bounds check_11_148 check_11_149) (append_bounds check_11_150 check_11_151))) (append_bounds (append_bounds (append_bounds check_11_152 check_11_153) (append_bounds check_11_154 check_11_155)) (append_bounds (append_bounds check_11_156 check_11_157) (append_bounds check_11_158 check_11_159))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_160 check_11_161) (append_bounds check_11_162 check_11_163)) (append_bounds (append_bounds check_11_164 check_11_165) (append_bounds check_11_166 check_11_167))) (append_bounds (append_bounds (append_bounds check_11_168 check_11_169) (append_bounds check_11_170 check_11_171)) (append_bounds (append_bounds check_11_172 check_11_173) (append_bounds check_11_174 check_11_175)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_176 check_11_177) (append_bounds check_11_178 check_11_179)) (append_bounds (append_bounds check_11_180 check_11_181) (append_bounds check_11_182 check_11_183))) (append_bounds (append_bounds (append_bounds check_11_184 check_11_185) (append_bounds check_11_186 check_11_187)) (append_bounds (append_bounds check_11_188 check_11_189) (append_bounds check_11_190 check_11_191)))))) (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds (append_bounds check_11_192 check_11_193) (append_bounds check_11_194 check_11_195)) (append_bounds (append_bounds check_11_196 check_11_197) (append_bounds check_11_198 check_11_199))) (append_bounds (append_bounds (append_bounds check_11_200 check_11_201) (append_bounds check_11_202 check_11_203)) (append_bounds (append_bounds check_11_204 check_11_205) (append_bounds check_11_206 check_11_207)))) (append_bounds (append_bounds (append_bounds (append_bounds check_11_208 check_11_209) (append_bounds check_11_210 check_11_211)) (append_bounds (append_bounds check_11_212 check_11_213) (append_bounds check_11_214 check_11_215))) (append_bounds (append_bounds (append_bounds check_11_216 check_11_217) (append_bounds check_11_218 check_11_219)) (append_bounds (append_bounds check_11_220 check_11_221) (append_bounds check_11_222 check_11_223))))) check_11_224)))


end CyclicEndpoints.Fold.Certificate

end

section

/-! The twelve positive-witness checks discharge the numerical input to
Laudone's Question 4.13. The global folded-fringe upper bound remains a
separate hypothesis. -/

namespace CyclicEndpoints.Fold
open Filter Topology Renewal Certificate

theorem certified_prefix (i : Fin 12) : sample i ≤ h (i.val+1) := by
  fin_cases i <;> first
    | exact coefficient_0
    | exact coefficient_1
    | exact coefficient_2
    | exact coefficient_3
    | exact coefficient_4
    | exact coefficient_5
    | exact coefficient_6
    | exact coefficient_7
    | exact coefficient_8
    | exact coefficient_9
    | exact coefficient_10
    | exact coefficient_11

/-- An unconditional lower bound for final-singleton avoiders at every seed
and scale. Its base per four added sites is strictly greater than three. -/
theorem final_supercritical_lower (s j : ℕ) :
    (3001/1000:ℝ)^j ≤ (3001/1000:ℝ)^12 * (finalBlock (s+4*j)).card := by
  let B : ℝ := 3001/1000
  have bpos : 0<B := by norm_num [B]
  have coeff : 1 ≤ ∑ k ∈ Finset.range 12, (h (k+1):ℝ)/B^(k+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact prefix_supercritical.trans (Finset.sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_right (by exact_mod_cast certified_prefix i) (pow_nonneg bpos.le _)))
  have lower := words_lower h (weights_pos 1 (by decide)) (show 1≤B by norm_num [B]) 12 coeff j
  have inject := (Collar.renewal_splice s j).trans_eq (first_last_equal (s+4*j))
  exact lower.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast inject) (pow_nonneg bpos.le _))

/-- If the global folded-fringe encoding bounds the total number of cyclic
avoiders, both endpoint assertions follow without any further numerical
or structural assumption. -/
theorem question_of_global_fold {A : ℝ} (hA : 0 < A)
    (fold : ∀ m : ℕ, ((total (m+1)).card:ℝ) ≤
      A * ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k)) :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card :=
  question_of_fold_and_prefix certified_prefix hA fold

end CyclicEndpoints.Fold

end

section

/-! A complete Lean proof for Robert Laudone, §4, Question 4.13.
The two limits and the positive uniform final-singleton proportion count
actual cyclic permutations avoiding 132 and 213. -/

namespace CyclicEndpoints.Fold
open Equiv Filter Topology Collar Renewal
open scoped BigOperators

private theorem core_bound (k : ℕ) : Fintype.card (Core k) ≤ 1081600*(k+1)^5 := by
  have exactSize : Fintype.card (Core k)=256*(k+1)*(64*(k+1)+1)^2 := by
    simp [Core,Slots,MarkData,Quad,Middle,Fintype.card_prod]
    ring
  rw [exactSize]
  calc 256*(k+1)*(64*(k+1)+1)^2 ≤ 256*(k+1)*(65*(k+1))^2 := by gcongr; omega
       _ = 1081600*(k+1)^3 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))

private theorem description_bound (q : ℕ) :
    Fintype.card (Description q) ≤ Fintype.card (FringeCode 1081600 q) := by
  have general {X Y Z D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]
      (h : Fintype.card X ≤ Fintype.card Y*Fintype.card Z) :
      Fintype.card (X × D) ≤ Fintype.card (Y × Z × D) := by
    simp only [Fintype.card_prod,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  unfold Description FringeCode
  rw [Fintype.card_sigma,Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  apply general
  simpa only [Fintype.card_fin,Fintype.card_fun] using core_bound i.val

/-- Unconditional upper bound on the actual number of eligible permutations.
The constant covers both orientations and the fixed number of end choices. -/
theorem global_fold (m : ℕ) :
    ((total (m+1)).card:ℝ) ≤ (32*1081600:ℝ) *
      ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k) := by
  have orig := Fintype.card_le_of_injective _ (toDescription m).injective
  have cap : (total (m+1)).card ≤ Fintype.card (FringeCode 1081600 (m/4)) :=
    (show (total (m+1)).card ≤ Fintype.card (Description (m/4)) by simpa only [Fintype.card_coe] using orig).trans (description_bound _)
  exact (Nat.cast_le.mpr cap).trans (fringe_code_bound 1081600 (m/4))

/-- The final-singleton subclass and the whole cyclic avoidance class have
the same positive exponential growth limit. At every positive length the
subclass is a uniformly positive fraction of the entire class. -/
theorem question_4_13 :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card :=
  question_of_global_fold (A:=32*1081600) (by norm_num) global_fold

/-- The stronger clause in Question 4.13, with the literal liminf. -/
theorem final_proportion_liminf :
    0 < liminf (fun m : ℕ => ((finalBlock m).card:ℝ)/(total (m+1)).card) atTop := by
  obtain ⟨δ,positive,lower⟩ := question_4_13.2
  let u (m : ℕ) := ((finalBlock m).card:ℝ)/(total (m+1)).card
  have upper (m : ℕ) : u m ≤ 1 := by
    have sub : (finalBlock m).card ≤ (total (m+1)).card := Finset.card_le_card (Finset.filter_subset _ _)
    apply div_le_one_of_le₀ <;> first | exact_mod_cast sub | positivity
  exact positive.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop upper) (Eventually.of_forall lower))

end CyclicEndpoints.Fold

end

theorem OMA.solution : type_of% @OMA.S_laudone_final_singleton_cyclic_permutations.main :=
  ⟨CyclicEndpoints.Fold.question_4_13.1,CyclicEndpoints.Fold.final_proportion_liminf⟩
