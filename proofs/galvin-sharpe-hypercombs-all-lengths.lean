import OMAStatements.S_galvin_sharpe_hypercombs_all_lengths
import Mathlib

/-!
# Strong independent sets in the uniform linear hypercomb

Hrishikesh Huilgolkar. Galvin and Sharpe, *Independent set sequence of some
linear hypertrees*, Question 1.10(4), ask whether the exceptional range can
be eliminated. Their published Note 1.9 withdraws an earlier proof. The
September 2026 preprint *Eventual Strict Log-Concavity of Weighted Linear
Hypercombs* establishes strict log-concavity for sufficiently large lengths
at each fixed pair of weights.

https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p093.pdf#page=7
https://aixiv.science/abs/aixiv.260910.000002
-/

namespace Hypercomb
open Complex Polynomial Finset OMA.S_galvin_sharpe_hypercombs_all_lengths

/-- Open 120-degree sector about the negative real axis. -/
def InSector (z : ℂ) : Prop := z.re < 0 ∧ z.im^2 < 3*z.re^2

private theorem cubic_gap {s q t : ℝ} (_hs : 0<s) (hq : 0<q) (ht : 0≤t) (ht' : t≤3*s) :
    let K := s+2*q+t
    let D := q*(2*s+q)
    let E := s*q^2
    D^3+E*K^3 < K^2*D^2 := by
  dsimp
  obtain ⟨w,hw,hsw⟩ : ∃ w : ℝ, 0≤w ∧ s=(t+w)/3 :=
    ⟨3*s-t,by linarith,by ring⟩
  rw [hsw,←sub_pos]
  ring_nf
  positivity

/-- A positive-coefficient cubic with this coefficient gap has
all of its complex roots in the open sector. -/
theorem roots_of_cubic_gap {K D E : ℝ} (hK : 0<K) (hD : 0<D) (hE : 0<E)
    (hgap : D^3+E*K^3 < K^2*D^2) (z : ℂ)
    (hz : (1:ℂ)+K*z+D*z^2+E*z^3=0) : InSector z := by
  have hR := congrArg Complex.re hz
  have hI := congrArg Complex.im hz
  simp only [pow_succ,pow_zero,one_mul,Complex.one_re,Complex.one_im,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.mul_im,
    zero_mul,sub_zero,add_zero,zero_add,Complex.zero_re,Complex.zero_im] at hR hI
  by_cases hi : z.im=0
  · rw [hi] at hR
    have hr : z.re<0 := by
      by_contra! h
      nlinarith only [hR,mul_nonneg hK.le h,mul_nonneg hD.le (sq_nonneg z.re),
        mul_nonneg hE.le (pow_nonneg h 3)]
    exact ⟨hr,by rw [hi]; nlinarith only [sq_pos_of_neg hr]⟩
  let m := z.re^2+z.im^2
  have hm : 0 < m := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  let a := E*m
  let b := -2*z.re/m
  let c := 1/m
  have ha : 0<a := mul_pos hE hm
  have hc : 0<c := one_div_pos.mpr hm
  have him : K+2*D*z.re+E*(3*z.re^2-z.im^2)=0 := by
    apply (mul_eq_zero.mp (show (K+2*D*z.re+E*(3*z.re^2-z.im^2))*z.im=0 by
      linear_combination hI)).resolve_right hi
  have hmD : m*(D+2*E*z.re)=1 := by
    dsimp [m]
    linear_combination z.re*him-hR
  have hdc : D=c+a*b := by
    dsimp [a,b,c]
    field_simp [hm.ne']
    linear_combination hmD
  have hK' : K=a+b := by
    dsimp [a,b]
    field_simp [hm.ne']
    linear_combination (z.re^2+z.im^2)*him-2*z.re*hmD
  have hE' : E=a*c := by dsimp [a,c]; field_simp
  have hg : 0 < (b^2-c)*(c^2-a^2*c+a^4+a*b*c+a^2*b^2+a^3*b) := by
    rw [hdc,hK',hE'] at hgap
    linarith only [show (a+b)^2*(c+a*b)^2-((c+a*b)^3+(a*c)*(a+b)^3)=
      (b^2-c)*(c^2-a^2*c+a^4+a*b*c+a^2*b^2+a^3*b) by ring,sub_pos.mpr hgap]
  have hDK : 0<D*K-E := by
    have h₁ : D < K^2 := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hD)).mp (by
      nlinarith only [hgap,mul_pos hE (pow_pos hK 3)])
    have h₂ : E*K < D^2 := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hK)).mp (by
      nlinarith only [hgap,pow_pos hD 3])
    have h₃ := mul_lt_mul_of_pos_right h₁ hD
    exact sub_pos.mpr ((mul_lt_mul_iff_left₀ hK).mp (by nlinarith only [h₂,h₃]))
  have hb : 0<b := by
    have h' : D*K-E = b*(a*K+c) := by rw [hdc,hK',hE']; ring
    rw [h'] at hDK
    exact pos_of_mul_pos_left hDK (by positivity)
  have hf : c^2-a^2*c+a^4+a*b*c+a^2*b^2+a^3*b > 0 := by
    nlinarith only [sq_nonneg (c-a^2/2),pow_pos ha 4,mul_nonneg (mul_nonneg ha.le hb.le) hc.le,
      mul_nonneg (sq_nonneg a) (sq_nonneg b),mul_nonneg (pow_nonneg ha.le 3) hb.le]
  have hbc := pos_of_mul_pos_left hg hf.le
  have br : b*m = -2*z.re := by dsimp [b]; field_simp
  have cr : c*m=1 := by dsimp [c]; field_simp
  have hr : z.re<0 := by nlinarith only [br,mul_pos hb hm]
  refine ⟨hr,?_⟩
  have hh := mul_pos hbc (sq_pos_of_pos hm)
  change 0 < (b^2-c)*m^2 at hh
  have hs : (b*m)^2=4*z.re^2 := by rw [br]; ring
  change z.im^2 < 3*z.re^2
  dsimp [m] at cr hh hs
  nlinarith only [hh,hs, congrArg (·*(z.re^2+z.im^2)) cr]

theorem sector_of_pencil {s q t : ℝ} (hs : 0<s) (hq : 0≤q) (ht : 0≤t) (ht' : t≤3*s)
    {z : ℂ} (h : (1+s*z)*(1+q*z)^2+t*z=0) : InSector z := by
  rcases hq.eq_or_lt with hq|hq
  · subst q
    simp only [Complex.ofReal_zero,zero_mul,add_zero,one_pow,mul_one] at h
    have h₂ : (1:ℂ)+(s+t)*z=0 := by linear_combination h
    have hi := congrArg Complex.im h₂
    have hr := congrArg Complex.re h₂
    simp at hi hr
    have hi' : z.im=0 := hi.resolve_left (by positivity)
    have hr' : z.re<0 := by
      by_contra! hn
      nlinarith only [hr,mul_nonneg (add_nonneg hs.le ht) hn]
    exact ⟨hr', by rw [hi']; nlinarith only [sq_pos_of_neg hr']⟩
  · apply roots_of_cubic_gap (K:=s+2*q+t) (D:=q*(2*s+q)) (E:=s*q^2)
      (by positivity) (by positivity) (by positivity) (cubic_gap hs hq ht ht') z
    push_cast
    linear_combination h

/-! A code records the actual choices on the hyperedges. The last endpoint
is either a chosen joint (true) or an unchosen joint (false). In the latter
case the tooth permits no private vertex or one of its s private vertices.
An interior edge with both joints absent permits one of its s−1 private
vertices or none. -/
def Selections (s : ℕ) : ℕ → Bool → Type
  | 0, false => Option (Fin s)
  | 0, true => Unit
  | n+1, false => Option (Fin s) × ((Option (Fin (s-1)) × Selections s n false) ⊕ Selections s n true)
  | n+1, true => Selections s n false

noncomputable instance selectionFinite (s n : ℕ) (b : Bool) : Fintype (Selections s n b) := by
  classical
  induction n generalizing b with
  | zero => cases b <;> unfold Selections <;> infer_instance
  | succ n ih =>
    letI := ih true
    letI := ih false
    cases b <;> unfold Selections <;> infer_instance

private def selected {α : Type} : Option α → ℕ | none => 0 | some _ => 1

def size (s : ℕ) : (n : ℕ) → (b : Bool) → Selections s n b → ℕ
  | 0, false, t => selected t
  | 0, true, _ => 1
  | n+1,false,(t,.inl (v,a)) => selected t+selected v+size s n false a
  | n+1,false,(t,.inr a) => selected t+size s n true a
  | n+1,true,a => 1+size s n false a

abbrev StrongSets (s n : ℕ) := Selections s n false ⊕ Selections s n true
def cardinality (s n : ℕ) : StrongSets s n → ℕ := Sum.elim (size s n false) (size s n true)
noncomputable def count (s n k : ℕ) : ℕ :=
  Fintype.card {a : StrongSets s n // cardinality s n a = k}

noncomputable def gen {α : Type*} [Fintype α] (wt : α → ℕ) : ℝ[X] := ∑ a, X^(wt a)
noncomputable def independentPoly (s n : ℕ) : ℝ[X] := gen (cardinality s n)

theorem coeff_counts (s n k : ℕ) : (independentPoly s n).coeff k = (count s n k : ℝ) := by
  classical
  simp only [independentPoly,gen,finsetSum_coeff,coeff_X_pow,count,Fintype.card_subtype]
  simp only [eq_comm (a:=k),Finset.sum_boole]

private lemma gen_prod {α β : Type*} [Fintype α] [Fintype β] (a : α → ℕ) (b : β → ℕ) :
    gen (fun x : α×β => a x.1 + b x.2) = gen a * gen b := by
  simp only [gen,Fintype.sum_prod_type,pow_add,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm
private lemma gen_sum {α β : Type*} [Fintype α] [Fintype β] (a : α → ℕ) (b : β → ℕ) :
    gen (Sum.elim a b) = gen a + gen b := by simp [gen,Fintype.sum_sum_type]
private lemma gen_option (s : ℕ) : gen (selected (α:=Fin s)) = 1+C (s:ℝ)*X := by
  simp [gen,Fintype.sum_option,selected]

noncomputable def U (s n : ℕ) := gen (size s n false)
noncomputable def V (s n : ℕ) := gen (size s n true)
private lemma total_eq (s n : ℕ) : independentPoly s n=U s n+V s n := gen_sum _ _
private lemma U_zero (s : ℕ) : U s 0=1+C (s:ℝ)*X := gen_option s
private lemma V_zero (s : ℕ) : V s 0=X := by
  change @gen Unit _ (fun _ => 1)=X
  simp [gen]
private lemma V_step (s n : ℕ) : V s (n+1)=X*U s n := by
  change gen (fun a : Selections s n false => 1+size s n false a)=_
  simp [gen,pow_add,U,Finset.mul_sum]
private lemma U_step (s n : ℕ) : U s (n+1)=(1+C (s:ℝ)*X)*((1+C ((s-1:ℕ):ℝ)*X)*U s n+V s n) := by
  let f : Option (Fin (s-1)) × Selections s n false → ℕ := fun a => selected a.1+size s n false a.2
  let g := Sum.elim f (size s n true)
  have he : size s (n+1) false = (fun a => selected a.1+g a.2) := by
    funext ⟨t,w⟩
    cases w with
    | inl a => cases a; simp [size,g,f,Nat.add_assoc]
    | inr a => rfl
  unfold U
  rw [he]
  rw [Subsingleton.elim (selectionFinite s (n+1) false)
    (inferInstance : Fintype (Option (Fin s) × ((Option (Fin (s-1)) × Selections s n false) ⊕ Selections s n true)))]
  change gen (fun a : Option (Fin s) × ((Option (Fin (s-1)) × Selections s n false) ⊕ Selections s n true) =>
    selected a.1 + g a.2) = _
  rw [gen_prod,gen_option]
  rw [show gen g=gen f + V s n from gen_sum _ _,show gen f = gen (selected (α:=Fin (s-1)))*U s n from gen_prod _ _,gen_option]
  rfl

private def norm2 (x : ℂ) : ℝ := x.re^2+x.im^2
private def cross (x y : ℂ) : ℝ := 2*(x.re*y.re+x.im*y.im)
private def bar (x : ℂ) : ℂ := ⟨x.re,-x.im⟩
private lemma norm_nonneg (x : ℂ) : 0≤norm2 x := by unfold norm2; positivity
private lemma bar_self (x : ℂ) : bar x*x=(norm2 x : ℝ) := by
  apply Complex.ext
  · change x.re*x.re-(-x.im)*x.im=x.re^2+x.im^2
    ring
  · change x.re*x.im+(-x.im)*x.re=0
    ring
private lemma cross_pair (x y : ℂ) : bar x*y+bar y*x=(cross x y : ℝ) := by
  apply Complex.ext <;> simp [bar,cross,Complex.mul_re,Complex.mul_im] <;> ring
private lemma cross_bound (x y : ℂ) : |cross x y| ≤ norm2 x+norm2 y := by
  unfold cross norm2
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (x.re+y.re),sq_nonneg (x.im+y.im)],
    by nlinarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]⟩

private noncomputable def vec (a g : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -1/g
  | n+2 => -(a*vec a g (n+1)+g*vec a g n)/g
private lemma vec_head (a g : ℂ) (hg : g≠0) : 1+g*vec a g 1=0 := by
  rw [vec]; field_simp; ring
private lemma vec_step (a g : ℂ) (hg : g≠0) (n : ℕ) :
    a*vec a g (n+1)+g*vec a g n+g*vec a g (n+2)=0 := by
  change _ + g*(-(a*vec a g (n+1)+g*vec a g n)/g)=0
  field_simp; ring
private def energy (v : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, norm2 (v (i+1))
private def neighbor (v : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, cross (v i) (v (i+1))
private lemma energy_step (v : ℕ → ℂ) (n : ℕ) :
    energy v (n+1)=energy v n+norm2 (v (n+1)) := sum_range_succ _ _
private lemma neighbor_step (v : ℕ → ℂ) (n : ℕ) :
    neighbor v (n+1)=neighbor v n+cross (v n) (v (n+1)) := sum_range_succ _ _
private lemma energy_nn (v : ℕ → ℂ) (n : ℕ) : 0 ≤ energy v n :=
  sum_nonneg fun _ _ => norm_nonneg _
private lemma prefix_bound (v : ℕ → ℂ) (n : ℕ) :
    |neighbor v n| ≤ norm2 (v 0)+2*energy v n-norm2 (v n) := by
  induction n with
  | zero => simp [neighbor,energy]
  | succ n ih =>
    rw [neighbor_step,energy_step]
    exact (abs_add_le _ _).trans (by linarith only [ih,cross_bound (v n) (v (n+1))])

private lemma prefix_identity (a g : ℂ) (hg : g≠0) (n : ℕ) :
    let v := vec a g
    1+a*(energy v n : ℝ)+g*(neighbor v n : ℝ)+g*bar (v n)*v (n+1)=0 := by
  let v := vec a g
  change 1+a*(energy v n : ℝ)+g*(neighbor v n : ℝ)+g*bar (v n)*v (n+1)=0
  induction n with
  | zero =>
    have hb : bar (v 0)=1 := by apply Complex.ext <;> simp [bar,v,vec]
    simpa [energy,neighbor,hb] using (vec_head a g hg : 1+g*v 1=0)
  | succ n ih =>
    rw [energy_step,neighbor_step]
    push_cast
    rw [←bar_self,←cross_pair]
    have hv : a*v (n+1)+g*v n+g*v (n+2)=0 := vec_step a g hg n
    linear_combination ih + bar (v (n+1))*hv

private lemma rayleigh (a g : ℂ) (hg : g≠0) (n : ℕ)
    (h : vec a g (n+1)+g*vec a g n=0) :
    let v := vec a g
    let N := energy v n
    let L := norm2 (v (n+1))
    let R := neighbor v (n+1)
    1+a*(N:ℝ)+(L:ℝ)+g*(R:ℝ)=0 ∧ |R|≤2*(1+N+L) := by
  let v := vec a g
  change 1+a*(energy v n:ℝ)+(norm2 (v (n+1)):ℝ)+g*(neighbor v (n+1):ℝ)=0 ∧ _
  constructor
  · rw [neighbor_step]
    push_cast
    rw [←bar_self,←cross_pair]
    have hp := prefix_identity a g hg n
    change 1+a*(energy v n:ℝ)+g*(neighbor v n:ℝ)+g*bar (v n)*v (n+1)=0 at hp
    change v (n+1)+g*v n=0 at h
    linear_combination hp + bar (v (n+1))*h
  · have hb := prefix_bound v (n+1)
    rw [energy_step] at hb
    have hzero : norm2 (v 0)=1 := by simp [norm2,v,vec]
    change |neighbor v (n+1)| ≤ 2*(1+energy v n+norm2 (v (n+1)))
    linarith only [hb,hzero,norm_nonneg (v (n+1))]

private noncomputable def atZ (z : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom z
private lemma at_linear (z : ℂ) (s : ℝ) : atZ z (1+C s*X) = 1+s*z := by simp [atZ]

private lemma chambers (s n : ℕ) (z g : ℂ) (hg : g≠0)
    (A B : ℂ) (hA : A=1+(s:ℂ)*z) (hB : B=1+((s-1:ℕ):ℂ)*z) (hx : z= -A*g^2) :
    atZ z (U s n)=A^(n+1)*(-g)^(n+1)*vec B g (n+1) ∧
    atZ z (V s n)=z*A^n*(-g)^n*vec B g n := by
  induction n with
  | zero =>
    have hu := vec_head B g hg
    rw [U_zero,V_zero,at_linear]
    have hz : atZ z X=z := by simp [atZ]
    rw [hz]
    push_cast at hA ⊢
    constructor
    · rw [←hA]; simp only [pow_one]; linear_combination A*hu
    · simp [vec]
  | succ n ih =>
    have hz : atZ z X=z := by simp [atZ]
    have hc (x : ℝ) : atZ z (C x)=(x:ℂ) := by simp [atZ]
    simp only [U_step,V_step,map_mul,map_add,ih.1,ih.2,hz,map_one,hc]
    push_cast
    rw [←hA,←hB]
    constructor
    · have hh := vec_step B g hg n
      calc
        _ = A^(n+2)*(-g)^(n+1)*(B*vec B g (n+1)+g*vec B g n) := by rw [hx]; ring
        _ = _ := by simp only [pow_succ]; linear_combination A^n*A^2*((-g)^n*(-g))*hh
    · ring

private lemma origin (s n : ℕ) : atZ 0 (U s n)=1 ∧ atZ 0 (V s n)=0 := by
  induction n with
  | zero => simp [U_zero,V_zero,atZ]
  | succ n ih =>
    have hz : atZ 0 X=0 := by simp [atZ]
    simp only [U_step,V_step,map_mul,map_add,ih.1,ih.2,hz,map_one,mul_zero,add_zero,mul_one,
      and_self]

/-- Every zero of the polynomial counting actual choices on the hyperedges
lies strictly inside the sector, for every spine length. -/
theorem zeros_in_sector (s n : ℕ) (hs : 2 ≤ s) (z : ℂ)
    (hz : (atZ z) (independentPoly s n)=0) : InSector z := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hz0 : z≠0 := by
    rintro rfl
    have h := origin s n
    rw [total_eq,map_add,h.1,h.2] at hz
    norm_num at hz
  let A : ℂ := 1+(s:ℂ)*z
  let b : ℝ := (s-1:ℕ)
  let B : ℂ := 1+b*z
  by_cases hA : A=0
  · apply sector_of_pencil (s:=(s:ℝ)) (q:=0) (t:=0) hs' le_rfl le_rfl (by positivity)
    change A*(_)^2+_=0
    rw [hA]
    simp
  obtain ⟨g,hg₂⟩ : ∃ g : ℂ, g^2= -z/A := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  have hx : z= -A*g^2 := by rw [hg₂]; field_simp
  have hg : g≠0 := by rintro rfl; simp at hx; contradiction
  have hB : B=1+((s-1:ℕ):ℂ)*z := by simp [B,b]
  obtain ⟨hu,hv⟩ := chambers s n z g hg A B rfl hB hx
  rw [total_eq,map_add,hu,hv] at hz
  let v := vec B g
  have ht : v (n+1)+g*v n=0 := by
    apply (mul_eq_zero.mp (show (A^n*(-g)^n*(-A*g))*(v (n+1)+g*v n)=0 by
      change (A^n*(-g)^n*(-A*g))*(vec B g (n+1)+g*vec B g n)=0
      rw [hx] at hz
      linear_combination hz)).resolve_left (by simp [hA,hg])
  obtain ⟨he,hr⟩ := rayleigh B g hg n ht
  let N := energy v n
  let L := norm2 (v (n+1))
  let R := neighbor v (n+1)
  let mass := 1+N+L
  change 1+B*(N:ℂ)+(L:ℂ)+g*(R:ℂ)=0 at he
  change |R| ≤ 2*mass at hr
  have hN : 0≤N := energy_nn _ _
  have hL : 0≤L := norm_nonneg _
  have hm : 0 < mass := by dsimp [mass]; linarith only [hN,hL]
  let q := b*N/mass
  let r := R/mass
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (by dsimp [b]; positivity) hN) hm.le
  have hr' : |r| ≤ 2 := by rwa [abs_div,abs_of_pos hm,div_le_iff₀ hm]
  have ht₄ : r^2 ≤ 4 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr'
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0≤2+r by linarith)]
  have ht₃ : r^2 ≤ 3*(s:ℝ) := by
    have hsr : (2:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  apply sector_of_pencil hs' hq (sq_nonneg r) ht₃
  have hmc : (mass:ℂ)≠0 := by exact_mod_cast hm.ne'
  have he' : (1:ℂ)+q*z = -g*r := by
    dsimp [q,r]
    push_cast
    field_simp [hmc]
    dsimp [B] at he
    dsimp [mass]
    push_cast
    linear_combination he
  rw [he']
  change A*(-g*(r:ℂ))^2+(r^2:ℝ)*z=0
  push_cast
  rw [hx]
  ring


namespace Coefficients
private def delta (u : ℤ → ℝ) (j : ℤ) := u j ^ 2-u (j-1)*u (j+1)
private structure Profile (u : ℤ → ℝ) (d : ℕ) : Prop where
  nonneg (j : ℤ) : 0 ≤ u j
  support (j : ℤ) : 0 < u j ↔ 0 ≤ j ∧ j ≤ (d:ℤ)
  strict (j : ℤ) : 0 < u j → 0 < delta u j

private lemma minor {u : ℤ → ℝ} {d : ℕ} (h : Profile u d) (i : ℤ) (k : ℕ) :
    u (i-1)*u (i+k+1) ≤ u i*u (i+k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    by_cases hp : 0 < u i
    · have hh := h.strict i hp
      dsimp [delta] at hh
      nlinarith
    · have hz : u (i-1) = 0 ∨ u (i+1)=0 := by
        by_contra! hn
        have h₁ := (h.support (i-1)).mp (lt_of_le_of_ne (h.nonneg _) (Ne.symm hn.1))
        have h₂ := (h.support (i+1)).mp (lt_of_le_of_ne (h.nonneg _) (Ne.symm hn.2))
        exact hp ((h.support i).mpr (by omega))
      rcases hz with hh | hh <;> rw [hh] <;> nlinarith only [sq_nonneg (u i)]
  | succ k ih =>
    let j := i+(k:ℤ)
    change u (i-1)*u (i+↑(k+1)+1) ≤ u i*u (i+↑(k+1))
    push_cast
    rw [←add_assoc i (k:ℤ) 1]
    change u (i-1)*u (j+1+1) ≤ u i*u (j+1)
    by_cases hp : 0 < u (j+1+1)
    · by_cases ha : 0 < u (i-1)
      · have h₁ := (h.support _).mp ha
        have h₂ := (h.support _).mp hp
        have hj : 0 < u j := (h.support _).mpr (by dsimp [j] at *; omega)
        have hj' : 0 < u (j+1) := (h.support _).mpr (by dsimp [j] at *; omega)
        have hh := h.strict (j+1) hj'
        have he : j+1-1=j := by omega
        dsimp [delta] at hh
        rw [he] at hh
        change u (i-1)*u (j+1) ≤ u i*u j at ih
        apply (mul_le_mul_iff_left₀ hj).mp
        nlinarith only [mul_le_mul_of_nonneg_right ih hj'.le,
          mul_nonneg (h.nonneg (i-1)) (sub_nonneg.mpr (le_of_lt (sub_pos.mp hh)))]
      · rw [le_antisymm (le_of_not_gt ha) (h.nonneg _)]
        simpa only [zero_mul] using mul_nonneg (h.nonneg i) (h.nonneg (j+1))
    · rw [le_antisymm (le_of_not_gt hp) (h.nonneg _)]
      simpa only [mul_zero] using mul_nonneg (h.nonneg i) (h.nonneg (j+1))

private def step (u : ℤ → ℝ) (A B C : ℝ) (j : ℤ) := A*u j+B*u (j-1)+C*u (j-2)
private lemma step_delta (u : ℤ → ℝ) (A B C : ℝ) (j : ℤ) :
    delta (step u A B C) j =
    A^2*delta u j+(B^2-A*C)*delta u (j-1)+C^2*delta u (j-2)+
      A*B*(u j*u (j-1)-u (j+1)*u (j-2))+
      B*C*(u (j-1)*u (j-2)-u j*u (j-3))+
      A*C*(u j*u (j-2)-u (j+1)*u (j-3)) := by
  unfold delta step
  ring_nf

private lemma profile_step {u : ℤ → ℝ} {d : ℕ} (h : Profile u d) {A B C : ℝ}
    (ha : 0<A) (hb : 0<B) (hc : 0≤C) (hgap : A*C < B^2) :
    Profile (step u A B C) (d+(if 0<C then 2 else 1)) := by
  have hn (j : ℤ) : 0 ≤ step u A B C j := by
    exact add_nonneg (add_nonneg (mul_nonneg ha.le (h.nonneg _)) (mul_nonneg hb.le (h.nonneg _)))
      (mul_nonneg hc (h.nonneg _))
  have hpos (j : ℤ) : 0 < step u A B C j ↔ 0 < u j ∨ 0 < u (j-1) ∨ (0<C ∧ 0<u (j-2)) := by
    unfold step
    have h₁ := mul_nonneg ha.le (h.nonneg j)
    have h₂ := mul_nonneg hb.le (h.nonneg (j-1))
    have h₃ := mul_nonneg hc (h.nonneg (j-2))
    constructor
    · intro hh
      by_contra! hn
      have h₄ := hn.1.antisymm (h.nonneg j)
      have h₅ := hn.2.1.antisymm (h.nonneg (j-1))
      by_cases hc' : 0<C
      · have h₆ := (hn.2.2 hc').antisymm (h.nonneg (j-2))
        simp [h₄,h₅,h₆] at hh
      · have h₆ := (le_of_not_gt hc').antisymm hc
        simp [h₄,h₅,h₆] at hh
    · rintro (h'|h'|⟨hc',h'⟩)
      · linarith only [mul_pos ha h',h₂,h₃]
      · linarith only [h₁,mul_pos hb h',h₃]
      · linarith only [h₁,h₂,mul_pos hc' h']
  constructor
  · exact hn
  · intro j
    rw [hpos,h.support,h.support,h.support]
    by_cases hc' : 0<C <;> simp [hc'] <;> omega
  · intro j hj
    have dn (i : ℤ) : 0 ≤ delta u i := by
      have hh := minor h i 0
      simp only [Nat.cast_zero,add_zero] at hh
      unfold delta; nlinarith
    have minor₁ : 0 ≤ u j*u (j-1)-u (j+1)*u (j-2) := by
      have hh := minor h (j-1) 1
      norm_num at hh
      convert sub_nonneg.mpr hh using 1; ring_nf
    have minor₂ : 0 ≤ u (j-1)*u (j-2)-u j*u (j-3) := by
      have hh := minor h (j-2) 1
      norm_num at hh
      convert sub_nonneg.mpr hh using 1; ring_nf
    have minor₃ : 0 ≤ u j*u (j-2)-u (j+1)*u (j-3) := by
      have hh := minor h (j-2) 2
      norm_num at hh
      convert sub_nonneg.mpr hh using 1; ring_nf
    rw [step_delta]
    have h₁ := mul_nonneg (sq_nonneg A) (dn j)
    have h₂ := mul_nonneg (sub_nonneg.mpr hgap.le) (dn (j-1))
    have h₃ := mul_nonneg (sq_nonneg C) (dn (j-2))
    have hm₁ := mul_nonneg (mul_nonneg ha.le hb.le) minor₁
    have hm₂ := mul_nonneg (mul_nonneg hb.le hc) minor₂
    have hm₃ := mul_nonneg (mul_nonneg ha.le hc) minor₃
    rcases (hpos j).mp hj with h'|h'|⟨hc',h'⟩
    · linarith only [mul_pos (sq_pos_of_pos ha) (h.strict _ h'),h₂,h₃,hm₁,hm₂,hm₃]
    · linarith only [h₁,mul_pos (sub_pos.mpr hgap) (h.strict _ h'),h₃,hm₁,hm₂,hm₃]
    · linarith only [h₁,h₂,mul_pos (sq_pos_of_pos hc') (h.strict _ h'),hm₁,hm₂,hm₃]

private noncomputable def coef (p : ℝ[X]) (i : ℤ) : ℝ := if 0 ≤ i then p.coeff i.toNat else 0
private lemma coef_add (p q : ℝ[X]) (i : ℤ) : coef (p+q) i=coef p i+coef q i := by
  unfold coef; split <;> simp
private lemma coef_scale (A : ℝ) (p : ℝ[X]) (i : ℤ) : coef (C A*p) i=A*coef p i := by
  unfold coef; split <;> simp
private lemma coef_shift (p : ℝ[X]) (m : ℕ) (i : ℤ) : coef (p*X^m) i=coef p (i-m) := by
  unfold coef
  simp only [coeff_mul_X_pow']
  split_ifs <;> first | rfl | (congr 1; omega)

private noncomputable def factor (A B D : ℝ) : ℝ[X] := C A + C B*X + C D*X^2
private lemma coef_factor (A B D : ℝ) (p : ℝ[X]) :
    coef (factor A B D*p)=step (coef p) A B D := by
  funext i
  have hh : factor A B D*p = C A*p+C B*(p*X^1)+C D*(p*X^2) := by unfold factor; ring
  simp only [hh,coef_add,coef_scale,coef_shift,Nat.cast_one,Nat.cast_ofNat,step]
private lemma deg_factor {A B D : ℝ} (hB : 0<B) (hD : 0≤D) :
    (factor A B D).natDegree = (if 0<D then 2 else 1) := by
  by_cases h : 0<D
  · rw [if_pos h]
    have hh : factor A B D=C D*X^2+C B*X+C A := by unfold factor; ring
    rw [hh,natDegree_quadratic h.ne']
  · have hd := (le_of_not_gt h).antisymm hD
    rw [if_neg h,hd]
    have hh : factor A B 0=C B*X+C A := by unfold factor; simp [add_comm]
    rw [hh,natDegree_linear hB.ne']

private lemma const_profile (A : ℝ) (ha : 0<A) : Profile (coef (C A)) 0 := by
  have hh (i : ℤ) : coef (C A) i=if i=0 then A else 0 := by
    unfold coef; rw [coeff_C]; split_ifs <;> first | rfl | omega
  constructor
  · intro i; rw [hh]; split <;> positivity
  · intro i; rw [hh]; split <;> simp_all; omega
  · intro i hi
    rw [hh] at hi
    split at hi
    · subst i; simp [delta,hh]; positivity
    · exact (lt_irrefl _ hi).elim

private theorem sector_profile (p : ℝ[X]) (hpos : 0<p.eval 0)
    (hz : ∀ z : ℂ, aeval z p=0 → InSector z) : Profile (coef p) p.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hzero : n=0
    · have hp := eq_C_of_natDegree_eq_zero (hn.trans hzero)
      have h₀ : 0 < p.coeff 0 := by rwa [coeff_zero_eq_eval_zero]
      rw [hp,hzero]
      exact const_profile _ h₀
    have hp₀ : p≠0 := by rintro rfl; simp at hpos
    have peel (A B D : ℝ) (hA : 0<A) (hB : 0<B) (hD : 0≤D) (hgap : A*D<B^2)
        (hdvd : factor A B D ∣ p) : Profile (coef p) n := by
      obtain ⟨q,he⟩ := hdvd
      have hQ : q≠0 := by intro hq; simp [he,hq] at hp₀
      have hF : factor A B D≠0 := by intro hf; simp [he,hf] at hp₀
      have h₀ : 0<q.eval 0 := by
        rw [he,eval_mul] at hpos
        have hh : (factor A B D).eval 0=A := by simp [factor]
        rw [hh] at hpos
        exact pos_of_mul_pos_right hpos hA.le
      have hdeg : n=(if 0<D then 2 else 1)+q.natDegree := by
        rw [←hn,he,natDegree_mul hF hQ,deg_factor hB hD]
      have hh : q.natDegree<n := by rw [hdeg]; split <;> omega
      have hq := ih q.natDegree hh q h₀ (fun z h => hz z (by rw [he,map_mul,h,mul_zero])) rfl
      rw [he,coef_factor,hdeg,Nat.add_comm]
      exact profile_step hq hA hB hD hgap
    obtain ⟨z,hz'⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (by
      rw [degree_eq_natDegree hp₀]; exact_mod_cast (show p.natDegree≠0 by omega))
    obtain ⟨hr,hi⟩ := hz z hz'
    by_cases h : z.im=0
    · have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [h]
      have hy : p.eval z.re=0 := by
        have hh : aeval (z.re:ℂ) p=0 := by rwa [he]
        change p.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) = 0 at hh
        rw [eval₂_at_apply] at hh
        exact Complex.ofReal_eq_zero.mp hh
      apply peel (-z.re) 1 0 (by linarith) (by norm_num) (by norm_num) (by norm_num)
      have heq : factor (-z.re) 1 0=X-C z.re := by simp [factor]; ring
      rw [heq,dvd_iff_isRoot]
      exact hy
    · have hn : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      apply peel (‖z‖^2) (-2*z.re) 1 (by rw [hn]; positivity) (by linarith) (by norm_num)
        (by rw [hn]; nlinarith)
      have heq : factor (‖z‖^2) (-2*z.re) 1=X^2-C (2*z.re)*X+C (‖z‖^2) := by
        simp [factor]; ring
      rw [heq]
      exact p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz' h

end Coefficients

private lemma linear_degree (a : ℝ) (ha : a≠0) : (1+C a*X).natDegree=1 := by
  rw [add_comm,←C_1,natDegree_linear ha]

private lemma state_degrees (s n : ℕ) (hs : 2 ≤ s) :
    (U s n).natDegree=2*n+1 ∧ (V s n).natDegree ≤ 2*n+1 := by
  have ha : (s:ℝ)≠0 := by exact_mod_cast (show s≠0 by omega)
  have hb : ((s-1:ℕ):ℝ)≠0 := by exact_mod_cast (show s-1≠0 by omega)
  have hA := linear_degree _ ha
  have hB := linear_degree _ hb
  have az : (1+C (s:ℝ)*X)≠0 := by intro hh; rw [hh,natDegree_zero] at hA; omega
  have bz : (1+C ((s-1:ℕ):ℝ)*X)≠0 := by intro hh; rw [hh,natDegree_zero] at hB; omega
  induction n with
  | zero => rw [U_zero,V_zero,hA,natDegree_X]; norm_num
  | succ n ih =>
    have uz : U s n≠0 := by intro hh; simp [hh] at ih
    have hd : ((1+C ((s-1:ℕ):ℝ)*X)*U s n).natDegree=1+(2*n+1) := by
      rw [natDegree_mul bz uz,hB,ih.1]
    have hadd := natDegree_add_eq_left_of_natDegree_lt (show
      (V s n).natDegree < ((1+C ((s-1:ℕ):ℝ)*X)*U s n).natDegree by omega)
    have hne : (1+C ((s-1:ℕ):ℝ)*X)*U s n+V s n≠0 := by intro hh; rw [hh,natDegree_zero,hd] at hadd; omega
    rw [U_step,V_step,natDegree_mul az hne,hadd,hd,hA,natDegree_mul X_ne_zero uz,natDegree_X,ih.1]
    omega

theorem independence_degree (s n : ℕ) (hs : 2 ≤ s) (hn : 1 ≤ n) :
    (independentPoly s n).natDegree = 2*n+1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h := (state_degrees s m hs).1
  have uz : U s m≠0 := by intro hh; simp [hh] at h
  have h₁ := (state_degrees s (m+1) hs).1
  have h₂ : (V s (m+1)).natDegree=2*m+2 := by
    rw [V_step,natDegree_mul X_ne_zero uz,natDegree_X,h]; omega
  have hlt : (V s (m+1)).natDegree < (U s (m+1)).natDegree := by rw [h₁,h₂]; omega
  rw [total_eq,natDegree_add_eq_left_of_natDegree_lt hlt,h₁]

theorem strict_counts (s n k : ℕ) (hs : 2 ≤ s) (hn : 1 ≤ n) (hk : k+1 < 2*n+1) :
    count s n k * count s n (k+2) < (count s n (k+1))^2 := by
  let p := independentPoly s n
  have hz : ∀ z : ℂ, aeval z p=0 → InSector z := fun z h => zeros_in_sector s n hs z h
  have h₀ : p.eval 0=1 := by
    have h := origin s n
    have hh : atZ 0 p=1 := by dsimp [p]; rw [total_eq,map_add,h.1,h.2,add_zero]
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom 0)=1 at hh
    rw [eval₂_at_apply] at hh
    exact Complex.ofReal_eq_one.mp hh
  have prof := Coefficients.sector_profile p (by rw [h₀]; norm_num) hz
  have hd : p.natDegree=2*n+1 := independence_degree s n hs hn
  have hpos := (prof.support ((k:ℤ)+1)).mpr (by rw [hd]; push_cast; omega)
  have hh := sub_pos.mp (prof.strict _ hpos)
  have val (j : ℕ) : Coefficients.coef p (j:ℤ)=(count s n j:ℝ) := by
    simp [Coefficients.coef,p,coeff_counts]
  rw [show (k:ℤ)+1-1=(k:ℤ) by omega,show (k:ℤ)+1+1=((k+2:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,val,val,val] at hh
  exact_mod_cast hh

/-! Vertex subsets in coordinates. Each joint has one Boolean coordinate.
Each tooth and each spine edge has a separate finite subset of its labelled
private vertices. The next definition tests the cardinality of each actual
hyperedge intersection against one. -/
noncomputable instance rawFinite (s n : ℕ) : Fintype (VertexSubset s n) := by
  induction n with
  | zero => unfold VertexSubset; infer_instance
  | succ n ih => unfold VertexSubset; infer_instance

private def draw (s : ℕ) : (n : ℕ) → (b : Bool) → Selections s n b → VertexSubset s n
  | 0,false,t => (false,t.toFinset)
  | 0,true,_ => (true,∅)
  | n+1,false,(t,.inl (v,a)) => (draw s n false a,false,t.toFinset,v.toFinset)
  | n+1,false,(t,.inr a) => (draw s n true a,false,t.toFinset,∅)
  | n+1,true,a => (draw s n false a,true,∅,∅)

private lemma opt_card {α : Type} (t : Option α) : t.toFinset.card=selected t := by cases t <;> simp [selected]
private lemma opt_le {α : Type} (t : Option α) : t.toFinset.card≤1 := by cases t <;> simp
private lemma opt_inj {α : Type} {a b : Option α} (h : a.toFinset=b.toFinset) : a=b := by
  cases a <;> cases b <;> simp_all
private lemma opt_exists {α : Type} (t : Finset α) (h : t.card≤1) : ∃ a : Option α, a.toFinset=t := by
  rcases Nat.eq_zero_or_pos t.card with h₀|h₀
  · exact ⟨none,(Finset.card_eq_zero.mp h₀).symm⟩
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (by omega : t.card=1)
    exact ⟨some x,hx.symm⟩

private lemma drawing (s n : ℕ) (b : Bool) (a : Selections s n b) :
    lastJoint s n (draw s n b a)=b ∧ strongIndependent s n (draw s n b a) ∧
    vertexCard s n (draw s n b a)=size s n b a := by
  induction n generalizing b with
  | zero =>
    cases b
    · exact ⟨rfl,by simpa [strongIndependent,draw,bit] using opt_le a,
        by simpa only [vertexCard,draw,bit,size,zero_add] using opt_card a⟩
    · exact ⟨rfl,by simp [strongIndependent,draw,bit],by simp [vertexCard,draw,bit,size]⟩
  | succ n ih =>
    cases b with
    | true =>
      obtain ⟨hl,hv,hw⟩ := ih false a
      exact ⟨rfl,by simpa [draw,strongIndependent,hl,bit] using hv,
        by simp [draw,vertexCard,hw,bit,size,Nat.add_comm]⟩
    | false =>
      obtain ⟨t,x⟩ := a
      cases x with
      | inl x =>
        obtain ⟨v,a⟩ := x
        obtain ⟨hl,hv,hw⟩ := ih false a
        exact ⟨rfl,by simp [draw,strongIndependent,hv,hl,bit,opt_le],
          by simp [draw,vertexCard,hw,bit,size,opt_card]; omega⟩
      | inr a =>
        obtain ⟨hl,hv,hw⟩ := ih true a
        exact ⟨rfl,by simp [draw,strongIndependent,hv,hl,bit,opt_le],
          by simp [draw,vertexCard,hw,bit,size,opt_card,Nat.add_comm]⟩

private lemma draw_inj (s n : ℕ) (b : Bool) : Function.Injective (draw s n b) := by
  induction n generalizing b with
  | zero =>
    cases b
    · exact fun _ _ h => opt_inj (congrArg Prod.snd h)
    · intro a b _; change Unit at a b; cases a; cases b; rfl
  | succ n ih =>
    cases b with
    | true => exact fun _ _ h => ih false (congrArg Prod.fst h)
    | false =>
      rintro ⟨t,x⟩ ⟨t',x'⟩ h
      cases x with
      | inl x =>
        obtain ⟨v,a⟩ := x
        cases x' with
        | inl x =>
          obtain ⟨v',a'⟩ := x
          obtain ⟨h₁,h₂,h₃⟩ : draw s n false a=draw s n false a' ∧ t.toFinset=t'.toFinset ∧ v.toFinset=v'.toFinset :=
            ⟨congrArg Prod.fst h,congrArg (fun z => z.2.2.1) h,congrArg (fun z => z.2.2.2) h⟩
          rw [opt_inj h₂,opt_inj h₃,ih false h₁]
        | inr a' =>
          have hh := congrArg (fun z => lastJoint s n z.1) h
          change lastJoint s n (draw s n false a)=lastJoint s n (draw s n true a') at hh
          rw [(drawing s n false a).1,(drawing s n true a').1] at hh
          contradiction
      | inr a =>
        cases x' with
        | inl x =>
          obtain ⟨v',a'⟩ := x
          have hh := congrArg (fun z => lastJoint s n z.1) h
          change lastJoint s n (draw s n true a)=lastJoint s n (draw s n false a') at hh
          rw [(drawing s n true a).1,(drawing s n false a').1] at hh
          contradiction
        | inr a' =>
          have ht : t.toFinset=t'.toFinset := congrArg (fun z => z.2.2.1) h
          rw [opt_inj ht,ih true (congrArg Prod.fst h)]

private lemma onto (s n : ℕ) (b : Bool) (raw : VertexSubset s n)
    (hv : strongIndependent s n raw) (hl : lastJoint s n raw=b) :
    ∃ a : Selections s n b, draw s n b a=raw := by
  induction n generalizing b with
  | zero =>
    obtain ⟨j,t⟩ := raw
    change j=b at hl
    subst b
    cases j
    · obtain ⟨a,ha⟩ := opt_exists t (by simpa [strongIndependent,bit] using hv)
      exact ⟨a,by change (false,a.toFinset)=(false,t); rw [ha]⟩
    · have ht : t=∅ := Finset.card_eq_zero.mp (by simpa [strongIndependent,bit] using hv)
      exact ⟨(),by rw [ht]; rfl⟩
  | succ n ih =>
    obtain ⟨old,j,t,v⟩ := raw
    change j=b at hl
    subst b
    obtain ⟨h₁,h₂,h₃⟩ := hv
    cases j with
    | true =>
      have ht : t=∅ := Finset.card_eq_zero.mp (by simpa [bit] using h₂)
      have hj : lastJoint s n old=false := by
        cases hh : lastJoint s n old <;> simp_all [bit]; omega
      have hv : v=∅ := Finset.card_eq_zero.mp (by simpa [hj,bit] using h₃)
      obtain ⟨a,ha⟩ := ih false old h₁ hj
      exact ⟨a,by simp [draw,ha,ht,hv]; rfl⟩
    | false =>
      obtain ⟨a',ha'⟩ := opt_exists t (by simpa [bit] using h₂)
      cases hj : lastJoint s n old with
      | false =>
        obtain ⟨a,ha⟩ := ih false old h₁ hj
        obtain ⟨v',hv'⟩ := opt_exists v (by simpa [bit,hj] using h₃)
        exact ⟨(a',.inl (v',a)),by simp [draw,ha,ha',hv']; rfl⟩
      | true =>
        obtain ⟨a,ha⟩ := ih true old h₁ hj
        have hv : v=∅ := Finset.card_eq_zero.mp (by simpa [hj,bit] using h₃)
        exact ⟨(a',.inr a),by simp [draw,ha,ha',hv]; rfl⟩

private def showSet (s n : ℕ) : StrongSets s n → VertexSubset s n :=
  Sum.elim (draw s n false) (draw s n true)
private lemma show_valid (s n : ℕ) (a : StrongSets s n) :
    strongIndependent s n (showSet s n a) ∧ vertexCard s n (showSet s n a)=cardinality s n a := by
  cases a with
  | inl a => exact (drawing s n false a).2
  | inr a => exact (drawing s n true a).2
private lemma show_inj (s n : ℕ) : Function.Injective (showSet s n) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (draw_inj s n false h)
    | inr b =>
      have hh := congrArg (lastJoint s n) h
      change lastJoint s n (draw s n false a)=lastJoint s n (draw s n true b) at hh
      rw [(drawing s n false a).1,(drawing s n true b).1] at hh
      contradiction
  | inr a =>
    cases b with
    | inl b =>
      have hh := congrArg (lastJoint s n) h
      change lastJoint s n (draw s n true a)=lastJoint s n (draw s n false b) at hh
      rw [(drawing s n true a).1,(drawing s n false b).1] at hh
      contradiction
    | inr b => exact congrArg Sum.inr (draw_inj s n true h)

theorem count_actual (s n k : ℕ) : count s n k=actualCount s n k := by
  classical
  let f (a : { a : StrongSets s n // cardinality s n a=k }) :
      {a : VertexSubset s n // strongIndependent s n a ∧ vertexCard s n a=k} :=
    ⟨showSet s n a.1,(show_valid s n a.1).1,(show_valid s n a.1).2.trans a.2⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (show_inj s n (congrArg Subtype.val h))
  have hsur : Function.Surjective f := by
    rintro ⟨raw,hv,hk⟩
    obtain ⟨t,ht⟩ : ∃ t : StrongSets s n, showSet s n t=raw := by
      cases h : lastJoint s n raw with
      | false =>
        obtain ⟨a,ha⟩ := onto s n false raw hv h
        exact ⟨.inl a,ha⟩
      | true =>
        obtain ⟨a,ha⟩ := onto s n true raw hv h
        exact ⟨.inr a,ha⟩
    have he := (show_valid s n t).2
    rw [ht] at he
    exact ⟨⟨t,he.symm.trans hk⟩,Subtype.ext ht⟩
  simpa [count,actualCount,Nat.card_eq_fintype_card] using Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩)

/-- The coefficients are the exact numbers of strong independent vertex
subsets of the indicated sizes. The uniformity is `ell`. -/
theorem actual_independence_coeff (ell n k : ℕ) :
    (independentPoly (ell-1) n).coeff k = (actualCount (ell-1) n k : ℝ) := by
  rw [coeff_counts,count_actual]

/-- Every complex zero of the enumerating polynomial of the hypercomb
of uniformity `ell` is strictly within 60 degrees of the negative real axis. -/
theorem actual_zero_sector (ell n : ℕ) (hell : 3 ≤ ell) (z : ℂ)
    (hz : aeval z (independentPoly (ell-1) n)=0) : InSector z :=
  zeros_in_sector (ell-1) n (by omega) z hz

/-- For every nonempty uniform linear hypercomb of uniformity at least
three, the independence sequence is strictly log-concave at every interior
index. Its degree is exactly `2*n+1`. -/
theorem actual_strict_log_concave (ell n k : ℕ) (hell : 3 ≤ ell) (hn : 1 ≤ n)
    (hk : k+1 < 2*n+1) :
    actualCount (ell-1) n k * actualCount (ell-1) n (k+2) <
      actualCount (ell-1) n (k+1)^2 := by
  simpa only [←count_actual] using strict_counts (ell-1) n k (by omega) hn hk

/-- The monotonicity question of Galvin and Sharpe: once the actual
counts stop increasing, all later adjacent comparisons through the top
degree are nonincreasing. -/
theorem no_later_rise (ell n i j : ℕ) (hell : 3 ≤ ell) (hn : 1 ≤ n)
    (hij : i ≤ j) (hj : j < 2*n+1)
    (hstep : actualCount (ell-1) n (i+1) ≤ actualCount (ell-1) n i) :
    actualCount (ell-1) n (j+1) ≤ actualCount (ell-1) n j := by
  induction j, hij using Nat.le_induction with
  | base => exact hstep
  | succ j _ ih =>
    have h₁ := ih (by omega)
    by_contra! h₂
    have hh := Nat.mul_le_mul h₁ h₂.le
    rw [←sq] at hh
    exact (not_le_of_gt (actual_strict_log_concave ell n j hell hn (by omega))) hh

/-- An actual peak index for the strong independent-set sequence.
Every adjacent comparison before this peak is strict. -/
theorem actual_unimodal (ell n : ℕ) (hell : 3 ≤ ell) (hn : 1 ≤ n) :
    ∃ m ≤ 2*n+1,
      (∀ j < m, actualCount (ell-1) n j < actualCount (ell-1) n (j+1)) ∧
      (∀ j, m ≤ j → j < 2*n+1 →
        actualCount (ell-1) n (j+1) ≤ actualCount (ell-1) n j) := by
  classical
  let P (j : ℕ) := 2*n+1 ≤ j ∨ actualCount (ell-1) n (j+1) ≤ actualCount (ell-1) n j
  have htop : P (2*n+1) := Or.inl le_rfl
  have hex : ∃ j, P j := ⟨_,htop⟩
  refine ⟨Nat.find hex,Nat.find_min' hex htop,?_,?_⟩
  · intro j hj
    exact lt_of_not_ge (fun hh => Nat.find_min hex hj (Or.inr hh))
  · intro j hj hj'
    rcases Nat.find_spec hex with h | h
    · omega
    · exact no_later_rise ell n _ j hell hn hj hj' h


end Hypercomb

theorem OMA.solution : type_of% @OMA.S_galvin_sharpe_hypercombs_all_lengths.main := by
  intro ell n hell hn
  obtain ⟨m, _, hbefore, hafter⟩ := Hypercomb.actual_unimodal ell n hell hn
  refine ⟨m, fun j hj => (hbefore j hj).le, ?_⟩
  intro j hj
  by_cases hbound : j < 2*n+1
  · exact hafter j hj hbound
  · have hdeg := Hypercomb.independence_degree (ell-1) n (by omega) hn
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt
      (p := Hypercomb.independentPoly (ell-1) n) (n := j+1) (by omega)
    rw [Hypercomb.actual_independence_coeff ell n (j+1)] at hc
    have hzero : OMA.S_galvin_sharpe_hypercombs_all_lengths.actualCount (ell-1) n (j+1) = 0 := by exact_mod_cast hc
    rw [hzero]
    exact Nat.zero_le _
