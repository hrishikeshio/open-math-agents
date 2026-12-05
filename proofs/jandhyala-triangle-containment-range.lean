import OMAStatements.S_jandhyala_triangle_containment_range
import Mathlib

/-! Integral calculation (through `g_small`) by Vamshi Jandhyala,
reproduced from the file below at its pinned version under the MIT license.
https://github.com/jvvk/mathematics/blob/f52fbecf065ff886db58cd2d6d1a3c9e25c2e336/smallest-enclosing-copy/lean/EnclosingCopy/Enclosing/Triangle.lean
The sorted reduction, the sharp range and uniqueness, and the passage to
arbitrary side order are by Hrishikesh Huilgolkar, with AI assistance. -/

/-
MIT License

Copyright (c) 2026 Vamshi Jandhyala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.S_jandhyala_triangle_containment_range

namespace Enclosing

open intervalIntegral Real

/-- `Ψ(x) = ∫₀ˣ f`. -/
noncomputable def Psi (x : ℝ) : ℝ := ∫ w in (0 : ℝ)..x, fpos w

/-- `Φ(x) = ∫₀ˣ Ψ`. -/
noncomputable def Phi (x : ℝ) : ℝ := ∫ w in (0 : ℝ)..x, Psi w

lemma fpos_cont : Continuous fpos := by unfold fpos; fun_prop

lemma fpos_even (x : ℝ) : fpos (-x) = fpos x := by simp [fpos]

lemma Psi_cont : Continuous Psi := by
  unfold Psi
  exact continuous_primitive (fun a b => fpos_cont.intervalIntegrable a b) 0

lemma Psi_odd (x : ℝ) : Psi (-x) = -Psi x := by
  unfold Psi
  rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
  simp only [fpos_even, neg_zero]
  rw [intervalIntegral.integral_symm]

lemma Phi_even (x : ℝ) : Phi (-x) = Phi x := by
  unfold Phi
  rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
  simp only [Psi_odd, neg_zero, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_symm, neg_neg]

/-- `∫_a^b f = Ψ(b) - Ψ(a)`. -/
lemma integral_fpos (a b : ℝ) : ∫ w in a..b, fpos w = Psi b - Psi a := by
  unfold Psi
  rw [intervalIntegral.integral_interval_sub_left (fpos_cont.intervalIntegrable _ _)
    (fpos_cont.intervalIntegrable _ _)]

/-- `∫_a^b Ψ = Φ(b) - Φ(a)`. -/
lemma integral_Psi (a b : ℝ) : ∫ w in a..b, Psi w = Phi b - Phi a := by
  unfold Phi
  rw [intervalIntegral.integral_interval_sub_left (Psi_cont.intervalIntegrable _ _)
    (Psi_cont.intervalIntegrable _ _)]

/-- **Closed form of `g`.** -/
theorem g_closed {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gfun α β = (Phi (α + β) - Phi (α - β)) / (2 * α * β) := by
  unfold gfun
  -- inner integral over `v`: substitute `w = α u + β v`
  have inner : ∀ u : ℝ, ∫ v in (-1 : ℝ)..1, fpos (α * u + β * v)
      = (Psi (α * u + β) - Psi (α * u + -β)) / β := by
    intro u
    have := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) fpos hβ.ne' (α * u)
    simp only [smul_eq_mul] at this
    rw [show (fun v => fpos (α * u + β * v)) = fun v => fpos (β * v + α * u) by
      funext v; ring_nf, this, integral_fpos]
    rw [show β * -1 + α * u = α * u + -β by ring, show β * 1 + α * u = α * u + β by ring]
    field_simp
  simp_rw [inner]
  -- outer integral over `u`
  have hsub : ∀ c : ℝ, ∫ u in (-1 : ℝ)..1, Psi (α * u + c) = (Phi (α + c) - Phi (-α + c)) / α := by
    intro c
    have := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) Psi hα.ne' c
    simp only [smul_eq_mul] at this
    rw [this, integral_Psi, show α * -1 + c = -α + c by ring, show α * 1 + c = α + c by ring]
    field_simp
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (f := fun u => Psi (α * u + β)) (g := fun u => Psi (α * u + -β))
    ((Psi_cont.comp (by fun_prop : Continuous fun u : ℝ => α * u + β)).intervalIntegrable _ _)
    ((Psi_cont.comp (by fun_prop : Continuous fun u : ℝ => α * u + -β)).intervalIntegrable _ _)]
  · rw [hsub β, hsub (-β)]
    have e1 : Phi (-α + -β) = Phi (α + β) := by rw [← Phi_even]; ring_nf
    have e2 : Phi (-α + β) = Phi (α - β) := by rw [← Phi_even]; ring_nf
    rw [e1, e2, show α + -β = α - β by ring]
    field_simp
    ring

/-! ### Evaluating `Ψ` and `Φ` -/

lemma fpos_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : fpos x = 1 - x ^ 2 := by
  unfold fpos
  apply max_eq_right
  nlinarith [abs_nonneg x, sq_abs x]

lemma fpos_of_one_le {x : ℝ} (hx : 1 ≤ x) : fpos x = 0 := by
  unfold fpos; apply max_eq_left; nlinarith

lemma Psi_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Psi x = x - x ^ 3 / 3 := by
  unfold Psi
  rw [intervalIntegral.integral_congr (g := fun w => 1 - w ^ 2) fun w hw => by
    rw [Set.uIcc_of_le h0] at hw
    exact fpos_of_abs_le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable _ _)]
  simp [integral_pow]
  ring

lemma Psi_one : Psi 1 = 2 / 3 := by rw [Psi_of_mem zero_le_one le_rfl]; norm_num

lemma Psi_of_one_le {x : ℝ} (hx : 1 ≤ x) : Psi x = 2 / 3 := by
  have h := integral_fpos 1 x
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun w hw => by
    rw [Set.uIcc_of_le hx] at hw; exact fpos_of_one_le hw.1] at h
  simp at h
  linarith [Psi_one]

lemma Phi_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Phi x = x ^ 2 / 2 - x ^ 4 / 12 := by
  unfold Phi
  rw [intervalIntegral.integral_congr (g := fun w => w - w ^ 3 / 3) fun w hw => by
    rw [Set.uIcc_of_le h0] at hw; exact Psi_of_mem hw.1 (hw.2.trans h1)]
  rw [intervalIntegral.integral_sub intervalIntegrable_id
    (((continuous_pow 3).div_const 3).intervalIntegrable _ _), intervalIntegral.integral_div]
  simp [integral_pow, integral_id]
  ring

lemma Phi_of_one_le {x : ℝ} (hx : 1 ≤ x) : Phi x = 2 * x / 3 - 1 / 4 := by
  have h := integral_Psi 1 x
  rw [intervalIntegral.integral_congr (g := fun _ => (2 / 3 : ℝ)) fun w hw => by
    rw [Set.uIcc_of_le hx] at hw; exact Psi_of_one_le hw.1] at h
  rw [Phi_of_mem zero_le_one le_rfl] at h
  simp at h
  linarith

/-- The obtuse or right case: if `α + β ≤ 1` the positive part is inactive. -/
theorem g_small {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α + β ≤ 1) :
    gfun α β = 1 - (α ^ 2 + β ^ 2) / 3 := by
  rw [g_closed hα hβ, Phi_of_mem (by linarith) h]
  rcases le_total β α with hab | hab
  · rw [Phi_of_mem (by linarith) (by linarith)]
    field_simp; ring
  · rw [← Phi_even, Phi_of_mem (by linarith) (by linarith)]
    field_simp; ring

end Enclosing


/-!
# Optimizing Jandhyala's squared-side probability formula

Hrishikesh Huilgolkar. The variables are squared side lengths in increasing order.
The positive Heron polynomial excludes degenerate triangles.
-/

namespace TriangleBounds

noncomputable section

def heron (a b c : ℝ) := 2*(a*b+b*c+c*a)-a^2-b^2-c^2
def acute (a b c : ℝ) := 1/3 - (heron a b c)^2 / (48*a*b*c*(a+b+c))
def obtuse (a b c : ℝ) := (3*c^2+a^2+b^2)/(6*c*(a+b+c))
def formula (a b c : ℝ) := if c ≤ a+b then acute a b c else obtuse a b c

theorem squared_side_criterion {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    0 < heron (x^2) (y^2) (z^2) ↔ z < x+y := by
  have hi : heron (x^2) (y^2) (z^2) =
      ((x+y+z)*(-x+y+z)*(x-y+z))*(x+y-z) := by unfold heron; ring
  have h : 0 < (x+y+z)*(-x+y+z)*(x-y+z) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [hi, mul_pos_iff_of_pos_left h]
  constructor <;> intro h1 <;> linarith

private theorem acute_gap (u x y : ℝ) :
    let a := u+y
    let b := u+y+x
    let c := u+2*y+x
    3*a*b*c*(a+b+c) - (heron a b c)^2 =
      5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
      21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by
  dsimp [heron]; ring

theorem acute_bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ a+b) (hH : 0 < heron a b c) :
    13/48 ≤ acute a b c ∧ acute a b c < 1/3 := by
  let u := a+b-c
  let x := b-a
  let y := c-b
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have gap := acute_gap u x y
  dsimp only at gap
  rw [show u+y=a by dsimp [u,y]; ring, show a+x=b by dsimp [x]; ring,
    show u+2*y+x=c by dsimp [u,y,x]; ring] at gap
  have hp : 0 ≤ 3*a*b*c*(a+b+c) - (heron a b c)^2 := by rw [gap]; positivity
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc' : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < 48*a*b*c*(a+b+c) := by positivity
  unfold acute
  constructor
  · have h : (heron a b c)^2/(48*a*b*c*(a+b+c)) ≤ 1/16 :=
      (div_le_iff₀ hd).2 (by nlinarith only [hp])
    linarith
  · exact sub_lt_self _ (div_pos (sq_pos_of_pos hH) hd)

theorem obtuse_bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : a+b ≤ c) (hH : 0 < heron a b c) :
    13/48 < obtuse a b c ∧ obtuse a b c < 25/72 := by
  let x := a+b
  let z := c-x
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc' : 0 < c := lt_of_lt_of_le hb hbc
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : 0 ≤ z := by dsimp [z,x]; linarith
  have hH' : heron a b c = 4*a*b-z^2 := by dsimp [heron,z,x]; ring
  have hzx : z < x := by
    by_contra! hge
    have hs := mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ z+x by positivity)
    rw [hH'] at hH
    dsimp [x] at hs
    nlinarith only [hs, hH, sq_nonneg (a-b)]
  have low : 8*(3*c^2+a^2+b^2)-13*c*(a+b+c) =
      2*x^2+9*x*z+11*z^2+4*(a-b)^2 := by dsimp [x,z]; ring
  have high : 25*c*(a+b+c)-12*(3*c^2+a^2+b^2) =
      (x-z)*(2*x+5*z)+6*heron a b c := by dsimp [x,z,heron]; ring
  have hl : 0 < 8*(3*c^2+a^2+b^2)-13*c*(a+b+c) := by rw [low]; positivity
  have hh : 0 < 25*c*(a+b+c)-12*(3*c^2+a^2+b^2) := by
    rw [high]
    have : 0 < x-z := sub_pos.mpr hzx
    positivity
  have hd : 0 < 6*c*(a+b+c) := by positivity
  unfold obtuse
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith only [hl]
  · apply (div_lt_iff₀ hd).2
    nlinarith only [hh]

theorem bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hH : 0 < heron a b c) : formula a b c ∈ Set.Ico (13/48) (25/72) := by
  unfold formula
  split_ifs with h
  · obtain ⟨hl,hu⟩ := acute_bounds ha hab hbc h hH
    exact ⟨hl, lt_trans hu (by norm_num)⟩
  · obtain ⟨hl,hu⟩ := obtuse_bounds ha hab hbc (le_of_not_ge h) hH
    exact ⟨hl.le,hu⟩

private theorem acute_cont : ContinuousOn (acute 1 1) (Set.Icc 1 2) := by
  unfold acute heron
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    positivity

private theorem obtuse_cont : ContinuousOn (obtuse 1 1) (Set.Icc 2 4) := by
  unfold obtuse
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    positivity

theorem exact_range (p : ℝ) :
    (∃ a b c : ℝ, 0<a ∧ a≤b ∧ b≤c ∧ 0<heron a b c ∧ formula a b c=p) ↔
    p ∈ Set.Ico (13/48) (25/72) := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,hH,rfl⟩
    exact bounds ha hab hbc hH
  · rintro ⟨hl,hu⟩
    have hiso (c : ℝ) : heron 1 1 c = c*(4-c) := by unfold heron; ring
    by_cases hm : p ≤ 7/24
    · have hi : p ∈ Set.Icc (acute 1 1 1) (acute 1 1 2) := by
        norm_num [acute,heron]; exact ⟨hl,hm⟩
      obtain ⟨c,hc,hp⟩ := intermediate_value_Icc (by norm_num) acute_cont hi
      refine ⟨1,1,c,by norm_num,le_rfl,hc.1,?_,?_⟩
      · rw [hiso]
        exact mul_pos (by linarith [hc.1]) (by linarith [hc.2])
      · rw [formula,if_pos (by linarith [hc.2])]
        exact hp
    · have hi : p ∈ Set.Icc (obtuse 1 1 2) (obtuse 1 1 4) := by
        norm_num [obtuse]; exact ⟨le_of_not_ge hm,hu.le⟩
      obtain ⟨c,hc,hp⟩ := intermediate_value_Icc (by norm_num) obtuse_cont hi
      have hlt : c < 4 := lt_of_le_of_ne hc.2 (by
        rintro rfl; norm_num [obtuse] at hp; linarith)
      have hgt : 2 < c := lt_of_le_of_ne hc.1 (by
        rintro rfl; norm_num [obtuse] at hp; linarith)
      refine ⟨1,1,c,by norm_num,le_rfl,by linarith,?_,?_⟩
      · rw [hiso]; exact mul_pos (by linarith) (by linarith)
      · rw [formula,if_neg (by linarith)]
        exact hp


theorem minimal_iff_equilateral {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hH : 0 < heron a b c) : formula a b c = 13/48 ↔ a=b ∧ b=c := by
  have hb : 0 < b := ha.trans_le hab
  have hc' : 0 < c := hb.trans_le hbc
  constructor
  · intro he
    by_cases hc : c ≤ a+b
    · rw [formula,if_pos hc,acute] at he
      have hd : (48*a*b*c*(a+b+c)) ≠ 0 := by positivity
      field_simp [hd] at he
      let u := a+b-c
      let x := b-a
      let y := c-b
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have gap := acute_gap u x y
      dsimp only at gap
      rw [show u+y=a by dsimp [u,y]; ring, show a+x=b by dsimp [x]; ring,
        show u+2*y+x=c by dsimp [u,y,x]; ring] at gap
      have hz : 3*a*b*c*(a+b+c) - (heron a b c)^2 = 0 := by nlinarith only [he]
      rw [hz] at gap
      have hcb : c=b := by
        by_contra hne
        have : 0 < y := sub_pos.mpr (lt_of_le_of_ne hbc (Ne.symm hne))
        have : 0 < 5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
            21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by positivity
        linarith only [gap,this]
      refine ⟨?_,hcb.symm⟩
      by_contra hne
      have hx' : 0 < x := sub_pos.mpr (lt_of_le_of_ne hab hne)
      have hu' : 0 < u := by dsimp [u]; linarith
      have : 0 < 5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
          21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by positivity
      linarith only [gap,this]
    · rw [formula, if_neg hc] at he
      exact False.elim ((obtuse_bounds ha hab hbc (le_of_not_ge hc) hH).1.ne' he)
  · rintro ⟨rfl,rfl⟩
    rw [formula,if_pos (by linarith)]
    unfold acute heron
    field_simp
    ring

end
end TriangleBounds


/-!
# The triangle probability in sorted squared-side coordinates

Hrishikesh Huilgolkar. The imported module is the upstream author's
formalization of Corollary 2, including its integral and antiderivative.
This file derives the two rational expressions used in the range argument.
-/

namespace TriangleRange

open Enclosing

/-- The variables are squared side lengths in increasing order. -/
noncomputable def formula (a b c : ℝ) : ℝ :=
  if c ≤ a+b then
    1/3 - (2*(a*b+b*c+c*a)-a^2-b^2-c^2)^2/(48*a*b*c*(a+b+c))
  else
    (3*c^2+a^2+b^2)/(6*c*(a+b+c))

/-- On the straddling interval, the two endpoints use different branches of Φ. -/
private theorem g_straddles {x y z : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z)
    (hsum : z ≤ x+y) (hdiff : y-x ≤ z) :
    gfun (x/z) (y/z) =
      ((2*((x+y)/z)/3-1/4) - (((y-x)/z)^2/2-((y-x)/z)^4/12)) /
      (2*(x/z)*(y/z)) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [g_closed (div_pos hx hz) (div_pos hy hz), ← add_div,
    show x/z-y/z = -((y-x)/z) by ring, Phi_even,
    Phi_of_one_le ((one_le_div hz).2 hsum),
    Phi_of_mem (div_nonneg (sub_nonneg.mpr hxy) hz.le) ((div_le_one hz).2 hdiff)]

/-- When both absolute endpoints exceed one, the two linear branches cancel. -/
private theorem g_wide {x y z : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hdiff : z ≤ y-x) :
    gfun (x/z) (y/z) = 2*z/(3*y) := by
  have hy : 0 < y := by linarith
  rw [g_closed (div_pos hx hz) (div_pos hy hz), ← add_div,
    show x/z-y/z = -((y-x)/z) by ring, Phi_even,
    Phi_of_one_le ((one_le_div hz).2 (by linarith : z ≤ x+y)),
    Phi_of_one_le ((one_le_div hz).2 hdiff)]
  field_simp
  ring

/-- The two-branch value is the upstream integral for all positive sorted inputs.
The triangle inequality for the unsquared lengths is unnecessary for this identity. -/
theorem ptri_eq_formula {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Enclosing.ptri a b c = formula a b c := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hsum : 0 < a+b+c := by positivity
  by_cases h : c ≤ a+b
  · rw [formula, if_pos h, ptri,
      g_straddles hb hbc ha (by linarith) (by linarith),
      g_straddles ha (hab.trans hbc) hb (by linarith) (by linarith),
      g_straddles ha hab hc h (by linarith)]
    field_simp
    ring
  · rw [formula, if_neg h, ptri,
      g_wide hb ha (by linarith : a ≤ c-b),
      g_wide ha hb (by linarith : b ≤ c-a),
      g_small (div_pos ha hc) (div_pos hb hc)
        (by rw [← add_div, div_le_one hc]; linarith)]
    field_simp
    ring

end TriangleRange



/-! Hrishikesh Huilgolkar. Conjecture 4 using Jandhyala's own `Enclosing.ptri`. -/

namespace TriangleResult

open TriangleRange TriangleBounds

/-- Every genuine triangle can be described by listing its side lengths in increasing order.
The last strict inequality below is then exactly the triangle inequality. -/
theorem containment_probability_range (p : ℝ) :
    (∃ x y z : ℝ, 0<x ∧ x≤y ∧ y≤z ∧ z<x+y ∧ Enclosing.ptri (x^2) (y^2) (z^2)=p) ↔
    p ∈ Set.Ico (13/48) (25/72) := by
  rw [← exact_range]
  constructor
  · rintro ⟨x,y,z,hx,hxy,hyz,ht,hp⟩
    have hy : 0<y := hx.trans_le hxy
    have hab : x^2≤y^2 := pow_le_pow_left₀ hx.le hxy _
    have hbc : y^2≤z^2 := pow_le_pow_left₀ hy.le hyz _
    have ha : 0<x^2 := sq_pos_of_pos hx
    refine ⟨x^2,y^2,z^2,ha,hab,hbc,(squared_side_criterion hx hxy hyz).2 ht,?_⟩
    exact (ptri_eq_formula ha hab hbc).symm.trans hp
  · rintro ⟨a,b,c,ha,hab,hbc,hH,hp⟩
    have hb := ha.trans_le hab
    have hc := hb.trans_le hbc
    have hx := Real.sqrt_pos.2 ha
    have hxy := Real.sqrt_le_sqrt hab
    have hyz := Real.sqrt_le_sqrt hbc
    refine ⟨a.sqrt,b.sqrt,c.sqrt,hx,hxy,hyz,?_,?_⟩
    · apply (squared_side_criterion hx hxy hyz).1
      simpa [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le] using hH
    · simpa [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le] using
        (ptri_eq_formula ha hab hbc).trans hp

theorem unique_minimizer {x y z : ℝ} (hx : 0<x) (hxy : x≤y) (hyz : y≤z) (ht : z<x+y) :
    Enclosing.ptri (x^2) (y^2) (z^2)=13/48 ↔ x=y ∧ y=z := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have hab := pow_le_pow_left₀ hx.le hxy 2
  have hbc := pow_le_pow_left₀ hy.le hyz 2
  rw [ptri_eq_formula (sq_pos_of_pos hx) hab hbc]
  change TriangleBounds.formula (x^2) (y^2) (z^2) = 13/48 ↔ x=y ∧ y=z
  rw [minimal_iff_equilateral
    (sq_pos_of_pos hx) hab hbc ((squared_side_criterion hx hxy hyz).2 ht)]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(sq_eq_sq₀ hx.le hy.le).1 h1, (sq_eq_sq₀ hy.le hz.le).1 h2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩


end TriangleResult

namespace TriangleResult
open OMA.S_jandhyala_triangle_containment_range

private theorem kernel_swap {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    Enclosing.gfun u v = Enclosing.gfun v u := by
  rw [Enclosing.g_closed hu hv, Enclosing.g_closed hv hu,
    show v-u= -(u-v) by ring, Enclosing.Phi_even,add_comm v u]
  congr 1
  ring

private theorem swap_first {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Enclosing.ptri a b c=Enclosing.ptri b a c := by
  unfold Enclosing.ptri
  rw [kernel_swap (div_pos ha hc) (div_pos hb hc)]
  ring

private theorem swap_last {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Enclosing.ptri a b c=Enclosing.ptri a c b := by
  unfold Enclosing.ptri
  rw [kernel_swap (div_pos hb ha) (div_pos hc ha)]
  ring

private def sharp (x y z : ℝ) : Prop :=
  probability x y z ∈ Set.Ico (13/48) (25/72) ∧
    (probability x y z=13/48 ↔ x=y ∧ y=z)

private theorem sharp_swap_first {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    sharp x y z ↔ sharp y x z := by
  simp only [sharp,probability,swap_first (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)]
  apply and_congr_right
  intro _
  apply iff_congr Iff.rfl
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

private theorem sharp_swap_last {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    sharp x y z ↔ sharp x z y := by
  simp only [sharp,probability,swap_last (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hz)]
  apply and_congr_right
  intro _
  apply iff_congr Iff.rfl
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

private theorem sorted_sharp {x y z : ℝ} (hx : 0<x) (xy : x≤y) (yz : y≤z) (tr : z<x+y) :
    sharp x y z :=
  ⟨(containment_probability_range _).mp ⟨x,y,z,hx,xy,yz,tr,rfl⟩,
    unique_minimizer hx xy yz tr⟩

private theorem min_first_sharp {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (xy : x≤y) (xz : x≤z) (t₁ : y<x+z) (t₂ : z<x+y) : sharp x y z := by
  rcases le_total y z with yz|zy
  · exact sorted_sharp hx xy yz t₂
  · exact (sharp_swap_last hx hy hz).mpr (sorted_sharp hx xz zy t₁)

private theorem full_sharp (x y z : ℝ) (h : TriangleSides x y z) : sharp x y z := by
  obtain ⟨hx,hy,hz,tx,ty,tz⟩ := h
  rcases le_total x y with xy|yx
  · rcases le_total x z with xz|zx
    · exact min_first_sharp hx hy hz xy xz ty tz
    · apply (sharp_swap_last hx hy hz).mpr
      apply (sharp_swap_first hx hz hy).mpr
      exact min_first_sharp hz hx hy zx (zx.trans xy) (by linarith) (by linarith)
  · rcases le_total y z with yz|zy
    · exact (sharp_swap_first hx hy hz).mpr (min_first_sharp hy hx hz yx yz tx (by linarith))
    · apply (sharp_swap_last hx hy hz).mpr
      apply (sharp_swap_first hx hz hy).mpr
      exact min_first_sharp hz hx hy (zy.trans yx) zy (by linarith) (by linarith)

theorem arbitrary_sides_range (p : ℝ) :
    (∃ x y z : ℝ,TriangleSides x y z ∧ probability x y z=p) ↔ p ∈ Set.Ico (13/48) (25/72) := by
  constructor
  · rintro ⟨x,y,z,h,rfl⟩
    exact (full_sharp x y z h).1
  · intro hp
    obtain ⟨x,y,z,hx,xy,yz,tr,eq⟩ := (containment_probability_range p).mpr hp
    exact ⟨x,y,z,⟨hx,by linarith,by linarith,by linarith,by linarith,tr⟩,eq⟩

theorem arbitrary_sides_unique_minimizer (x y z : ℝ) (h : TriangleSides x y z) :
    probability x y z=13/48 ↔ x=y ∧ y=z := (full_sharp x y z h).2

end TriangleResult

end OMA.S_jandhyala_triangle_containment_range

theorem OMA.solution : type_of% @OMA.S_jandhyala_triangle_containment_range.main :=
  ⟨OMA.S_jandhyala_triangle_containment_range.TriangleResult.arbitrary_sides_range,
   OMA.S_jandhyala_triangle_containment_range.TriangleResult.arbitrary_sides_unique_minimizer⟩

