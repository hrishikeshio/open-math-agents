import OMAStatements.S_barred_permutation_diagonal_a137550
import Mathlib

/-!
# A137550 and MathOverflow 516096

Hrishikesh Huilgolkar. A permutation is stored by the position of each
letter. Thus π x < π y says that x occurs before y. The witnesses for a
312 must give the full five-letter pattern 31542.
https://mathoverflow.net/questions/516096/recurrent-coefficients-with-a137550-on-a-main-diagonal
https://oeis.org/A137550
-/

namespace BarredPermutationDiagonal
open Finset
open scoped Classical

def Avoids {α β : Type*} [LinearOrder α] [LinearOrder β] (pos : α → β) : Prop :=
  ∀ x y z, y < z → z < x → pos x < pos y → pos y < pos z →
    ∃ u v, x < v ∧ v < u ∧ pos y < pos u ∧ pos u < pos v ∧ pos v < pos z

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Valid (n : ℕ) := {π : Perm n // Avoids π}
noncomputable def count (n : ℕ) : ℕ := Fintype.card (Valid n)

private lemma avoids_refl (n : ℕ) : Avoids (Equiv.refl (Fin n)) := by
  intro x y z hy hz hxy _
  exact False.elim (not_lt_of_ge (hy.trans hz).le hxy)

private def boundary {n : ℕ} (π : Perm n) (s : Fin n) : Prop :=
  (∃ b, s<b ∧ π b<π s) ∧
    ∀ x y, s<x → x<y → π x<π y

private lemma boundary_unique {n : ℕ} {π : Perm n} {s t : Fin n}
    (hs : boundary π s) (ht : boundary π t) : s=t := by
  rcases lt_trichotomy s t with h | h | h
  · obtain ⟨v,hv,hp⟩ := ht.1
    exact False.elim ((hs.2 _ _ h hv).not_gt hp)
  · exact h
  · obtain ⟨v,hv,hp⟩ := hs.1
    exact False.elim ((ht.2 _ _ h hv).not_gt hp)

private lemma has_boundary {n : ℕ} (π : Perm n) (h : π ≠ Equiv.refl _) :
    ∃ s, boundary π s := by
  let S : Finset (Fin n) := univ.filter (fun s => ∃ b, s<b ∧ π b<π s)
  have hn : S.Nonempty := by
    by_contra! hh
    have hmono : StrictMono π := by
      intro a b hab
      rcases lt_trichotomy (π a) (π b) with ht | he | ht
      · exact ht
      · exact False.elim (hab.ne (π.injective he))
      · have hm : a∈S := by simp [S]; exact ⟨b,hab,ht⟩
        simp [hh] at hm
    apply h
    exact Equiv.ext (fun i => congrFun hmono.eq_id i)
  refine ⟨S.max' hn, ?_, ?_⟩
  · simpa [S] using S.max'_mem hn
  · intro x y hx hxy
    by_contra! h'
    have hh : π y < π x := lt_of_le_of_ne h' (fun he => hxy.ne (π.injective he).symm)
    have mem : x∈S := by simp [S]; exact ⟨y,hxy,hh⟩
    exact hx.not_ge (S.le_max' x mem)

private def prefixGood {n : ℕ} (π : Perm n) (cut : Fin n) : Prop :=
  ∀ x y z, π z<cut → y<z → z<x → π x<π y → π y<π z →
    ∃ u v, x<v ∧ v<u ∧ π y<π u ∧ π u<π v ∧ π v<π z

private def lowDecreases {n : ℕ} (π : Perm n) (s cut : Fin n) : Prop :=
  ∀ a b, a<b → b ≤ s → cut ≤ π a → cut ≤ π b → π b<π a

private lemma boundary_before {n : ℕ} {π : Perm n} {s t : Fin n}
    (hb : boundary π s) (ht : t.val=s.val+1) : π t<π s := by
  obtain ⟨b,hsb,hps⟩ := hb.1
  have hle : t≤b := by omega
  rcases eq_or_lt_of_le hle with he | he
  · simpa [he] using hps
  · exact (hb.2 t b (by omega) he).trans hps

private lemma high_after {n : ℕ} {π : Perm n} {s t x : Fin n}
    (hb : boundary π s) (ht : t.val=s.val+1) (hx : s<x) : π t≤π x := by
  rcases eq_or_lt_of_le (show t≤x by omega) with he | he
  · simp [he]
  · exact (hb.2 t x (by omega) he).le

/-- At the highest inverted letter s, all high letters form one increasing
subsequence. The remaining suffix letters must decrease. These two facts make
all triples crossing the cut harmless precisely when its prefix is valid. -/
private theorem split_iff {n : ℕ} {π : Perm n} {s t : Fin n}
    (hb : boundary π s) (ht : t.val=s.val+1) :
    Avoids π ↔ prefixGood π (π t) ∧ lowDecreases π s (π t) := by
  have hts := boundary_before hb ht
  constructor
  · intro h
    refine ⟨fun x y z _ => h x y z, ?_⟩
    intro a b hab hbs hta htb
    rcases lt_trichotomy (π b) (π a) with hba | he | hba
    · exact hba
    · exact False.elim (hab.ne (π.injective he).symm)
    · have htt : π t<π a := lt_of_le_of_ne hta (fun he => by
          have := π.injective he; omega)
      obtain ⟨u,v,htv,hvu,_,huv,_⟩ := h t a b hab (by omega) htt hba
      exact False.elim ((hb.2 v u (by omega) hvu).not_gt huv)
  · rintro ⟨hpre,hlo⟩ x y z hyz hzx hxy hy
    by_cases hpz : π z<π t
    · exact hpre _ _ _ hpz hyz hzx hxy hy
    have hzs : z ≤ s := by
      by_contra! hz
      exact (hb.2 z x hz hzx).not_gt (hxy.trans hy)
    have hpy : π y<π t := by
      by_contra! hty
      exact (hlo _ _ hyz hzs hty (le_of_not_gt hpz)).not_gt hy
    have hxs : x<s := by
      rcases lt_trichotomy x s with h | h | h
      · exact h
      · exact False.elim (hts.not_gt (by simpa [h] using hxy.trans hpy))
      · exact False.elim ((high_after hb ht h).not_gt (hxy.trans hpy))
    exact ⟨t,s,hxs,by omega,hpy,hts,
      hlo z s (hzx.trans hxs) le_rfl (le_of_not_gt hpz) hts.le⟩

section Glue

private def rest {α : Type*} [Fintype α] [DecidableEq α] (a b : Finset α) := univ \ (a ∪ b)

private lemma mem_rest {α : Type*} [Fintype α] [DecidableEq α] {a b : Finset α} {x : α} :
    x ∈ rest a b ↔ x ∉ a ∧ x ∉ b := by simp [rest, not_or]

private def place {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {a l : Finset α} {u b : Finset β} (f : a ≃ u) (g : l ≃ b)
    (h : rest a l ≃ rest u b) (x : α) : β :=
  if ha : x∈a then f ⟨x,ha⟩ else if hl : x∈l then g ⟨x,hl⟩
    else h ⟨x,mem_rest.mpr ⟨ha,hl⟩⟩

private lemma inverse_place {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {a l : Finset α} {u b : Finset β} (_dal : Disjoint a l) (dub : Disjoint u b)
    (f : a ≃ u) (g : l ≃ b) (h : rest a l ≃ rest u b) (x : α) :
    place f.symm g.symm h.symm (place f g h x) = x := by
  by_cases ha : x∈a
  · have hu := (f ⟨x,ha⟩).property
    simp [place,ha,hu]
  · by_cases hl : x∈l
    · have hb := (g ⟨x,hl⟩).property
      have hu := Finset.disjoint_right.mp dub hb
      simp [place,ha,hl,hu,hb]
    · have hr := (h ⟨x,mem_rest.mpr ⟨ha,hl⟩⟩).property
      obtain ⟨hu,hb⟩ := mem_rest.mp hr
      simp [place,ha,hl,hu,hb]

private def glue {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {a l : Finset α} {u b : Finset β} (dal : Disjoint a l) (dub : Disjoint u b)
    (f : a ≃ u) (g : l ≃ b) (h : rest a l ≃ rest u b) : α ≃ β where
  toFun := place f g h
  invFun := place f.symm g.symm h.symm
  left_inv := inverse_place dal dub f g h
  right_inv := inverse_place dub dal f.symm g.symm h.symm

private noncomputable def increasing {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Finset α) (b : Finset β) (h : b.card = a.card) : a ≃o b :=
  (a.orderIsoOfFin rfl).symm.trans (b.orderIsoOfFin h)

private noncomputable def decreasing {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Finset α) (b : Finset β) (h : b.card = a.card) : a ≃ b :=
  (a.orderIsoOfFin rfl).symm.toEquiv.trans
    (Fin.revPerm.trans (b.orderIsoOfFin h).toEquiv)

private lemma decreasing_strict {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Finset α) (b : Finset β) (h : b.card = a.card) : StrictAnti (decreasing a b h) := by
  intro i j hij
  apply (b.orderIsoOfFin h).strictMono
  exact Fin.rev_lt_rev.mpr ((a.orderIsoOfFin rfl).symm.strictMono hij)

private lemma unique_inc {α β : Type*} [LinearOrder α] [LinearOrder β] [Finite α]
    (f : α ≃o β) (g : α → β) (hg : StrictMono g) : ∀ x, f x = g x := by
  intro x
  have e := (f.symm.strictMono.comp hg).eq_id
  have h := congrFun e x
  simpa using congrArg f h.symm

private lemma unique_dec {α β : Type*} [LinearOrder α] [LinearOrder β] [Finite α]
    (f : α ≃ β) (hf : StrictAnti f) (g : α → β) (hg : StrictAnti g) : ∀ x, f x = g x := by
  have hi : StrictAnti f.symm := by
    intro a b hab
    rcases lt_trichotomy (f.symm b) (f.symm a) with h | h | h
    · exact h
    · exact False.elim (hab.ne (f.symm.injective h).symm)
    · have := hf h
      simp at this
      exact False.elim (hab.not_gt this)
  intro x
  have h := congrFun (hi.comp hg).eq_id x
  simpa using congrArg f h.symm

end Glue

section Frames

private lemma avoid_in {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (e : α ≃o β) (f : β → γ) : Avoids (fun x => f (e x)) ↔ Avoids f := by
  constructor
  · intro h x y z hy hz hxy hyz
    obtain ⟨u,v,hx,hv,h1,h2,h3⟩ := h (e.symm x) (e.symm y) (e.symm z)
      (e.symm.strictMono hy) (e.symm.strictMono hz) (by simpa) (by simpa)
    exact ⟨e u,e v,by simpa using e.strictMono hx,e.strictMono hv,by simpa using h1,h2,by simpa using h3⟩
  · intro h x y z hy hz hxy hyz
    obtain ⟨u,v,hx,hv,h1,h2,h3⟩ := h (e x) (e y) (e z) (e.strictMono hy) (e.strictMono hz) hxy hyz
    exact ⟨e.symm u,e.symm v,by simpa using e.symm.strictMono hx,e.symm.strictMono hv,
      by simpa using h1,by simpa using h2,by simpa using h3⟩

private lemma avoid_out {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (e : β ↪o γ) (f : α → β) : Avoids (fun x => e (f x)) ↔ Avoids f := by
  simp only [Avoids,OrderEmbedding.lt_iff_lt]

private lemma prefix_iff {n : ℕ} (π : Perm n) (p : Fin n) (a : Finset (Fin n))
    (ha : ∀ x, x∈a ↔ π x<p) :
    prefixGood π p ↔ Avoids (fun x : a => π x) := by
  constructor
  · intro h x y z hy hz hxy hyz
    have hp := (ha z).mp z.property
    obtain ⟨u,v,hu,hv,h1,h2,h3⟩ := h x y z hp hy hz hxy hyz
    exact ⟨⟨u,(ha _).mpr ((h2.trans h3).trans hp)⟩,⟨v,(ha _).mpr (h3.trans hp)⟩,
      hu,hv,h1,h2,h3⟩
  · intro h x y z hp hy hz hxy hyz
    obtain ⟨u,v,hu,hv,h1,h2,h3⟩ := h
      ⟨x,(ha x).mpr ((hxy.trans hyz).trans hp)⟩
      ⟨y,(ha y).mpr (hyz.trans hp)⟩ ⟨z,(ha z).mpr hp⟩ hy hz hxy hyz
    exact ⟨u,v,hu,hv,h1,h2,h3⟩

private structure Frame (n : ℕ) where
  s : Fin n
  room : s.val+1<n
  cut : Fin n
  a : Finset (Fin n)
  b : Finset (Fin n)
  ac : a.card = cut.val
  ab : a ⊆ Iio s
  bb : b ⊆ Ioi cut
  bc : b.card + cut.val = s.val+1

private theorem Frame.same_fields {n : ℕ} {F G : Frame n}
    (hs : F.s=G.s) (hc : F.cut=G.cut) (ha : F.a=G.a) (hb : F.b=G.b) : F=G := by
  cases F
  cases G
  simp_all

namespace Frame
variable {n : ℕ} (F : Frame n)

private def t : Fin n := ⟨F.s.val+1,F.room⟩
private def low := Iic F.s \ F.a
private def front := Iio F.cut
private def high := rest F.a F.low
private def highPos := rest F.front F.b

private lemma low_mem (x : Fin n) : x∈F.low ↔ x ≤ F.s ∧ x∉F.a := by simp [low]
private lemma high_mem (x : Fin n) : x∈F.high ↔ F.s<x := by
  simp only [high,mem_rest,low_mem]
  have h := fun h => (Finset.mem_Iio.mp (F.ab h) : x<F.s)
  grind
private lemma highPos_mem (x : Fin n) : x∈F.highPos ↔ F.cut ≤ x ∧ x∉F.b := by
  simp [highPos, mem_rest, front]
private lemma front_card : F.front.card=F.cut.val := Fin.card_Iio _
private lemma low_card : F.low.card=F.b.card := by
  have h : F.a ⊆ Iic F.s := fun x hx => mem_Iic.mpr (mem_Iio.mp (F.ab hx)).le
  rw [low,card_sdiff_of_subset h, Fin.card_Iic,F.ac]
  have := F.bc
  omega
private lemma hlDisjoint : Disjoint F.a F.low := by
  apply disjoint_left.mpr
  intro x hx h
  exact ((F.low_mem x).mp h).2 hx
private lemma fbDisjoint : Disjoint F.front F.b := by
  apply disjoint_left.mpr
  intro x hx h
  exact (Finset.mem_Iio.mp hx).not_gt (Finset.mem_Ioi.mp (F.bb h))
private lemma high_card : F.highPos.card=F.high.card := by
  simp only [high,highPos,rest,card_sdiff_of_subset (Finset.subset_univ _),
    card_union_of_disjoint F.hlDisjoint,card_union_of_disjoint F.fbDisjoint,
    F.front_card,F.low_card,F.ac]

private noncomputable def eFront (v : Perm F.cut.val) : F.a ≃ F.front :=
  (F.a.orderIsoOfFin F.ac).symm.toEquiv.trans (v.trans (F.front.orderIsoOfFin F.front_card).toEquiv)

private noncomputable def eLow : F.low ≃ F.b := decreasing F.low F.b F.low_card.symm
private noncomputable def eHigh : F.high ≃o F.highPos := increasing F.high F.highPos F.high_card

private noncomputable def build (v : Perm F.cut.val) : Perm n :=
  glue F.hlDisjoint F.fbDisjoint (F.eFront v) F.eLow F.eHigh.toEquiv

private lemma build_front (v : Perm F.cut.val) (x : F.a) :
    F.build v x = F.eFront v x := by
  change place (F.eFront v) F.eLow F.eHigh.toEquiv x = _
  simp [place,x.property]
private lemma build_low (v : Perm F.cut.val) (x : F.low) :
    F.build v x = F.eLow x := by
  have h := ((F.low_mem x).mp x.property).2
  change place (F.eFront v) F.eLow F.eHigh.toEquiv x = _
  simp [place,h,x.property]
private lemma build_high (v : Perm F.cut.val) (x : F.high) :
    F.build v x = F.eHigh x := by
  obtain ⟨ha,hl⟩ := mem_rest.mp x.property
  change place (F.eFront v) F.eLow F.eHigh.toEquiv x = _
  simp [place,ha,hl]
  rfl

private lemma front_recovers (v : Perm F.cut.val) (x : Fin n) :
    x∈F.a ↔ F.build v x<F.cut := by
  by_cases h : x∈F.a
  · rw [F.build_front v ⟨x,h⟩]; exact iff_of_true h (mem_Iio.mp (F.eFront v ⟨x,h⟩).property)
  · by_cases hl : x∈F.low
    · rw [F.build_low v ⟨x,hl⟩]
      exact iff_of_false h ((Finset.mem_Ioi.mp (F.bb (F.eLow ⟨x,hl⟩).property)).not_gt)
    · let z : F.high := ⟨x,mem_rest.mpr ⟨h,hl⟩⟩
      rw [F.build_high v z]
      exact iff_of_false h ((F.highPos_mem _).mp (F.eHigh z).property).1.not_gt

private lemma build_t (v : Perm F.cut.val) : F.build v F.t = F.cut := by
  let t' : F.high := ⟨F.t,(F.high_mem _).mpr (show F.s.val<F.s.val+1 by omega)⟩
  let c' : F.highPos := ⟨F.cut,(F.highPos_mem _).mpr
    ⟨le_rfl,fun h => (Finset.mem_Ioi.mp (F.bb h)).false⟩⟩
  have min1 (x : F.high) : t' ≤ x := by
    have h := (F.high_mem _).mp x.property
    change F.s.val+1 ≤ x.val.val; omega
  have min2 (x : F.highPos) : c' ≤ x := ((F.highPos_mem _).mp x.property).1
  have h := F.eHigh.monotone (min1 (F.eHigh.symm c'))
  rw [F.eHigh.apply_symm_apply] at h
  exact (F.build_high v t').trans (congrArg Subtype.val (le_antisymm h (min2 _)))

private lemma build_boundary (v : Perm F.cut.val) : boundary (F.build v) F.s := by
  constructor
  · have hs : F.s∈F.low := (F.low_mem _).mpr ⟨le_rfl,fun h => (Finset.mem_Iio.mp (F.ab h)).false⟩
    refine ⟨F.t,show F.s.val<F.s.val+1 by omega,?_⟩
    rw [F.build_t, F.build_low v ⟨F.s,hs⟩]
    exact Finset.mem_Ioi.mp (F.bb (F.eLow ⟨_,hs⟩).property)
  · intro x y hx hxy
    let a : F.high := ⟨x,(F.high_mem _).mpr hx⟩
    let b : F.high := ⟨y,(F.high_mem _).mpr (hx.trans hxy)⟩
    rw [F.build_high v a,F.build_high v b]
    exact F.eHigh.strictMono (show a<b from hxy)

private lemma build_valid (v : Valid F.cut.val) : Avoids (F.build v.val) := by
  rw [split_iff (F.build_boundary v.val) (rfl : F.t.val=F.s.val+1), F.build_t]
  constructor
  · rw [prefix_iff _ _ _ (F.front_recovers v.val)]
    have h (x : F.a) := F.build_front v.val x
    simp_rw [h]
    have hv := (avoid_out (F.front.orderIsoOfFin F.front_card).toOrderEmbedding v.val).mpr v.property
    have hv' := (avoid_out (OrderEmbedding.subtype (fun x => x∈F.front)) _).mpr hv
    exact (avoid_in (F.a.orderIsoOfFin F.ac).symm _).mpr hv'
  · intro a b hab hbs hca hcb
    let u : F.low := ⟨a,(F.low_mem _).mpr ⟨hab.le.trans hbs,fun h => hca.not_gt ((F.front_recovers _ _).mp h)⟩⟩
    let w : F.low := ⟨b,(F.low_mem _).mpr ⟨hbs,fun h => hcb.not_gt ((F.front_recovers _ _).mp h)⟩⟩
    rw [F.build_low v.val u,F.build_low v.val w]
    exact decreasing_strict F.low F.b F.low_card.symm (show u<w from hab)

private lemma low_recovers (v : Perm F.cut.val) (x : Fin n) :
    x∈F.low ↔ F.build v x∈F.b := by
  by_cases h : x∈F.low
  · rw [F.build_low v ⟨x,h⟩]; exact iff_of_true h (F.eLow ⟨x,h⟩).property
  · by_cases ha : x∈F.a
    · rw [F.build_front v ⟨x,ha⟩]
      exact iff_of_false h (disjoint_left.mp F.fbDisjoint (F.eFront v ⟨x,ha⟩).property)
    · let z : F.high := ⟨x,mem_rest.mpr ⟨ha,h⟩⟩
      rw [F.build_high v z]
      exact iff_of_false h ((F.highPos_mem _).mp (F.eHigh z).property).2

private lemma build_injective : Function.Injective F.build := by
  intro v w h
  apply Equiv.ext
  intro i
  let a := F.a.orderIsoOfFin F.ac i
  have h1 := F.build_front v a
  have h2 := F.build_front w a
  rw [h] at h1
  have eq : F.eFront v a = F.eFront w a := Subtype.ext (h1.symm.trans h2)
  simpa [eFront,a] using eq

/-- The two monotone tail bijections are forced. -/
private lemma realization (π : Perm n) (hp : Avoids π) (hs : boundary π F.s)
    (ht : π F.t = F.cut) (ha : ∀ x, x∈F.a ↔ π x<F.cut)
    (hb : ∀ x, x∈F.low ↔ π x∈F.b) : ∃ v : Valid F.cut.val, F.build v.val = π := by
  let e : F.a ≃ F.front := π.subtypeEquiv (fun x => (ha x).trans mem_Iio.symm)
  let vi : Perm F.cut.val := (F.a.orderIsoOfFin F.ac).toEquiv.trans
    (e.trans (F.front.orderIsoOfFin F.front_card).symm.toEquiv)
  have hpart := (split_iff hs (rfl : F.t.val=F.s.val+1)).mp hp
  rw [ht] at hpart
  have pr := (prefix_iff π F.cut F.a ha).mp hpart.1
  have vf : Avoids vi := by
    have r : Avoids (fun x : F.a => e x) :=
      (avoid_out (OrderEmbedding.subtype (fun x => x∈F.front)) e).mp pr
    have t := (avoid_in (F.a.orderIsoOfFin F.ac) e).mpr r
    exact (avoid_out (F.front.orderIsoOfFin F.front_card).symm.toOrderEmbedding _).mpr t
  refine ⟨⟨vi,vf⟩, Equiv.ext (fun x => ?_)⟩
  by_cases xa : x∈F.a
  · rw [F.build_front vi ⟨x,xa⟩]
    simp [eFront,vi,e]
  by_cases xl : x∈F.low
  · let g (a : F.low) : F.b := ⟨π a,(hb a).mp a.property⟩
    have hg : StrictAnti g := by
      intro y z hyz
      apply hpart.2 _ _ hyz ((F.low_mem _).mp z.property).1
      · exact le_of_not_gt (mt (ha _).mpr ((F.low_mem _).mp y.property).2)
      · exact le_of_not_gt (mt (ha _).mpr ((F.low_mem _).mp z.property).2)
    rw [F.build_low vi ⟨x,xl⟩]
    exact congrArg Subtype.val (unique_dec F.eLow (decreasing_strict _ _ _) g hg ⟨x,xl⟩)
  · let g (a : F.high) : F.highPos := ⟨π a,(F.highPos_mem _).mpr
      ⟨le_of_not_gt (mt (ha _).mpr (mem_rest.mp a.property).1),
       mt (hb _).mpr (mem_rest.mp a.property).2⟩⟩
    have hg : StrictMono g := fun y z hyz => hs.2 _ _ ((F.high_mem _).mp y.property) hyz
    let a : F.high := ⟨x,mem_rest.mpr ⟨xa,xl⟩⟩
    rw [F.build_high vi a]
    exact congrArg Subtype.val (unique_inc F.eHigh g hg a)

end Frame

private lemma realize_frame {n : ℕ} (π : Perm n) (hv : Avoids π)
    (hn : π ≠ Equiv.refl _) : ∃ (F : Frame n) (v : Valid F.cut.val), F.build v.val = π := by
  obtain ⟨s,hs⟩ := has_boundary π hn
  obtain ⟨w,hsw,_⟩ := hs.1
  let t : Fin n := ⟨s.val+1,by omega⟩
  let p := π t
  have hts : p<π s := boundary_before hs (rfl : t.val=s.val+1)
  let A := (Iio p).map π.symm.toEmbedding
  have ha (x) : x∈A ↔ π x<p := by simp [A,Finset.mem_map_equiv]
  have ab : A ⊆ Iio s := by
    intro x hx
    have px := (ha x).mp hx
    rcases lt_trichotomy x s with hh | hh | hh
    · exact mem_Iio.mpr hh
    · subst x; exact False.elim (hts.not_gt px)
    · exact False.elim ((high_after hs (rfl : t.val=s.val+1) hh).not_gt px)
  have ac : A.card = p.val := by simp [A,Fin.card_Iio]
  let L := Iic s \ A
  let B := L.map π.toEmbedding
  have hb (x) : x∈L ↔ π x∈B := by simp [B]
  have bb : B ⊆ Ioi p := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hxs,hxa⟩ := mem_sdiff.mp hx
    have hcut := mt (ha x).mpr hxa
    apply mem_Ioi.mpr
    apply lt_of_le_of_ne (le_of_not_gt hcut)
    intro eq
    have eq' : t=x := π.injective eq
    have := mem_Iic.mp hxs
    have ht : t.val=s.val+1 := rfl
    omega
  have bc : B.card + p.val = s.val+1 := by
    have sub : A⊆Iic s := fun x hx => mem_Iic.mpr (mem_Iio.mp (ab hx)).le
    have hc := Finset.card_le_card sub
    simp only [Fin.card_Iic,ac] at hc
    simp [B,L,card_sdiff_of_subset sub,Fin.card_Iic,ac,hc]
  let F : Frame n := ⟨s, t.isLt, p, A, B, ac, ab, bb, bc⟩
  obtain ⟨v,eq⟩ := F.realization π hv hs rfl ha hb
  exact ⟨F,v,eq⟩

private lemma frame_eq_of_build_eq {n : ℕ} (F G : Frame n) (v : Perm F.cut.val)
    (w : Perm G.cut.val) (h : F.build v = G.build w) : F=G := by
  have hs := F.build_boundary v
  rw [h] at hs
  have st := boundary_unique hs (G.build_boundary w)
  have tt : F.t=G.t := Fin.ext (by simp [Frame.t,st])
  have pp : F.cut=G.cut := by
    rw [←F.build_t v, ←G.build_t w,h,tt]
  have aa : F.a=G.a := by
    ext x
    rw [F.front_recovers v,G.front_recovers w,h,pp]
  have ll : F.low=G.low := by simp [Frame.low,st,aa]
  have bb : F.b=G.b := by
    ext y
    obtain ⟨x,rfl⟩ := (G.build w).surjective y
    have h1 := F.low_recovers v x
    rw [h,ll] at h1
    exact h1.symm.trans (G.low_recovers w x)
  exact Frame.same_fields st pp aa bb

end Frames

section CountFrames

private abbrev Records (n : ℕ) := Σ F : Frame n, Valid F.cut.val

private noncomputable def read (n : ℕ) : Unit ⊕ Records n → Valid n
  | .inl _ => ⟨Equiv.refl _,avoids_refl n⟩
  | .inr ⟨F,v⟩ => ⟨F.build v.val,F.build_valid v⟩

private lemma not_refl {n : ℕ} (F : Frame n) (v : Valid F.cut.val) :
    F.build v.val ≠ Equiv.refl _ := by
  intro h
  obtain ⟨z,hz,hp⟩ := (F.build_boundary v.val).1
  rw [h] at hp
  exact hz.not_gt hp

private noncomputable def decompose (n : ℕ) : Unit ⊕ Records n ≃ Valid n :=
  Equiv.ofBijective (read n) (by
    constructor
    · intro x y eq
      rcases x with ⟨⟩ | ⟨F,v⟩ <;> rcases y with ⟨⟩ | ⟨G,w⟩
      · rfl
      · exact False.elim (not_refl G w (congrArg Subtype.val eq).symm)
      · exact False.elim (not_refl F v (congrArg Subtype.val eq))
      · have h : F.build v.val=G.build w.val := congrArg Subtype.val eq
        obtain rfl := frame_eq_of_build_eq F G _ _ h
        obtain rfl : v=w := Subtype.ext (F.build_injective h)
        rfl
    · intro ⟨π,hp⟩
      by_cases h : π=Equiv.refl _
      · exact ⟨.inl (),Subtype.ext h.symm⟩
      · obtain ⟨F,v,he⟩ := realize_frame π hp h
        exact ⟨.inr ⟨F,v⟩,Subtype.ext he⟩)

private def splitIndex {N : ℕ} (k : Fin (N+1)) (l : Fin (N-k.val)) : Fin (N+1) :=
  ⟨k.val+l.val,by omega⟩
private abbrev Pick {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) := ↥(s.powersetCard r)
private abbrev Params (N : ℕ) := Σ k : Fin (N+1), Σ l : Fin (N-k.val),
  Pick (Iio (splitIndex k l)) k.val × Pick (Ioi k) (l.val+1) × Valid k.val

private def makeFrame {N : ℕ} (k : Fin (N+1)) (l : Fin (N-k.val))
    (a : Pick (Iio (splitIndex k l)) k.val) (b : Pick (Ioi k) (l.val+1)) : Frame (N+1) where
  s := splitIndex k l
  cut := k
  a := a.val
  b := b.val
  room := by dsimp [splitIndex]; omega
  ac := (mem_powersetCard.mp a.property).2
  ab := (mem_powersetCard.mp a.property).1
  bb := (mem_powersetCard.mp b.property).1
  bc := by rw [(mem_powersetCard.mp b.property).2]; dsimp [splitIndex]; omega

private def pack {N : ℕ} : Params N → Records (N+1)
  | ⟨k,l,a,b,v⟩ => ⟨makeFrame k l a b,v⟩

private noncomputable def paramsEquiv (N : ℕ) : Params N ≃ Records (N+1) :=
  Equiv.ofBijective pack (by
    constructor
    · rintro ⟨k,l,a,b,v⟩ ⟨k',l',a',b',v'⟩ eq
      have he : makeFrame k l a b = makeFrame k' l' a' b' := congrArg Sigma.fst eq
      have hcut : k=k' := congrArg Frame.cut he
      subst k'
      have hs : k.val+l.val = k.val+l'.val := congrArg (fun F => (Frame.s F).val) he
      obtain rfl : l=l' := Fin.ext (by omega)
      obtain rfl : a=a' := Subtype.ext (congrArg Frame.a he)
      obtain rfl : b=b' := Subtype.ext (congrArg Frame.b he)
      have hv : v=v' := by
        change @Sigma.mk (Frame (N+1)) (fun F => Valid F.cut.val) (makeFrame k l a b) v =
          @Sigma.mk (Frame (N+1)) (fun F => Valid F.cut.val) (makeFrame k l a b) v' at eq
        exact sigma_mk_injective (β:=fun F : Frame (N+1) => Valid F.cut.val)
          (i:=makeFrame k l a b) eq
      subst v'; rfl
    · rintro ⟨F,v⟩
      have hle := Finset.card_le_card F.ab
      rw [F.ac,Fin.card_Iio] at hle
      let l : Fin (N-F.cut.val) := ⟨F.s.val-F.cut.val,by have := F.room; omega⟩
      have hs : splitIndex F.cut l = F.s := Fin.ext (by dsimp [splitIndex,l]; omega)
      let a : Pick (Iio (splitIndex F.cut l)) F.cut.val :=
        ⟨F.a,mem_powersetCard.mpr ⟨by rw [hs]; exact F.ab,F.ac⟩⟩
      let b : Pick (Ioi F.cut) (l.val+1) :=
        ⟨F.b,mem_powersetCard.mpr ⟨F.bb,by have := F.bc; dsimp [l]; omega⟩⟩
      refine ⟨⟨F.cut,l,a,b,v⟩,?_⟩
      have hf : makeFrame _ _ a b=F := Frame.same_fields hs rfl rfl rfl
      exact Sigma.ext hf (by rfl))

/-- After the identity permutation, k is the size of the free prefix and
l+1 is the number of low letters in the tail. Both binomial coefficients
count actual choices of subsets. -/
theorem permutation_recurrence (N : ℕ) : count (N+1) =
    1 + ∑ k : Fin (N+1), ∑ l : Fin (N-k.val),
      ((k.val+l.val).choose k.val) * ((N-k.val).choose (l.val+1)) * count k.val := by
  let e := (Equiv.sumCongr (Equiv.refl Unit) (paramsEquiv N)).trans (decompose (N+1))
  unfold count
  simp only [←Nat.card_eq_fintype_card]
  rw [←Nat.card_congr e, Nat.card_sum]
  have cardPick (s : Finset (Fin (N+1))) (r : ℕ) :
      Nat.card (Pick s r) = s.card.choose r :=
    Nat.card_eq_fintype_card.trans ((Fintype.card_coe (s.powersetCard r)).trans (card_powersetCard r s))
  simp only [Nat.card_unique, Params, Nat.card_sigma, Nat.card_prod, cardPick,
    Fin.card_Iio,Fin.card_Ioi,splitIndex,mul_assoc]
  simp


end CountFrames

section Triangle

private lemma count_zero : count 0=1 := by
  let : Unique (Valid 0) := ⟨⟨⟨Equiv.refl _,avoids_refl _⟩⟩,fun x => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Fintype.card_unique

private abbrev PS := PowerSeries ℤ
private noncomputable def W : PS := (PowerSeries.mk 1 : PS) + 1

private lemma coeff_W_pow (k r : ℕ) : PowerSeries.coeff k (W^r) =
    (if k=0 then (1:ℤ) else 0) + ∑ l ∈ range r,
      ((k+l).choose k : ℤ) * r.choose (l+1) := by
  unfold W
  rw [add_pow, map_sum]
  have factor (i : ℕ) : PowerSeries.coeff k
      ((PowerSeries.mk 1 : PS)^i * 1^(r-i) * (r.choose i : PS)) =
        PowerSeries.coeff k ((PowerSeries.mk 1 : PS)^i) * (r.choose i : ℤ) := by
    rw [one_pow,mul_one,←map_natCast (PowerSeries.C (R:=ℤ)) (r.choose i), PowerSeries.coeff_mul_C]
  simp_rw [factor]
  rw [sum_range_succ']
  simp only [pow_zero,PowerSeries.coeff_one,Nat.choose_zero_right,Nat.cast_one,mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
  rw [Nat.add_comm i k,Nat.choose_symm_add (a:=k) (b:=i)]

private noncomputable def rows (n : ℕ) : PS :=
  ∑ k ∈ range (n+1), PowerSeries.C (count k : ℤ) * (PowerSeries.X * W)^(n-k)

private lemma rows_succ (n : ℕ) : rows (n+1) =
    PowerSeries.C (count (n+1) : ℤ) + (PowerSeries.X * W)*rows n := by
  unfold rows
  rw [sum_range_succ,add_comm]
  simp only [Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i=n-i+1 by have := mem_range.mp hi; omega,pow_succ]
  ring

private lemma source_recurrence_int (n : ℕ) : (count (n+1) : ℤ) =
    1+∑ k ∈ range (n+1), ∑ l ∈ range (n-k),
     ((k+l).choose k : ℤ) * ((n-k).choose (l+1)) * (count k : ℤ) := by
  have h := permutation_recurrence n
  have replace (k : Fin (n+1)) : (∑ l : Fin (n-k.val),
      ((k.val+l.val).choose k.val) * ((n-k.val).choose (l.val+1)) * count k.val) =
      ∑ l ∈ range (n-k.val),
      ((k.val+l).choose k.val) * ((n-k.val).choose (l+1)) * count k.val :=
    Fin.sum_univ_eq_sum_range (fun l : ℕ => (k.val+l).choose k.val *
      (n-k.val).choose (l+1) * count k.val) (n-k.val)
  simp_rw [replace] at h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ l∈range (n-k),
    (k+l).choose k * (n-k).choose (l+1) * count k) (n+1)] at h
  exact_mod_cast h

private theorem diagonal_count (n : ℕ) :
    PowerSeries.coeff n (rows n) = (count (n+1) : ℤ) := by
  unfold rows
  rw [map_sum, source_recurrence_int]
  have term (k : ℕ) (hk : k∈range (n+1)) :
    PowerSeries.coeff n (PowerSeries.C (count k:ℤ) * (PowerSeries.X * W)^(n-k)) =
      (if k=0 then (1:ℤ) else 0) +
        ∑ l∈range (n-k), ((k+l).choose k : ℤ)*((n-k).choose (l+1))*(count k:ℤ) := by
    have kn : k≤n := by have := mem_range.mp hk; omega
    rw [PowerSeries.coeff_C_mul,mul_pow]
    have hm := PowerSeries.coeff_X_pow_mul (W^(n-k)) (n-k) k
    rw [Nat.add_sub_of_le kn] at hm
    rw [hm, coeff_W_pow,mul_add,Finset.mul_sum]
    congr 1
    · by_cases h : k=0 <;> simp [h,count_zero]
    · apply sum_congr rfl
      intro i _
      ring
  rw [sum_congr rfl term, sum_add_distrib]
  simp

noncomputable def entry (n j : ℕ) : ℤ := PowerSeries.coeff j (rows n)

private lemma entry_zero (n : ℕ) : entry n 0 = count n := by
  cases n with
  | zero => simp [entry,rows]
  | succ n => simp [entry,rows_succ,PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma entry_one (n : ℕ) : entry (n+1) 1 = 2*entry n 0 := by
  unfold entry
  rw [rows_succ,map_add,mul_assoc,PowerSeries.coeff_succ_X_mul 0]
  rw [PowerSeries.coeff_C]
  simp [W, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma row_identity (n : ℕ) :
    (1-PowerSeries.X)*rows (n+1) =
      PowerSeries.C (count (n+1):ℤ)*(1-PowerSeries.X) +
        (2*PowerSeries.X-PowerSeries.X^2)*rows n := by
  rw [rows_succ]
  unfold W
  linear_combination (PowerSeries.X * rows n) * PowerSeries.mk_one_mul_one_sub_eq_one ℤ

private lemma entry_step (n j : ℕ) :
    entry (n+1) (j+2) = entry (n+1) (j+1) + 2*entry n (j+1) - entry n j := by
  have h := congrArg (PowerSeries.coeff (j+2)) (row_identity n)
  simp only [sub_mul,one_mul,mul_sub,mul_one,map_add,map_sub,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X,PowerSeries.coeff_C,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul] at h
  have hh : 2*PowerSeries.X*rows n = (PowerSeries.X*rows n)+(PowerSeries.X*rows n) := by ring
  simp [hh,PowerSeries.coeff_succ_X_mul] at h
  unfold entry
  omega

/-- The original one-based triangle has diagonal given by the cardinalities of
the barred-pattern avoiding permutations. These are precisely the four source
equations, restricted to cells of the triangle. -/
theorem question_516096 (T : ℕ → ℕ → ℤ)
    (base : T 1 1=1)
    (first : ∀ n, T (n+2) 1=T (n+1) (n+1))
    (second : ∀ n, T (n+2) 2=2*T (n+1) 1)
    (step : ∀ n j, j+3≤n+2 → T (n+2) (j+3)=T (n+2) (j+2)+
       2*T (n+1) (j+2)-T (n+1) (j+1)) (n : ℕ) :
    T (n+1) (n+1)=(count (n+1):ℤ) := by
  have agree (r : ℕ) : ∀ j, j≤r → T (r+1) (j+1)=entry r j := by
    induction r with
    | zero =>
      intro j hj
      obtain rfl : j=0 := by omega
      rw [base,entry_zero,count_zero]
      rfl
    | succ r ih =>
      intro j
      induction j using Nat.strong_induction_on with
      | h j lower =>
        intro hj
        cases j with
        | zero => rw [first,ih r le_rfl,entry_zero]; exact diagonal_count r
        | succ j =>
          cases j with
          | zero => rw [second,ih 0 (by omega),entry_one]
          | succ j =>
            rw [step r j (by omega),lower (j+1) (by omega) (by omega),
              ih (j+1) (by omega),ih j (by omega),entry_step]
  exact (agree n n le_rfl).trans (diagonal_count n)

/-- An independent zero-based construction of the source triangle, telescoping
the horizontal differences within each row. -/
def sourceTable : ℕ → ℕ → ℤ
  | 0, j => if j=0 then 1 else 0
  | n+1, 0 => sourceTable n n
  | n+1, j+1 => 2*sourceTable n j + ∑ i∈range j, sourceTable n i

theorem source_diagonal (n : ℕ) :
    sourceTable n n = (Fintype.card (Valid (n+1)) : ℤ) := by
  apply question_516096 (fun a b => sourceTable (a-1) (b-1))
  · rfl
  · intro r; rfl
  · intro r; simp [sourceTable]
  · intro r j _
    simp only [Nat.add_sub_cancel]
    change 2*sourceTable r (j+1) + ∑ i∈range (j+1), sourceTable r i =
      (2*sourceTable r j + ∑ i∈range j, sourceTable r i) +
      2*sourceTable r (j+1) - sourceTable r j
    rw [sum_range_succ]
    ring


end Triangle

/-- The same predicate in the conventional one-line notation, where the
permutation takes a position to its letter. -/
def OneLineAvoids {n : ℕ} (π : Perm n) : Prop :=
  ∀ i j k, i<j → j<k → π j<π k → π k<π i →
    ∃ u v, j<u ∧ u<v ∧ v<k ∧ π i<π v ∧ π v<π u

theorem oneLine_iff {n : ℕ} (π : Perm n) : OneLineAvoids π ↔ Avoids π.symm := by
  constructor
  · intro good x y z hyz hzx hxy hyz'
    obtain ⟨u,v,hju,huv,hvk,hiv,hvu⟩ :=
      good (π.symm x) (π.symm y) (π.symm z) hxy hyz' (by simpa using hyz) (by simpa using hzx)
    exact ⟨π u,π v,by simpa using hiv,hvu,by simpa using hju,by simpa using huv,by simpa using hvk⟩
  · intro good i j k hij hjk hyz hzx
    obtain ⟨u,v,hiv,hvu,hju,huv,hvk⟩ :=
      good (π i) (π j) (π k) hyz hzx (by simpa using hij) (by simpa using hjk)
    exact ⟨π.symm u,π.symm v,by simpa using hju,huv,by simpa using hvk,
      by simpa using hiv,by simpa using hvu⟩

/-- The source triangle is independently defined. The right-hand side is the
cardinality of the actual finite set of avoiding one-line permutations. -/
theorem source_diagonal_counts_permutations (n : ℕ) :
    sourceTable n n = (Fintype.card {π : Perm (n+1) // OneLineAvoids π} : ℤ) := by
  rw [source_diagonal]
  congr 1
  apply Fintype.card_congr
  exact ⟨fun v => ⟨v.val.symm,(oneLine_iff v.val.symm).mpr v.property⟩,
    fun v => ⟨v.val.symm,(oneLine_iff v.val).mp v.property⟩,fun _ => rfl,fun _ => rfl⟩


end BarredPermutationDiagonal

theorem OMA.solution : type_of% @OMA.S_barred_permutation_diagonal_a137550.main := by
  intro T hb h₁ h₂ hstep n
  exact (BarredPermutationDiagonal.question_516096 T hb h₁ h₂ hstep n).trans
    ((BarredPermutationDiagonal.source_diagonal n).symm.trans
     (BarredPermutationDiagonal.source_diagonal_counts_permutations n))
