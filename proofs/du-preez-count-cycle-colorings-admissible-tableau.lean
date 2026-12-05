import OMAStatements.S_du_preez_count_cycle_colorings_admissible_tableau
import Mathlib

/-! Hrishikesh Huilgolkar. See README.md for the question, sources and prior work. -/

/-! ## Spiral -/
section

/-! Construction 3.4 of Du Preez et al. Each colored column is in physical
top-to-bottom order; empty columns are allowed between occupied columns.
Hrishikesh Huilgolkar. -/

namespace TableauColoring

theorem zigzag_perm {X : Type*} (xs : List X) : (zigzag xs).Perm xs := by
  induction xs using zigzag.induct with
  | case1 => simp [zigzag]
  | case2 x xs ih =>
    rw [zigzag]
    simp only [List.unattach_reverse, List.unattach_attach] at ih
    exact (ih.trans xs.reverse_perm).cons x

theorem zigzag_map {X Y : Type*} (f : X → Y) (xs : List X) :
    zigzag (xs.map f) = (zigzag xs).map f := by
  induction xs using zigzag.induct with
  | case1 => simp [zigzag]
  | case2 x xs ih => simpa [zigzag] using congrArg (List.cons (f x)) ih

theorem parts_perm {X : Type*} (b : Bool) (xs : List X) :
    ((parts b xs).1 ++ (parts b xs).2).Perm xs := by
  unfold parts
  split
  · have he : xs.dropLast ++ xs.getLast?.toList = xs := by
      cases xs with
      | nil => rfl
      | cons x xs => simpa [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] using
          (List.dropLast_concat_getLast (List.cons_ne_nil x xs))
    exact ((zigzag_perm xs.dropLast).append_right xs.getLast?.toList).trans (List.Perm.of_eq he)
  · simpa using zigzag_perm xs

theorem parts_map {X Y : Type*} (f : X → Y) (b : Bool) (xs : List X) :
    parts b (xs.map f) = ((parts b xs).1.map f, (parts b xs).2.map f) := by
  simp only [parts, List.length_map]
  split <;> simp [zigzag_map, ← List.map_dropLast, List.getLast?_map, Option.toList_map]

theorem spiral_perm {X : Type*} (xss : List (List X)) :
    (spiral xss).Perm xss.flatten := by
  induction xss with
  | nil => simp [spiral]
  | cons xs xss ih =>
    let p := parts (!(spiral xss).isEmpty) xs
    change (p.1 ++ spiral xss ++ p.2).Perm (xs ++ xss.flatten)
    rw [List.append_assoc]
    exact (((List.perm_append_comm.append_left p.1).trans
      (by rw [← List.append_assoc]; exact (parts_perm _ xs).append ih)))

theorem spiral_map {X Y : Type*} (f : X → Y) (xss : List (List X)) :
    spiral (xss.map (List.map f)) = (spiral xss).map f := by
  induction xss with
  | nil => simp [spiral]
  | cons xs xss ih =>
    simp [spiral, ih, parts_map]

namespace Segment
variable {α : Type*} [DecidableEq α]

def accepts : Segment α → α → α → Prop
  | .empty, a, b => a = b
  | .trace i j p, a, b => p = true ∧ i = a ∧ j = b

theorem join_assoc (p q r : Segment α) : (p.join q).join r = p.join (q.join r) := by
  cases p <;> cases q <;> cases r <;> simp [join, Bool.and_assoc]

theorem ofList_append (xs ys : List (Arrow α)) :
    ofList (xs ++ ys) = (ofList xs).join (ofList ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, ih, join_assoc]

theorem active_ofList (xs : List (Arrow α)) : (ofList xs).active = !xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [ofList]; cases ofList xs <;> rfl

theorem accepts_ofList (xs : List (Arrow α)) (a b : α) :
    (ofList xs).accepts a b ↔ Flows a b xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change ((trace x.2 x.1 true).join (ofList xs)).accepts a b ↔
      x.2 = a ∧ Flows x.1 b xs
    rw [← ih]
    cases ofList xs <;> simp [join, accepts]
    aesop

theorem closed_ofList (xs : List (Arrow α)) : (ofList xs).closed = true ↔ Cyclic xs := by
  cases xs with
  | nil => simp [Cyclic, ofList, closed]
  | cons x xs =>
    simp only [Cyclic, List.cons_ne_nil, false_or, ← accepts_ofList]
    simp only [ofList]
    cases ofList xs <;> simp [join, accepts, closed, and_assoc] <;> aesop

omit [DecidableEq α] in
/-- Once inputs and the incoming label are fixed all outputs are forced. -/
theorem flows_unique {xs ys : List (Arrow α)} {a b c : α} (hx : Flows a b xs)
    (hy : Flows a c ys) (h : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  induction xs generalizing a ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      obtain ⟨hx₁,hx₂⟩ := hx
      obtain ⟨hy₁,hy₂⟩ := hy
      have hh : x = y := Prod.ext he (hx₁.trans hy₁.symm)
      subst y
      exact congrArg (List.cons x) (ih hx₂ hy₂ ht)

omit [DecidableEq α] in
theorem flows_last {xs : List (Arrow α)} {a b : α} (hx : Flows a b xs) :
    (xs.map Prod.fst).getLast? = some b ∨ xs = [] := by
  induction xs generalizing a with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    obtain ⟨_, ht⟩ := hx
    rcases ih ht with hh | rfl
    · cases xs with
      | nil => simp at hh
      | cons y ys => exact Or.inl (by simpa using hh)
    · exact Or.inl (by simpa [Flows] using ht)

omit [DecidableEq α] in
theorem cyclic_unique {xs ys : List (Arrow α)} (hx : Cyclic xs) (hy : Cyclic ys)
    (h : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  rcases hx with rfl | ⟨a, ha⟩
  · cases ys <;> simp_all
  rcases hy with rfl | ⟨b, hb⟩
  · cases xs <;> simp_all
  rcases flows_last ha with hx | rfl
  · rcases flows_last hb with hy | rfl
    · have hab : a = b := Option.some.inj (hx.symm.trans (h ▸ hy))
      subst b
      exact flows_unique ha hb h
    · cases xs <;> simp_all
  · cases ys <;> simp_all

end Segment
end TableauColoring

end

/-! ## ColoringSemantics -/
section

/-! A board stores physical columns of the reflected recording tableau.
The source definition is a coloring whose cyclic predecessor values produce
a standard tableau. The witness output is unique. Hrishikesh Huilgolkar. -/

namespace TableauColoring

variable {n k : ℕ}

theorem visits_map {X Y K : Type*} [DecidableEq K] (f : X → Y) (tag : Y → K)
    (c : K) (t : Board X) :
    visits tag c (project f t) = (visits (tag ∘ f) c t).map f := by
  unfold visits project
  rw [← spiral_map]
  simp only [List.map_map, Function.comp_def, List.filter_map]

theorem mem_visits {X K : Type*} [DecidableEq K] {tag : X → K} {c : K} {t : Board X} {x : X} :
    x ∈ visits tag c t ↔ x ∈ t.flatten ∧ tag x = c := by
  rw [visits, (spiral_perm _).mem_iff]
  simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and, List.mem_filter,
    decide_eq_true_eq]
  aesop

theorem inputs_arrows (c : Fin k) (t : Board (Site n k)) :
    (arrows c t).map Prod.fst = (visits Prod.snd c (project mark t)).map Prod.fst := by
  rw [visits_map]
  simp only [arrows, List.map_map]
  rfl

theorem arrows_determined {d : Fin k → ℕ} {t u : Board (Site n k)}
    (ht : Valid d t) (hu : Valid d u) (h : project mark t = project mark u) (c : Fin k) :
    arrows c t = arrows c u := by
  apply Segment.cyclic_unique (ht.2 c).2 (hu.2 c).2
  rw [inputs_arrows, inputs_arrows, h]

private theorem eq_of_map_eq {X K : Type*} (key : X → K) {xs ys : List X}
    (hm : xs.map key = ys.map key)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, key x = key y → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      obtain ⟨hxy, hh⟩ := List.cons.inj hm
      have he : x = y := h x (by simp) y (by simp) hxy
      subst y
      exact congrArg (List.cons x) (ih hh fun z hz w hw => h z (by simp [hz]) w (by simp [hw]))

/-- The ordinary output witness can be forgotten without changing the count.
The only shape-independent hypothesis needed is that input labels are distinct. -/
theorem unique_output {d : Fin k → ℕ} {t u : Board (Site n k)}
    (ht : Valid d t) (hu : Valid d u) (h : project mark t = project mark u)
    (hn : (u.flatten.map Site.input).Nodup) : t = u := by
  have hh (x : Site n k) (hx : x ∈ t.flatten) : x ∈ u.flatten := by
    have hxa : arrow x ∈ arrows x.color t :=
      List.mem_map.mpr ⟨x, mem_visits.mpr ⟨hx, rfl⟩, rfl⟩
    rw [arrows_determined ht hu h x.color] at hxa
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hxa
    obtain ⟨hy', hcol⟩ := mem_visits.mp hy
    have hyx : y = x := by
      cases x; cases y; simp_all [arrow]
    exact hyx ▸ hy'
  apply eq_of_map_eq (List.map mark) h
  intro xs hxs ys hys hxy
  apply eq_of_map_eq mark hxy
  intro x hx y hy he
  apply List.inj_on_of_nodup_map hn (hh x (List.mem_flatten.mpr ⟨xs, hxs, hx⟩))
    (List.mem_flatten.mpr ⟨ys, hys, hy⟩)
  exact congrArg Prod.fst he

/-- A one-site inverse spiral can only fix its input. -/
theorem singleton_fixed (x : Arrow (Fin n)) : Cyclic [x] ↔ x.2 = x.1 := by
  simp [Cyclic, Flows]
  exact eq_comm

end TableauColoring

end

/-! ## OutputPermutation -/
section

/-! The permutation requirement for the output tableau follows from the arrow
equations. It is unnecessary to enforce distinct output labels a second time. -/

namespace TableauColoring

private theorem flows_balance {A : Type*} {a b : A} {p : List (Arrow A)} (h : Flows a b p) :
    {a} + (p.map Prod.fst : Multiset A) = {b} + (p.map Prod.snd : Multiset A) := by
  induction p generalizing a with
  | nil =>
    change a = b at h
    simp [h]
  | cons x p ih =>
    obtain ⟨ha, hr⟩ := h
    change {a} + ({x.1} + (p.map Prod.fst : Multiset A)) =
      {b} + ({x.2} + (p.map Prod.snd : Multiset A))
    rw [ih hr, ha]
    ac_rfl

theorem cyclic_perm {A : Type*} {p : List (Arrow A)} (h : Cyclic p) :
    (p.map Prod.fst).Perm (p.map Prod.snd) := by
  rcases h with rfl | ⟨a, ha⟩
  · rfl
  · exact Multiset.coe_eq_coe.mp (add_left_cancel (flows_balance ha))

private theorem partition_labels {X K A : Type*} [DecidableEq K] [Fintype K] (tag : X → K)
    (label : X → A) (xs : List X) :
    ∑ c : K, ((xs.filter (fun x => decide (tag x = c))).map label : Multiset A) =
      (xs.map label : Multiset A) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    calc
      _ = ∑ c : K, ((if tag x = c then {label x} else 0) +
          (((xs.filter (fun y => decide (tag y = c))).map label : Multiset A))) := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : tag x = c <;> simp [hc]
      _ = _ := by rw [Finset.sum_add_distrib, ih]; simp

/-- A source-valid decorated board has exactly the same labels, with
multiplicities, before and after the inverse-arrow moves. -/
theorem output_permutation {n k : ℕ} {d : Fin k → ℕ} {t : Board (Site n k)} (h : Valid d t) :
    (t.flatten.map Site.output).Perm (t.flatten.map Site.input) := by
  apply Multiset.coe_eq_coe.mp
  rw [← partition_labels Site.color Site.output, ← partition_labels Site.color Site.input]
  apply Finset.sum_congr rfl
  intro c _
  apply Multiset.coe_eq_coe.mpr
  have hv : (visits Site.color c t).Perm (t.flatten.filter (fun x => decide (x.color = c))) := by
    rw [List.filter_flatten]
    exact spiral_perm _
  have hc := (cyclic_perm (h.2 c).2).symm
  simp only [arrows, List.map_map, Function.comp_def, arrow] at hc
  exact (hv.map Site.output).symm.trans (hc.trans (hv.map Site.input))

end TableauColoring


end

/-! ## TableauColoring -/
section

/-! A column transfer for Du Preez et al., Problem 6.9.
Hrishikesh Huilgolkar. -/

namespace TableauColoring

variable {n k : ℕ}

theorem arrows_rewrite (c : Fin k) (t : Board (Site n k)) :
    arrows c t = spiral (t.map (localArrows c)) := by
  unfold arrows visits
  rw [← spiral_map]
  simp only [List.map_map, Function.comp_def]
  rfl

theorem arrows_cons (c : Fin k) (col : List (Site n k)) (t : Board (Site n k)) :
    arrows c (col :: t) =
      let p := parts (!(arrows c t).isEmpty) (localArrows c col)
      p.1 ++ arrows c t ++ p.2 := by
  simp only [arrows_rewrite, List.map_cons, spiral]

theorem arrows_length_cons (c : Fin k) (col : List (Site n k)) (t : Board (Site n k)) :
    (arrows c (col :: t)).length = (localArrows c col).length + (arrows c t).length := by
  rw [arrows_cons]
  have hh := (parts_perm (!(arrows c t).isEmpty) (localArrows c col)).length_eq
  simp only [List.length_append] at *
  omega

def summarize (t : Board (Site n k)) : Frame n k :=
  { nearest := (visible t).head?
    ordered := standard (visible t)
    size := fun c => (arrows c t).length
    strand := fun c => Segment.ofList (arrows c t) }

theorem summarize_nil : summarize ([] : Board (Site n k)) = base n k := rfl

theorem summarize_cons (col : List (Site n k)) (t : Board (Site n k)) :
    summarize (col :: t) = advance col (summarize t) := by
  unfold advance summarize
  congr 1
  · funext c
    exact arrows_length_cons c col t
  · funext c
    simp only [arrows_cons, Segment.active_ofList, Segment.ofList_append]

theorem accept_iff (d : Fin k → ℕ) (t : Board (Site n k)) :
    accept d (summarize t) = true ↔ Valid d t := by
  unfold accept Valid
  rw [Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h c
    obtain ⟨hs, hc⟩ := (of_decide_eq_true h) c
    exact ⟨hs, (Segment.closed_ofList _).mp hc⟩
  · intro h
    apply decide_eq_true
    exact fun c => ⟨(h c).1, (Segment.closed_ofList _).mpr (h c).2⟩

private theorem tuples_cons_mem {X : Type*} [DecidableEq X] {s : Finset X}
    {ss : List (Finset X)} {x : X} {xs : List X} :
    x :: xs ∈ tuples (s :: ss) ↔ x ∈ s ∧ xs ∈ tuples ss := by
  simp [tuples]

private theorem sum_tuples_cons {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    (s : Finset X) (ss : List (Finset X)) (w : List X → M) :
    ∑ t ∈ tuples (s :: ss), w t = ∑ x ∈ s, ∑ xs ∈ tuples ss, w (x :: xs) := by
  change ∑ t ∈ s.biUnion (fun x => (tuples ss).image (List.cons x)), w t = _
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro z hz hw
    obtain ⟨xs, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ys, _, he⟩ := Finset.mem_image.mp hw
    exact hxy (List.cons.inj he).1.symm

theorem mem_columns {q : List (Fin n)} {col : List (Site n k)} :
    col ∈ columns k q ↔ col.map Site.input = q := by
  induction q generalizing col with
  | nil => cases col <;> simp [columns, tuples]
  | cons i q ih =>
    cases col with
    | nil => simp [columns, tuples]
    | cons x xs =>
      change x :: xs ∈ tuples (atSite k i :: q.map (atSite k)) ↔ _
      rw [tuples_cons_mem]
      simp [atSite, ← ih, columns]

theorem mem_boards {q : Board (Fin n)} {t : Board (Site n k)} :
    t ∈ boards k q ↔ project Site.input t = q := by
  induction q generalizing t with
  | nil => cases t <;> simp [boards, tuples, project]
  | cons col q ih =>
    cases t with
    | nil => simp [boards, tuples, project]
    | cons y ys =>
      change y :: ys ∈ tuples (columns k col :: q.map (columns k)) ↔ _
      rw [tuples_cons_mem, mem_columns]
      change _ ∧ ys ∈ boards k q ↔ _
      simp [ih, project]

theorem transfer_identity {M : Type*} [AddCommMonoid M] (q : Board (Fin n)) (w : Frame n k → M) :
    transfer k q w = ∑ t ∈ boards k q, w (summarize t) := by
  induction q generalizing w with
  | nil => simp [transfer, boards, tuples, summarize_nil]
  | cons col q ih =>
    rw [transfer, ih]
    change _ = ∑ t ∈ tuples (columns k col :: q.map (columns k)), _
    rw [sum_tuples_cons, Finset.sum_comm]
    simp [boards, summarize_cons]

theorem mem_colorings {q : Board (Fin n)} {d : Fin k → ℕ} {v : Board (Fin n × Fin k)} :
    v ∈ colorings d q ↔ ∃ t : Board (Site n k),
      project Site.input t = q ∧ Valid d t ∧ project mark t = v := by
  classical
  simp [colorings, mem_boards, and_assoc]

/-- The number of named α-colorings of the reflected input is the column
transfer. A bijective tableau has distinct inputs; no restriction on named
lengths or number of columns is used in the proof. -/
theorem coloring_count (d : Fin k → ℕ) (q : Board (Fin n)) (hq : q.flatten.Nodup) :
    (colorings d q).card = transfer k q (fun s => if accept d s then 1 else 0) := by
  classical
  rw [transfer_identity, colorings, Finset.card_image_iff.mpr]
  · simp only [← accept_iff]
    rw [Finset.card_filter]
  · intro t ht u hu h
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hu
    have he := mem_boards.mp hb
    have hn : (u.flatten.map Site.input).Nodup := by
      simpa [List.map_flatten, project] using (show (project Site.input u).flatten.Nodup from he ▸ hq)
    exact unique_output (Finset.mem_filter.mp ht).2 hv h hn

theorem reflected_perm {X : Type*} (Q : Board X) : (Q.map List.reverse).flatten.Perm Q.flatten := by
  induction Q with
  | nil => simp
  | cons col cols ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact col.reverse_perm.append ih

/-- Pass an ordinary recording tableau in top-to-bottom column order.
The reversal here is precisely the source's Q↑. -/
theorem problem_6_9 (α : Fin k → ℕ) (Q : Board (Fin n))
    (hQ : Q.flatten.Nodup) :
    (colorings α (Q.map List.reverse)).card =
      transfer k (Q.map List.reverse) (fun s => if accept α s then 1 else 0) :=
  coloring_count α _ ((reflected_perm Q).nodup_iff.mpr hQ)

end TableauColoring


end

/-! ## ColorNames -/
section

/-! Relabeling equal-length cycles, including singleton cycles. -/

namespace TableauColoring
namespace Names

variable {n k : ℕ}

def levels (d : Fin k → ℕ) := Finset.univ.image d
abbrev Level (d : Fin k → ℕ) := ↥(levels d)
def level (d : Fin k → ℕ) (c : Fin k) : Level d :=
  ⟨d c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
abbrev Fiber (d : Fin k → ℕ) (s : Level d) := {c : Fin k // level d c = s}
abbrev GroupOf (d : Fin k → ℕ) := (s : Level d) → Equiv.Perm (Fiber d s)

def name {d : Fin k → ℕ} (g : GroupOf d) (c : Fin k) : Fin k :=
  (g (level d c) ⟨c,rfl⟩).val

private theorem at_fiber {d : Fin k → ℕ} (g : GroupOf d) (s : Level d) (x : Fiber d s) :
    name g x.val = (g s x).val := by
  obtain ⟨c, rfl⟩ := x
  rfl

@[simp] theorem name_one {d : Fin k → ℕ} (c : Fin k) : name (1 : GroupOf d) c = c := rfl

theorem name_mul {d : Fin k → ℕ} (g h : GroupOf d) (c : Fin k) :
    name (g*h) c = name g (name h c) :=
  (at_fiber g (level d c) (h _ ⟨c,rfl⟩)).symm

def perm {d : Fin k → ℕ} (g : GroupOf d) : Equiv.Perm (Fin k) where
  toFun := name g
  invFun := name g⁻¹
  left_inv c := by rw [← name_mul, inv_mul_cancel, name_one]
  right_inv c := by rw [← name_mul, mul_inv_cancel, name_one]

theorem size_name {d : Fin k → ℕ} (g : GroupOf d) (c : Fin k) : d (name g c) = d c :=
  congrArg Subtype.val (g _ ⟨c,rfl⟩).property

def changeSite (p : Equiv.Perm (Fin k)) (x : Site n k) : Site n k := {x with color := p x.color}
def changeMark (p : Equiv.Perm (Fin k)) (x : Fin n × Fin k) := (x.1, p x.2)

private theorem renamed_arrows (p : Equiv.Perm (Fin k)) (c : Fin k) (t : Board (Site n k)) :
    arrows (p c) (project (changeSite p) t) = arrows c t := by
  unfold arrows
  rw [visits_map]
  simp only [visits, Function.comp_def, changeSite, p.injective.eq_iff, List.map_map]
  rfl

theorem rename_mem {d : Fin k → ℕ} {q : Board (Fin n)} {v : Board (Fin n × Fin k)}
    (g : GroupOf d) (hv : v ∈ colorings d q) :
    project (changeMark (perm g)) v ∈ colorings d q := by
  obtain ⟨t, ht, hval, rfl⟩ := mem_colorings.mp hv
  apply mem_colorings.mpr
  refine ⟨project (changeSite (perm g)) t, ?_, ?_, ?_⟩
  · simpa only [project, List.map_map, Function.comp_def, changeSite] using ht
  · refine ⟨?_, ?_⟩
    · simpa only [visible, project, List.map_map, Function.comp_def, changeSite] using hval.1
    · intro c
      obtain ⟨b, rfl⟩ := (perm g).surjective c
      rw [renamed_arrows]
      exact ⟨(hval.2 b).1.trans (size_name g b).symm, (hval.2 b).2⟩
  · simp only [project, List.map_map, Function.comp_def, changeSite, mark, changeMark]

abbrev Named (d : Fin k → ℕ) (q : Board (Fin n)) := ↥(colorings d q)

instance {d : Fin k → ℕ} {q : Board (Fin n)} : MulAction (GroupOf d) (Named d q) where
  smul g v := ⟨project (changeMark (perm g)) v.val, rename_mem g v.property⟩
  one_smul v := by
    apply Subtype.ext
    change project (changeMark (perm (1 : GroupOf d))) v.val = v.val
    have he : @changeMark n k (perm (1 : GroupOf d)) = id := by
      funext x
      cases x
      rfl
    simp [project, he]
  mul_smul g h v := by
    apply Subtype.ext
    change project (changeMark (perm (g * h))) v.val =
      project (changeMark (perm g)) (project (changeMark (perm h)) v.val)
    simp [project, changeMark, perm, List.map_map, Function.comp_def, name_mul]

theorem each_color_occurs {d : Fin k → ℕ} {q : Board (Fin n)} (pos : ∀ c, 0 < d c)
    (v : Named d q) (c : Fin k) : ∃ x ∈ v.val.flatten, x.2 = c := by
  obtain ⟨t, _, hval, hv⟩ := mem_colorings.mp v.property
  have hl := (hval.2 c).1
  have hne : visits Site.color c t ≠ [] := by
    intro h
    simp [arrows, h, (Nat.ne_of_gt (pos c)).symm] at hl
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨ht, hc⟩ := mem_visits.mp hz
  refine ⟨mark z, ?_, hc⟩
  rw [← hv]
  simpa only [project, ← List.map_flatten] using (List.mem_map.mpr ⟨z, ht, rfl⟩ :
    mark z ∈ t.flatten.map mark)

theorem free {d : Fin k → ℕ} {q : Board (Fin n)} (pos : ∀ c, 0 < d c)
    (g : GroupOf d) (v : Named d q) (hg : g • v = v) : g = 1 := by
  have hb : project (changeMark (perm g)) v.val = v.val := congrArg Subtype.val hg
  have hm : v.val.flatten.map (changeMark (perm g)) = v.val.flatten.map id := by
    rw [List.map_id]
    simpa only [List.map_flatten, project] using congrArg List.flatten hb
  funext s
  apply Equiv.ext
  intro x
  apply Subtype.ext
  obtain ⟨p,hp,hc⟩ := each_color_occurs pos v x.val
  have he := congrArg Prod.snd (List.map_inj_left.mp hm p hp)
  change name g p.2 = p.2 at he
  rw [hc, at_fiber g s x] at he
  exact he

/-- The alternative count where all colors of each equal size are identified. -/
abbrev Unnamed (d : Fin k → ℕ) (q : Board (Fin n)) :=
  MulAction.orbitRel.Quotient (GroupOf d) (Named d q)

private theorem card_of_free {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ => Fintype.ofFinite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hfix (g : G) :
      Fintype.card (MulAction.fixedBy X g) = if g = 1 then Fintype.card X else 0 := by
    split
    · rename_i hg
      subst g
      exact Fintype.card_congr
        { toFun := Subtype.val, invFun := fun x => ⟨x, one_smul _ _⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · rename_i hg
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => hg (hfree _ x.val x.property)⟩
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hh : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) = Fintype.card X := by
    rw [Finset.sum_eq_single (1 : G), hfix, if_pos rfl]
    · intro g _ hg
      rw [hfix, if_neg hg]
    · simp
  rw [hh] at hsum
  simpa only [Nat.card_eq_fintype_card] using hsum

theorem equal_part_factor (d : Fin k → ℕ) (q : Board (Fin n)) (pos : ∀ c, 0 < d c) :
    (colorings d q).card = Nat.card (Unnamed d q) *
      ∏ s : Level d, (Fintype.card (Fiber d s)).factorial := by
  have hs := card_of_free (free (q := q) pos)
  simpa only [Nat.card_eq_fintype_card (α := Named d q), Named, Fintype.card_coe,
    Nat.card_eq_fintype_card (α := GroupOf d), GroupOf, Fintype.card_pi, Fintype.card_perm] using hs

/-- Forget only the colors belonging to one size; every other color keeps its name. -/
def onlyAt (d : Fin k → ℕ) (s : Level d) : Subgroup (GroupOf d) where
  carrier := {g | ∀ i, i ≠ s → g i = 1}
  one_mem' _ _ := rfl
  mul_mem' h₁ h₂ i hi := by simp [Pi.mul_apply, h₁ i hi, h₂ i hi]
  inv_mem' hg i hi := by simp [Pi.inv_apply, hg i hi]

private def atEquiv (d : Fin k → ℕ) (s : Level d) :
    ↥(onlyAt d s) ≃ Equiv.Perm (Fiber d s) where
  toFun g := g.val s
  invFun p := ⟨Pi.mulSingle s p, fun i hi => Pi.mulSingle_eq_of_ne hi _⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    by_cases hi : i = s
    · subst i
      simp
    · simp [Pi.mulSingle_eq_of_ne hi, g.property i hi]
  right_inv p := Pi.mulSingle_eq_same _ _

/-- Taking s = 1 proves the f! multiplier for unnamed fixed points and named
moving colors, including when some moving part sizes coincide. -/
theorem one_size_factor (d : Fin k → ℕ) (q : Board (Fin n)) (pos : ∀ c, 0 < d c)
    (s : Level d) :
    (colorings d q).card =
      Nat.card (MulAction.orbitRel.Quotient (onlyAt d s) (Named d q)) *
        (Fintype.card (Fiber d s)).factorial := by
  have hf (g : onlyAt d s) (v : Named d q) (h : g • v = v) : g = 1 :=
    Subtype.ext (free pos g.val v h)
  have hs := card_of_free hf
  rw [Nat.card_congr (atEquiv d s), Nat.card_eq_fintype_card (α := Equiv.Perm _),
    Fintype.card_perm] at hs
  simpa only [Nat.card_eq_fintype_card (α := Named d q), Named, Fintype.card_coe] using hs

end Names
end TableauColoring


end

/-! ## SourceExample -/
section

/-! Kernel check of the single, specified coloring printed in Figure 4.1
of Du Preez et al. Labels in the bibliography are one-based. -/

namespace TableauColoring.FigureFourOne

def number (printed : ℕ) : Fin 13 := Fin.ofNat 13 (printed - 1)
def site (input : ℕ) (c : Fin 2) (output : ℕ) : Site 13 2 :=
  ⟨number input, c, number output⟩

def witness : Board (Site 13 2) :=
  [[site 6 1 1, site 5 0 2, site 4 1 3, site 3 1 6, site 2 0 7, site 1 1 8],
   [site 10 1 4, site 9 0 5, site 8 1 10, site 7 0 12],
   [site 13 0 9, site 12 0 11, site 11 0 13]]

def part (c : Fin 2) : ℕ := if c = 0 then 7 else 6

theorem printed_cycles :
    (visits Site.color 0 witness).map Site.input = [5,9,13,11,12,7,2].map number ∧
    (visits Site.color 1 witness).map Site.input = [6,3,4,10,8,1].map number := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem printed_coloring : Valid part witness := by
  constructor
  · decide +kernel
  · intro c
    fin_cases c
    all_goals
      refine ⟨by decide +kernel, (Segment.closed_ofList _).mp ?_⟩
      decide +kernel

end TableauColoring.FigureFourOne

end

/-! ## SparseTransfer -/
section

/-! Sparse transition tables for the column recurrence. -/

namespace TableauColoring

variable {n k : ℕ}

/-- A finite table of interface multiplicities. 'mapDomain' adds the counts
of all suffixes that lead to the same new state. -/
noncomputable def histogram (k : ℕ) : Board (Fin n) → (Frame n k →₀ ℕ)
  | [] => Finsupp.single (base n k) 1
  | col :: q => ∑ a ∈ columns k col, (histogram k q).mapDomain (advance a)

theorem histogram_eq (q : Board (Fin n)) :
    histogram k q = transfer k q (fun s => Finsupp.single s 1) := by
  induction q with
  | nil => rfl
  | cons col q ih =>
    rw [histogram, ih, transfer, transfer_identity, transfer_identity, Finset.sum_comm]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- Named count read directly from the accepted entry of the sparse table. -/
theorem count_from_histogram (d : Fin k → ℕ) (q : Board (Fin n)) (hq : q.flatten.Nodup) :
    (colorings d q).card = ((histogram k q).mapDomain (accept d)) true := by
  rw [coloring_count d q hq, histogram_eq, transfer_identity, transfer_identity]
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]


end TableauColoring


end

/-! ## TableauInput -/
section

/-! Adapter for the column/row cell convention also used by the separate
formalization of Problem 6.8. A recording tableau is supplied by its bijective
labeling, so the caller need not prove a list-level distinctness hypothesis. -/

namespace TableauColoring

theorem ordinaryColumns_distinct {n w : ℕ} {h : Fin w → ℕ} (Q : Box h ≃ Fin n) :
    (ordinaryColumns Q).flatten.Nodup := by
  simp only [ordinaryColumns, List.nodup_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  constructor
  · intro j
    apply List.nodup_ofFn_ofInjective
    intro a b he
    have hh := Q.injective he
    simpa using hh
  · intro j l hj
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp hx
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp hy
    exact hj.ne (congrArg Sigma.fst (Q.injective (ha.trans hb.symm)))

/-- A bijectively labeled shape in column/row coordinates, including the
canonical tableau and every admissible recording tableau of that shape. -/
theorem problem_6_9_for_cells {n k w : ℕ} {h : Fin w → ℕ}
    (Q : Box h ≃ Fin n) (d : Fin k → ℕ) :
    (colorings d ((ordinaryColumns Q).map List.reverse)).card =
      transfer k ((ordinaryColumns Q).map List.reverse) (fun s => if accept d s then 1 else 0) :=
  problem_6_9 d _ (ordinaryColumns_distinct Q)

theorem fillColumns_flatten {X : Type*} (h : List ℕ) (xs : List X)
    (hx : xs.length = h.sum) : (fillColumns h xs).flatten = xs := by
  induction h generalizing xs with
  | nil =>
    have hh : xs = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    simp [hh, fillColumns]
  | cons a h ih =>
    simp only [List.sum_cons] at hx
    rw [fillColumns, List.flatten_cons, ih]
    · exact List.take_append_drop _ _
    · simp [hx]

/-- The first part of Problem 6.9 needs only the column heights of λ. -/
theorem problem_6_9_canonical {k : ℕ} (h : List ℕ) (d : Fin k → ℕ) :
    (colorings d ((canonical h).map List.reverse)).card =
      transfer k ((canonical h).map List.reverse) (fun s => if accept d s then 1 else 0) := by
  apply problem_6_9
  rw [canonical, fillColumns_flatten h _ (by simp)]
  exact List.nodup_finRange _

end TableauColoring


end

theorem OMA.solution : type_of% @OMA.S_du_preez_count_cycle_colorings_admissible_tableau.main := by
  exact ⟨fun _ _ _ _ Q d => TableauColoring.problem_6_9_for_cells Q d,
    fun _ h d => TableauColoring.problem_6_9_canonical h d⟩
