import imbrie.PrefixInventoryGeometry

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Record Clock)
open BoundedMBL.Interaction (ad ad_apply)
variable {L : ℕ} {o : ℤ}

/-- Certified support of a circuit at every parameter point on the frozen history. -/
structure Word (o : ℤ) (L : ℕ) where
  data : Record L
  support : ∀ ω, MFI.SupportedOn (data.supp.ival.chainSites o L) (data.expr ω)

private theorem inclusion {I J : Ival} (h : I ≤ J) :
    I.chainSites o L ⊆ J.chainSites o L := by
  intro i hi
  have m := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.trans m.1,m.2.trans h.2⟩

def bracket (g x : Word o L) (coef weight : ℝ) (t : Clock) : Word o L where
  data := g.data.comm x.data coef weight t
  support ω i hi P := by
    have gx := g.support ω i (fun hm => hi (inclusion (Ival.right_le_hull ..) hm)) P
    have xx := x.support ω i (fun hm => hi (inclusion (Ival.left_le_hull ..) hm)) P
    exact ((gx.mul_right xx).sub_right (xx.mul_right gx)).smul_right _

theorem omitted (g x : Word o L) (h : ¬g.data.supp.ival.Meets x.data.supp.ival) (ω : Disorder) :
    ad (g.data.expr ω) (x.data.expr ω) = 0 := by
  rw [ad_apply]
  apply sub_eq_zero.mpr
  apply (BoundedMBL.commute_supported_disjoint (g.support ω) (x.support ω) _).eq
  apply Finset.disjoint_left.mpr
  intro i hg hx
  have a := (Finset.mem_filter.mp hg).2
  have b := (Finset.mem_filter.mp hx).2
  exact h ⟨a.1.trans b.2,b.1.trans a.2⟩

def attach (g : Word o L) (xs : List (Word o L)) (c w : ℝ) (t : Clock) :=
  xs.flatMap fun x => if g.data.supp.ival.Meets x.data.supp.ival then [bracket g x c w t] else []

def total (ω : Disorder) (xs : List (Word o L)) := (xs.map fun x => x.data.expr ω).sum

theorem attach_exact (g : Word o L) (ω : Disorder) (xs : List (Word o L)) (c w : ℝ) (t : Clock) :
    total ω (attach g xs c w t) = (c:ℂ) • ad (g.data.expr ω) (total ω xs) := by
  induction xs with
  | nil => simp [attach,total]
  | cons x xs ih =>
    change total ω ((if _ then _ else _) ++ attach g xs c w t) = _
    rw [show ∀ l m, total ω (l++m : List (Word o L)) = total ω l + total ω m by
      intro l m; simp [total]]
    rw [ih]
    change _ = (c:ℂ) • ad (g.data.expr ω) (x.data.expr ω + total ω xs)
    rw [map_add,smul_add]
    by_cases h : g.data.supp.ival.Meets x.data.supp.ival
    · simp [h,total,bracket,Record.comm,ad_apply]
    · simp [h,total,omitted g x h ω]

theorem bracket_span (g x : Word o L) (c w : ℝ) (t : Clock)
    (h : g.data.supp.ival.Meets x.data.supp.ival)
    (hg : g.data.supp.ival.len ≤ 3*g.data.paid) (hx : x.data.supp.ival.len ≤ 3*x.data.paid) :
    (bracket g x c w t).data.supp.ival.len ≤ 3*(bracket g x c w t).data.paid := by
  have join : Prefix.Joins x.data.supp.ival g.data.supp.ival := by
    unfold Prefix.Joins
    obtain ⟨a,b⟩ := h
    constructor <;> omega
  have := Prefix.Inventory.hull_len _ _ join
  change (x.data.supp.ival.hull g.data.supp.ival).len ≤ 3*(g.data.paid+x.data.paid)
  omega

theorem bracket_floor (g x : Word o L) (c w : ℝ) (t : Clock) (a m : ℕ)
    (hx : a ≤ x.data.paid) (hg : m ≤ g.data.paid) : a+m ≤ (bracket g x c w t).data.paid := by
  change _ ≤ g.data.paid+x.data.paid
  omega

def leafWord (i : Fin 4) : Word 0 4 where
  data := Birth.Stage.leaf 1 0 i .regular none none
  support w j hj P := by
    have inside : i ∈ (Birth.Stage.footprint 0 4 i).chainSites 0 4 := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      fin_cases i <;> constructor <;> decide +kernel
    have ne : j ≠ i := fun eq => hj (eq.symm ▸ inside)
    have comm : Commute (siteOp j P) (siteOp i (pauli 0)) := Anderson.siteOp_commute ne P (pauli 0)
    exact comm.smul_right _

theorem disjoint_attachment (ω : Disorder) (c w : ℝ) (t : Clock) :
    attach (leafWord 0) [leafWord 3] c w t = [] ∧
      ad ((leafWord 0).data.expr ω) ((leafWord 3).data.expr ω) = 0 := by
  have h : ¬(leafWord 0).data.supp.ival.Meets (leafWord 3).data.supp.ival := by
    intro m
    have contra := m.2
    change (2:ℤ) ≤ 1 at contra
    omega
  exact ⟨by simp [attach,h],omitted _ _ h ω⟩

end ImbrieModel.RecordStage.Words
