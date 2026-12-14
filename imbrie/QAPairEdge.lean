import imbrie.QAPairSite
import imbrie.QFEtStart

/-! # Hard visits at the left boundary either see a hard transverse field or scale exactly -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y : QPT1Price.coords e → ℝ}
  {S : Finset (QPT1Price.coords e)}

def Side (x y : QPT1Price.coords e → ℝ) : Prop :=
  0 ≤ CD.lo e → ∃ t : ℝ, 0 < t ∧ ∀ j : QPT1Price.coords e, j.1.1 = CD.lo e → y j = t * x j

theorem Side.ray (h : Side x y) (h0 : 0 ≤ CD.lo e) (hm : CD.lo e ∈ CD.box e)
    {I : Ival} (hl : I.lo = CD.lo e) (hr : I.hi = CD.lo e) :
    ∃ t, Ray 0 (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) I t := by
  obtain ⟨t, ht, hv⟩ := h h0
  have hh : (Prefix.Inventory.box 0 I).hi = CD.lo e := by
    simp [Prefix.Inventory.box, Ival.hi] at hr ⊢
    exact hr
  have hl' : (Prefix.Inventory.box 0 I).lo = CD.lo e := by simp [Prefix.Inventory.box, hl]
  refine ⟨t, ht, ?_, ?_⟩
  · intro i hi
    have he : i = CD.lo e := by rw [Ival.Mem, hh, hl'] at hi; omega
    subst i
    change t * field (QPRLT1.ofBox e x) _ = _ ∧ t * transverse (QPRLT1.ofBox e x) _ = _
    rw [QUT1Zero.field_ofBox_mem e _ hm, QUT1Zero.field_ofBox_mem e _ hm,
      QUPreLine.transverse_ofBox_mem e _ hm, QUPreLine.transverse_ofBox_mem e _ hm]
    exact ⟨(hv _ rfl).symm, (hv _ rfl).symm⟩
  · intro i hi hj
    change t * bond (QPRLT1.ofBox e x) i = _
    by_cases he : i = CD.lo e
    · subst i
      rw [QUT1Zero.bond_ofBox_mem e _ hm, QUT1Zero.bond_ofBox_mem e _ hm]
      exact (hv _ rfl).symm
    have hn : (i, (2 : Fin 3)) ∉ QPT1Price.coords e := fun hc =>
      he (le_antisymm (hj.trans hh.le) (Finset.mem_Icc.mp (Finset.mem_product.mp hc).1).1)
    rw [QFEtStart.bond_ofBox, QFEtStart.bond_ofBox, QFEtStart.ext0_not_mem _ _ hn,
      QFEtStart.ext0_not_mem _ _ hn, mul_zero]

theorem lower_before {τ : ℝ} (ht : τ ≤ 1) {I : Ival} {i : ℤ} (hi : I.Mem i)
    (hl : i < CD.lo e) : τ ≤ rad 0 (QPRLT1.ofBox e x) I := by
  have hp : τ ≤ |transverse (QPRLT1.ofBox e x) i| := by
    rw [QUPreLine.transverse_ofBox_not_mem e _ (fun h => hl.not_ge (Finset.mem_Icc.mp h).1), abs_one]
    exact ht
  exact hp.trans (QUJetOcc.abs_transverse_le_radius _
    (QUJetOcc.mem_sites (by rw [QUJetOcc.box_mem_iff, sub_zero]; exact hi)))

theorem AtSite.lower {τ : ℝ} (h : AtSite S (CD.lo e) x y) (hs : Side x y)
    (ht : τ ≤ 1) (hx : x ∈ QPDR.Prod (QPDRA.Ar τ e r)) (hy : y ∈ QPDR.Prod (QPDRA.Ar τ e r))
    {L : ℕ} (a : I1ZRoster.RT L) (ha : QULa.HardRT (QPRLT1.maskL e r) 0 a)
    (h0 : 0 ≤ a.visit.lo)
    (hne : ¬ Birth.Records.AgreeOn (Prefix.Inventory.box 0 a.visit)
      (QPRLT1.ofBox e x) (QPRLT1.ofBox e y))
    (hn : ¬ ∃ t, Ray 0 (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) a.visit t) :
    τ ≤ rad 0 (QPRLT1.ofBox e x) a.visit ∧ τ ≤ rad 0 (QPRLT1.ofBox e y) a.visit := by
  have hm : CD.lo e ∈ CD.box e := by
    by_contra hb
    have he : x = y := by
      refine funext fun j => h.2 j fun hj => hb ?_
      rw [← h.1 j hj]
      exact (Finset.mem_product.mp j.2).1
    exact hne (he ▸ (show Birth.Records.AgreeOn (Prefix.Inventory.box 0 a.visit)
      (QPRLT1.ofBox e x) (QPRLT1.ofBox e x) from ⟨fun _ _ => ⟨rfl,rfl⟩, fun _ _ _ => rfl⟩))
  have hw : a.visit.lo ≤ a.visit.hi := by unfold Ival.hi; omega
  by_cases hl : a.visit.lo < CD.lo e
  · exact ⟨lower_before ht ⟨le_rfl, hw⟩ hl, lower_before ht ⟨le_rfl, hw⟩ hl⟩
  by_cases hr : CD.lo e < a.visit.hi
  · exact ⟨lower_at ht hx a ha ⟨hw,le_rfl⟩ hr, lower_at ht hy a ha ⟨hw,le_rfl⟩ hr⟩
  exact (hn (hs.ray (by omega) hm (by omega) (by omega))).elim

end QAPair
