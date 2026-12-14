import imbrie.QAPairChange
import imbrie.QAPairData
import imbrie.QUJetPref

/-! # An interior move sees a hard coordinate whenever a hard visit moves -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {e : CD.Key} {r : QPT1Price.RowKey} {x y : QPT1Price.coords e → ℝ} {k : QPT1Price.coords e}

theorem Only.away (h : Only x y k) (I : Ival)
    (ha : ¬ (I.Mem k.1.1 ∨ I.Mem (k.1.1 + 1))) :
    Birth.Records.AgreeOn (Prefix.Inventory.box 0 I) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) := by
  obtain ⟨h0,h1⟩ := not_or.mp ha
  constructor
  · intro i hi
    rw [QUJetOcc.box_mem_iff, sub_zero] at hi
    have hn : k.1.1 ≠ i := fun he => h0 (he.symm ▸ hi)
    constructor
    · exact (sub_eq_zero.mp (abs_eq_zero.mp ((h.field i).trans (ite_eq_right hn)))).symm
    · exact (sub_eq_zero.mp (abs_eq_zero.mp ((h.tr i).trans (ite_eq_right hn)))).symm
  · intro i hl hr
    have hn : k.1.1 ≠ i := by
      rintro rfl
      simp only [Prefix.Inventory.box, Ival.Mem, Ival.hi] at h0 h1 hl hr
      omega
    exact (sub_eq_zero.mp (abs_eq_zero.mp ((h.bond i).trans (ite_eq_right hn)))).symm

theorem Only.tr_le (h : Only x y k) (i : ℤ) :
    |transverse (QPRLT1.ofBox e y) i - transverse (QPRLT1.ofBox e x) i| ≤ |x k-y k| := by
  rw [h.tr]
  unfold pay
  split_ifs <;> first | exact le_rfl | exact abs_nonneg _

theorem tr_one {τ : ℝ} (hx : x ∈ QPDR.Prod (QPDRA.Ar τ e r)) (z : ℤ) :
    |transverse (QPRLT1.ofBox e x) z| ≤ 1 := by
  by_cases hz : z ∈ CD.box e
  · rw [QUPreLine.transverse_ofBox_mem e _ hz]
    exact QUJetPref.abs_le_one_of_prod hx _
  · rw [QUPreLine.transverse_ofBox_not_mem e _ hz, abs_one]

theorem lower_at {τ : ℝ} (ht : τ ≤ 1) (hx : x ∈ QPDR.Prod (QPDRA.Ar τ e r))
    {L : ℕ} (a : I1ZRoster.RT L) (ha : QULa.HardRT (QPRLT1.maskL e r) 0 a)
    {i : ℤ} (hi : a.visit.Mem i) (hl : CD.lo e < i) :
    τ ≤ rad 0 (QPRLT1.ofBox e x) a.visit := by
  have hp : τ ≤ |transverse (QPRLT1.ofBox e x) i| := by
    by_cases hb : i ∈ CD.box e
    · have hq : i ∈ QPT1Def.resBox e := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hb).2⟩
      have hm := ha i hi.1 hi.2
      simp [QPRLT1.maskL, hq] at hm
      rw [QUPreLine.transverse_ofBox_mem e _ hb]
      exact QUJetPref.hard_of_prod hx hb hq hm
    · rw [QUPreLine.transverse_ofBox_not_mem e _ hb, abs_one]
      exact ht
  exact hp.trans (QUJetOcc.abs_transverse_le_radius _
    (QUJetOcc.mem_sites (by rw [QUJetOcc.box_mem_iff, sub_zero]; exact hi)))

theorem Only.lower {τ : ℝ} (h : Only x y k) (hk : k.1.1 ≠ CD.lo e)
    (ht : τ ≤ 1) (hx : x ∈ QPDR.Prod (QPDRA.Ar τ e r)) (hy : y ∈ QPDR.Prod (QPDRA.Ar τ e r))
    {L : ℕ} (a : I1ZRoster.RT L) (ha : QULa.HardRT (QPRLT1.maskL e r) 0 a)
    (hne : ¬ Birth.Records.AgreeOn (Prefix.Inventory.box 0 a.visit) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y)) :
    τ ≤ rad 0 (QPRLT1.ofBox e x) a.visit ∧ τ ≤ rad 0 (QPRLT1.ofBox e y) a.visit := by
  have hlo := (Finset.mem_Icc.mp (Finset.mem_product.mp k.2).1).1
  have hv := of_not_not (mt (h.away a.visit) hne)
  rcases hv with hv|hv <;>
    exact ⟨lower_at ht hx a ha hv (by omega), lower_at ht hy a ha hv (by omega)⟩

end QAPair
