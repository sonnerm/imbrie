import imbrie.QFEtM4
import imbrie.QFRlBox
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.I1OpStep

/-!
# Coordinates and elementary estimates for Type I core rows

A box reads fields at its sites and bonds at its sites and the site just
to the left. Only the bond at that extra site contributes to the radius.
We track exactly these coordinates in the radial argument. This gives both
coordinate domination and homogeneity without an assumption on the two
unmeasured fields.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS QPT1Def QPT1Price QPRLT1 I1OpStep ImbrieModel.SLPolar QFEtM4

namespace QARadial

/-- Coordinates occurring under the square root in the gate radius. -/
def columns (e : CD.Key) (Q : Birth.Geometry.Ival) : Finset (coords e) :=
  Finset.univ.filter fun c =>
    c.1.1 ∈ Q.sites ∨ (c.1.2 = 2 ∧ c.1.1 ∈ Finset.Icc (Q.lo - 1) Q.hi)

theorem columns_sub (e : CD.Key) (Q : Birth.Geometry.Ival) :
    columns e Q ⊆ QPDRP9.boxCoords e Q := by
  intro c hc
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hc).2 with h | h
  · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
  · exact h.2

theorem columns_card (e : CD.Key) (Q : Birth.Geometry.Ival) :
    (columns e Q).card ≤ 3 * (Q.len + 1) :=
  (Finset.card_le_card (columns_sub e Q)).trans (QPDRP9.card_boxCoords_le e Q)

theorem columns_nonempty {e : CD.Key} {Q : Birth.Geometry.Ival} (hQ : Q.sites ⊆ resBox e) :
    (columns e Q).Nonempty := by
  have hlo := QPRLVGate.lo_mem_sites Q
  exact ⟨⟨(Q.lo, 0), Finset.mem_product.mpr
    ⟨resBox_subset_box e (hQ hlo), Finset.mem_univ _⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlo⟩⟩

theorem closed_of_margin (e : CD.Key) (Q : Birth.Geometry.Ival) (hm : CD.lo e + 1 < Q.lo) :
    QFEtR5Frz.CollarClosed e (columns e Q) := by
  rintro ⟨c, hc, he⟩
  have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp (columns_sub e Q hc)).2).1
  omega

theorem coord_le (e : CD.Key) (Q : Birth.Geometry.Ival) (x : coords e → ℝ)
    {c : coords e} (hc : c ∈ columns e Q) :
    |x c| ≤ Birth.Records.radius Q (ofBox e x) := by
  rw [← QPDRA.rd_ofBox e x c]
  rcases (Finset.mem_filter.mp hc).2 with hz | ⟨ha, hz⟩
  · exact QPFRowA8.abs_rd_le_radius Q _ hz c.1.2
  · simp only [QPT2Moment.rd, ha, show ((2 : Fin 3) = 0) = False from by decide,
      show ((2 : Fin 3) = 1) = False from by decide, ite_false]
    unfold Birth.Records.radius
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) hz)

theorem radius_dil {e : CD.Key} {Q : Birth.Geometry.Ival} (hQ : Q.sites ⊆ resBox e)
    (x : coords e → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Birth.Records.radius Q (ofBox e (dil (columns e Q) u x)) =
      u * Birth.Records.radius Q (ofBox e x) := by
  apply QFRlBox.radius_scale hu
  · intro z hz
    have h := resBox_subset_box e (hQ hz)
    rw [QUT1Zero.field_ofBox_mem e _ h, QUT1Zero.field_ofBox_mem e _ h]
    simp only [dil, columns, Finset.mem_filter, Finset.mem_univ, true_and, hz, true_or, ↓reduceIte]
  · intro z hz
    have h := resBox_subset_box e (hQ hz)
    rw [QFEcRq.transverse_ofBox_mem e _ h, QFEcRq.transverse_ofBox_mem e _ h]
    simp only [dil, columns, Finset.mem_filter, Finset.mem_univ, true_and, hz, true_or, ↓reduceIte]
  · intro z hz
    have h : z ∈ CD.box e := by
      have hlo := hQ (QPRLVGate.lo_mem_sites Q)
      have hhi := hQ (QPRLVGate.hi_mem_sites Q)
      simp only [CD.box, resBox, Finset.mem_Icc] at hlo hhi hz ⊢
      omega
    rw [QUT1Zero.bond_ofBox_mem e _ h, QUT1Zero.bond_ofBox_mem e _ h]
    have hc : (⟨(z, 2), Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩⟩ : coords e) ∈ columns e Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hz⟩⟩
    simp only [dil, hc, ↓reduceIte]

section Rows
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''}

/-- Every changed label of a canonical row, including a chosen free one,
gives a coordinate in the key and a bare coefficient of magnitude two. -/
theorem changed_pivot (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    {d : Fin L} (hd : (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d) :
    ((d : ℕ) : ℤ) ∈ CD.box e ∧ |QUPreAe.aOf r.1 d| = 2 := by
  refine ⟨resBox_subset_box e ?_, QUT1Zero.abs_spinSign_sub hd⟩
  obtain ⟨ω, _, j, _, _, _, _, _, i, _, _, _, _, _, u, v, _, _, _, hu, hv⟩ := hr
  by_contra h
  apply hd
  rw [← hu, ← hv]
  simp [labL, labSet, h]

theorem pivot (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty) :
    ∃ d : Fin L, ((d : ℕ) : ℤ) ∈ CD.box e ∧ |QUPreAe.aOf r.1 d| = 2 := by
  obtain ⟨d, hd, hne⟩ := QUT1Zero.exists_pivot'' (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _))
  exact ⟨d, hd, QUT1Zero.abs_spinSign_sub hne⟩

theorem distinct (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty) :
    (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2 := by
  obtain ⟨d, _, hne⟩ := QUT1Zero.exists_pivot'' (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _))
  exact Function.ne_iff.mpr ⟨d, hne⟩

theorem inside_ne (hr : (QPD4.rowBaseC'' F par' γ L e n r).Nonempty)
    {k : ℕ} (τ : TIx L (I1OpRun.birthsAt (decH r.1.1) k))
    (hoff : ∀ i, i ∉ clip L (tB τ) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i) :
    zaOf r τ ≠ zbOf r τ := by
  intro he
  apply distinct hr
  funext i
  by_cases hi : i ∈ clip L (tB τ)
  · exact congrFun he ⟨i, hi⟩
  · exact hoff i hi

/-- Positivity is already a conjunct of the gap test. -/
theorem radius_pos {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv} {x : coords e → ℝ}
    (hx : x ∈ QCDom.DStar F par' γ L e n r)
    (ht : QUGCbStmt.Tested F γ L e r.1 x k q) :
    0 < QUDRBirth.birthRad F par' γ L e r.1 k q x := by
  have hg := (QUDRBirth.gapOK_of_Dr (par' := par') (k := k)
    (QCDom.dStar_sub _ _ _ _ _ _ _ hx).1 ht.1 (QFEtM4.box_of_tested ht)).1
  have hn : 0 ≤ QUDRBirth.birthRad F par' γ L e r.1 k q x := Real.sqrt_nonneg _
  apply lt_of_le_of_ne hn
  intro he
  change 0 < QUDRBirth.birthRad F par' γ L e r.1 k q x *
    (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (QUDRBirth.zL F par' γ L e r.1 k x).st.k : ℝ)) / 2 at hg
  rw [← he, zero_mul, zero_div] at hg
  exact (lt_irrefl _ hg)

theorem herm {k : ℕ} (τ : TIx L (I1OpRun.birthsAt (decH r.1.1) k)) (x : coords e → ℝ) :
    (QUDRBirth.birthSlice F par' γ L e r.1 k (qOf r τ) (ycOf r τ) x).IsHermitian :=
  QUDRBirth.birthSlice_herm _ (QUSup.herm_startStYm _ _ _ _ _ _ _)

theorem birthRad_eq (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (k : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) (x : coords e → ℝ) :
    QUDRBirth.birthRad F par' γ L e r k q x =
      Birth.Records.radius (I1WRun.boxS F.bp (F.P γ) 0 L (k + 1) q.2.2) (ofBox e x) := by
  unfold QUDRBirth.birthRad
  rw [QUDRBirth.zL_k]
  rfl

end Rows

section Scales

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}

local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

/-- The post-birth scale is at least one step below the selected grade. -/
theorem tag_le (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hk : k < jOf (F₀).par e) :
    (F₀).bp.κB * (((F₀).P γ).a (k + 1) : ℝ) ≤ (F₀).bp.κB * n / (F₀).par.qm := by
  obtain ⟨ω, _, j, _, _, hj, _, _, i, hi, hg, _⟩ := hr
  have hs := (QPRLBox.selSet_of_sel hi).1
  rw [QPRLBox.clock_runT, hg] at hs
  have he : jOf (F₀).par e = j := QPT1Price.jOf_eq hj
  rw [he] at hk
  have ha : (F₀).par.a (k + 1 + 1) ≤ n :=
    ((QPT1PriceCount.strictMono_a (F₀).par).monotone (by omega : k+1+1 ≤ j+1)).trans hs
  apply (le_div_iff₀ (QPDRAe.qm_F3_posg (Crec := Crec) P QUConst.qStar)).mpr
  rw [mul_assoc, mul_comm _ (F₀).par.qm]
  exact mul_le_mul_of_nonneg_left (((F₀).par.lo_ratio (k+1)).trans (Nat.cast_le.mpr ha))
    (QPDRAe.κB_F3_nonnegg (Crec := Crec) P QUConst.qStar)

end Scales

end QARadial
