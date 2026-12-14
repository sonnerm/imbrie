import imbrie.QUT1Ref
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow

/-! # QUT1Zero · `dr` (`QPRLK.DRT1Hyp''`): the first clock from the prefix alone

Round QA (against upstream), prefix `QUT1`. Log: `QUT1_log.md`.

**The first clock** (`jOf F.par e = 0`; no birth has happened, so no birth rotation and no
`Diag.spectral` choice enters: nothing here waits for GAUGE).
* `eref_startStYm`: the reference energy of the canonical start is `bareEnergy + prefE` (bare atoms and
  prefix atoms); hence `Fe = bareD + prefD` at the first clock (`Fe_clock0`);
* `bareEnergy_line`: along the line `u ↦ update z k₀ u` of the field coordinate `k₀ = (d, h)`, the
  bare energy is EXACTLY affine with slope `spinSign(w_d)`; so `Fe(update z k₀ u) − a u` is the constant
  `bareD(update z k₀ 0)` plus the prefix part, `a = spinSign(u_Q(d)) − spinSign(v_Q(d))`, `|a| = 2`
  (`line_clock0`);
* `exists_pivot''`: every witnessed new row has a site `d ∈ box e` where the labels differ.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT1Price QPRLT1

namespace QUT1Zero
open QUT1Ref

/-! ## 1. The reference energy of the canonical start -/

section Start
variable {L : ℕ}

/-- The bare atoms' diagonal is the bare energy. -/
theorem sum_bareTerm (ω : Disorder) (o : ℤ) (w : Config L) :
    ∑ b : Fin L ⊕ Fin (L + 1), ((bareTerm ω o b) w w).re = bareEnergy ω o w := by
  rw [Fintype.sum_sum_type]
  simp [bareTerm, bareEnergy, Matrix.diagonal_apply_eq]

/-- The prefix atoms' part of the reference energy of the canonical start. -/
def prefE (P : Params) (nm : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (w : Config L) : ℝ :=
  ∑ p : I1YDefs.PosIdxY (FC.sOutYm P μ o L), ((FC.posTermYm P nm μ ω o L p.1).value w w).re

/-- **The reference energy of the canonical start = bare energy + prefix part.** -/
theorem eref_startStYm (P : Params) (nm : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (o : ℤ) (plus : Config L) (w : Config L) :
    Weak.eref (FC.startStYm P nm μ ω o L plus) w = bareEnergy ω o w + prefE P nm μ ω o L w := by
  rw [PN.eref_eq_sum]
  change ∑ j : (Fin L ⊕ Fin (L + 1)) ⊕ I1YDefs.PosIdxY (FC.sOutYm P μ o L),
      ((FC.atomOpYm P nm μ ω o L j) w w).re = _
  rw [Fintype.sum_sum_type]
  simp only [FC.atomOpYm]
  rw [sum_bareTerm]
  rfl

end Start

/-! ## 3. The first clock: `Fe = bareD + prefD`, the bare part affine along the pivot line -/

section Clock0
variable {L : ℕ}

/-- The bare part of the row value. -/
def bareD (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) : ℝ :=
  bareEnergy (ofBox e x) 0 (labL r.2.2.1 : Config L) - bareEnergy (ofBox e x) 0 (labL r.2.2.2 : Config L)

/-- The prefix part of the row value at the first clock. -/
def prefD (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) : ℝ :=
  prefE (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (labL r.2.2.1) -
    prefE (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (labL r.2.2.2)

theorem Fe_clock0 (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (h0 : jOf F.par e = 0) (x : coords e → ℝ) :
    Fe F par' γ L e r x = bareD L e r x + prefD F γ L e r x := by
  unfold Fe
  rw [stL_zero F par' γ L e r h0 x, eref_startStYm, eref_startStYm]
  unfold bareD prefD
  ring

/-- The field coordinate of a site of `box e`. -/
def kOf (e : CD.Key) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) : coords e :=
  ⟨(((d : ℕ) : ℤ), 0), Finset.mem_product.2 ⟨hd, Finset.mem_univ _⟩⟩

theorem field_ofBox_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∈ CD.box e) :
    field (ofBox e x) y = x ⟨(y, 0), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ := by
  have h := QPDRA.rd_ofBox e x ⟨(y, 0), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩
  simpa [QPT2Moment.rd] using h

theorem bond_ofBox_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∈ CD.box e) :
    bond (ofBox e x) y = x ⟨(y, 2), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ := by
  have h := QPDRA.rd_ofBox e x ⟨(y, 2), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩
  simpa [QPT2Moment.rd] using h

theorem field_ofBox_not_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∉ CD.box e) :
    field (ofBox e x) y = 0 := by
  simp [field, ofBox, QPT2Cat.ofSample, hy]

theorem bond_ofBox_not_mem (e : CD.Key) (x : coords e → ℝ) {y : ℤ} (hy : y ∉ CD.box e) :
    bond (ofBox e x) y = 0 := by
  simp [bond, ofBox, QPT2Cat.ofSample, hy]

theorem field_line (e : CD.Key) (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (t : ℝ) (y : ℤ) :
    field (ofBox e (Function.update z (kOf e d hd) t)) y =
      if y = ((d : ℕ) : ℤ) then t else field (ofBox e (Function.update z (kOf e d hd) 0)) y := by
  split_ifs with h
  · subst h
    rw [field_ofBox_mem e _ hd]
    exact Function.update_self (kOf e d hd) t z
  · by_cases hy : y ∈ CD.box e
    · rw [field_ofBox_mem e _ hy, field_ofBox_mem e _ hy]
      have hne : (⟨(y, 0), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ : coords e) ≠
          kOf e d hd := fun heq => h (congrArg (fun k : coords e => k.1.1) heq)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    · rw [field_ofBox_not_mem e _ hy, field_ofBox_not_mem e _ hy]

theorem bond_line (e : CD.Key) (z : coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (t : ℝ) (y : ℤ) :
    bond (ofBox e (Function.update z (kOf e d hd) t)) y =
      bond (ofBox e (Function.update z (kOf e d hd) 0)) y := by
  by_cases hy : y ∈ CD.box e
  · rw [bond_ofBox_mem e _ hy, bond_ofBox_mem e _ hy]
    have hne : (⟨(y, 2), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩⟩ : coords e) ≠
        kOf e d hd := fun heq => by
      have := congrArg (fun k : coords e => k.1.2) heq
      simp [kOf] at this
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · rw [bond_ofBox_not_mem e _ hy, bond_ofBox_not_mem e _ hy]

/-- **The bare energy is affine along the pivot field line**, slope `spinSign(w_d)`. -/
theorem bareEnergy_line (e : CD.Key) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (t : ℝ) (w : Config L) :
    bareEnergy (ofBox e (Function.update z (kOf e d hd) t)) 0 w =
      bareEnergy (ofBox e (Function.update z (kOf e d hd) 0)) 0 w + t * spinSign (w d) := by
  have hf0 : field (ofBox e (Function.update z (kOf e d hd) 0)) ((d : ℕ) : ℤ) = 0 := by
    rw [field_ofBox_mem e _ hd]
    exact Function.update_self (kOf e d hd) 0 z
  unfold bareEnergy
  simp only [field_line e z d hd t, bond_line e z d hd t]
  have key : ∀ i : Fin L,
      (if (0 : ℤ) + ((i : ℕ) : ℤ) = ((d : ℕ) : ℤ) then t
        else field (ofBox e (Function.update z (kOf e d hd) 0)) (0 + ((i : ℕ) : ℤ))) *
          spinSign (w i) =
        field (ofBox e (Function.update z (kOf e d hd) 0)) (0 + ((i : ℕ) : ℤ)) * spinSign (w i) +
          (if i = d then t * spinSign (w d) else 0) := by
    intro i
    by_cases hi : i = d
    · subst hi
      simp [hf0]
    · have hne : (0 : ℤ) + ((i : ℕ) : ℤ) ≠ ((d : ℕ) : ℤ) := by
        intro h
        apply hi
        ext
        omega
      simp only [hne, hi, ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- The bare part of the row value along the pivot line: slope `a = spinSign(u_d) − spinSign(v_d)`. -/
theorem bareD_line (e : CD.Key) (r : RowKey) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (t : ℝ) :
    bareD L e r (Function.update z (kOf e d hd) t) =
      bareD L e r (Function.update z (kOf e d hd) 0) +
        (spinSign ((labL r.2.2.1 : Config L) d) - spinSign ((labL r.2.2.2 : Config L) d)) * t := by
  unfold bareD
  rw [bareEnergy_line e z d hd t, bareEnergy_line e z d hd t]
  ring

theorem abs_spinSign_sub {b b' : Fin 2} (h : b ≠ b') : |spinSign b - spinSign b'| = 2 := by
  fin_cases b <;> fin_cases b' <;> simp_all [spinSign] <;> norm_num

end Clock0

/-! ## 4. DR2's free-label row data at the first clock -/

section Rows
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''}

/-- **The free-label pivot of a witnessed new row**: a site `d ∈ box e` where the row labels differ. -/
theorem exists_pivot'' (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) :
    ∃ d : Fin L, ((d : ℕ) : ℤ) ∈ CD.box e ∧ (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d := by
  obtain ⟨ω, -, H, μ, -, -, -, j, -, -, -, i, -, -, hlo, hhi, hB, u, v, huv, hoff, -, hu1, hv1⟩ := hne
  obtain ⟨y, hy⟩ := Function.ne_iff.mp huv
  have hyb : y ∈ (QPT1Def.runT F par' γ L ω μ H j).Y.st.part.phys
      ((QPT1Def.runT F par' γ L ω μ H j).Y.st.ord.entry i).book := by
    by_contra hc
    apply hy
    refine hoff (Partition.cellOf _ y) ?_ y (Partition.mem_cellOf _ y)
    intro hm
    exact hc ((Partition.mem_phys _).2 hm)
  have hyQ : ((y : ℕ) : ℤ) ∈ QPT1Def.resBox e :=
    QPRLK.bookZ_sub_resBox hlo hhi (Finset.mem_image_of_mem _ hyb)
  refine ⟨y, resBox_subset_box e hyQ, ?_⟩
  rw [← hu1, ← hv1, labL_labSet e u hyQ, labL_labSet e v hyQ]
  exact hy

/-- The row's line function at the first clock is the bare constant plus the prefix part. -/
theorem line_clock0 (h0 : jOf F.par e = 0) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) :
    (fun u => Fe F par' γ L e r.1 (Function.update z (kOf e d hd) u) -
        (spinSign ((labL r.1.2.2.1 : Config L) d) - spinSign ((labL r.1.2.2.2 : Config L) d)) * u) =
      fun u => bareD L e r.1 (Function.update z (kOf e d hd) 0) +
        prefD F γ L e r.1 (Function.update z (kOf e d hd) u) := by
  funext u
  rw [Fe_clock0 F par' γ L e r.1 h0, bareD_line e r.1 z d hd u]
  ring

end Rows

end QUT1Zero
