import imbrie.QAInsideMasks
import imbrie.QAPairMask
import imbrie.QAPrefixBound
import imbrie.QASourceAtoms

/-! # Prefix comparisons for interior masks -/

set_option autoImplicit false
noncomputable section
namespace QAInside
open scoped Classical
open ImbrieModel PX

section
variable {e : CD.Key} {r : QPT1Price.RowKey} {x : QPT1Price.coords e → ℝ}
theorem lower_at {τ : ℝ} (ht : τ ≤ 1) (hx : x ∈ QPDR.Prod (QPDRA.Ar τ e r))
    {L : ℕ} (a : I1ZRoster.RT L) (ha : QULa.HardRT (rowMask e r) 0 a)
    {i : ℤ} (hi : a.visit.Mem i) (hl : CD.lo e < i) :
    τ ≤ QAPair.rad 0 (QPRLT1.ofBox e x) a.visit := by
  have hp : τ ≤ |transverse (QPRLT1.ofBox e x) i| := by
    by_cases hb : i ∈ CD.box e
    · have hq : i ∈ QPT1Def.resBox e := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hb).2⟩
      have hm := ha i hi.1 hi.2
      simp [rowMask, hq] at hm
      rw [QUPreLine.transverse_ofBox_mem e _ hb]
      exact QUJetPref.hard_of_prod hx hb hq hm
    · rw [QUPreLine.transverse_ofBox_not_mem e _ hb, abs_one]
      exact ht
  exact hp.trans (QUJetOcc.abs_transverse_le_radius _
    (QUJetOcc.mem_sites (by rw [QUJetOcc.box_mem_iff, sub_zero]; exact hi)))

end
section
open QASourceAtoms
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ} {L : ℕ}
  {e : CD.Key} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar

theorem line (hγ : (F₀).InRange γ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e)
    (z : QPT1Price.coords e → ℝ) (hz : z ∈ QPDR.Prod (QPDRA.Ar ((F₀).n γ).τ0 e r.1)) (s t : ℝ) :
    let ω := fun u => QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)
    bill ((F₀).P γ) ((F₀).n γ) (rowMask e r.1) 0 L (ω s) (ω t) ≤ 1 / 80 * |t - s| := by
  intro ω
  by_cases hard : ((d : ℕ) : ℤ) ∈ r.1.2.1
  swap
  · have hy : rowMask e r.1 ((d : ℕ) : ℤ) = false := by simp [rowMask, hard]
    rw [still _ _ _ _ _ (QUPreLine.line_pivot e z d hd) hy (QUPreLine.onlyField_pivot e z d hd)]
    positivity
  obtain ⟨hτ, hε, he1, ha, hb⟩ := QAPrefixBound.ready hγ
  let p := (F₀).P γ
  let nm := (F₀).n γ
  let ee := nm.ε ^ nm.κpre
  have hl : 0 < nm.τ0 * ee := mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have h := QUJetPref.hyp_ofBox F₀ γ e r.1 hz d hd hdQ hard (C := 1) (C₁ := 24)
    QUJetCalc.witness_abs_le QUJetCalc.witness_abs_deriv_le hτ hε he1
  have hP := QUJetPref.prefixBase_eq (QUJetPref.setup p nm 0) (QUJetPref.setup_ratio _ _ _ hτ) (PX.SB.K p)
  have hBP : |p.γ| * (3 * (1 + 24) / ee) * AFCountInduct.prefixBase (QUJetPref.setup p nm 0) (PX.SB.K p) ≤ 1 :=
    by rw [hP]; exact ha
  have hm := estimate p nm (rowMask e r.1) 0 L ω h hl hBP s t
  rw [hP] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [inv_mul_le_iff₀ hl]
  exact hb.trans_eq (by rw [div_eq_mul_inv, one_div])
end
section
variable {L : ℕ} {e : CD.Key} {x : QPT1Price.coords e → ℝ}
theorem book_floor {σ : ℝ} {w : QPT1Price.RowKey}
    (h : x ∈ QPDR.Prod (QPDRA.Ar σ e w)) {Y : PW.GState L} {K : Finset (Fin L)}
    (hk : ∀ z ∈ K, (z.val : ℤ) ∈ QPT1Def.resBox e)
    (hh : PX.SH.HardInv 1 (LR.omegaOfMask (rowMask e w)) 0 Y) (i : Y.st.ord.idx)
    (hi : Y.st.part.phys (Y.st.ord.entry i).book ⊆ K) :
    ∃ z ∈ Y.st.part.phys (Y.st.ord.entry i).book, σ ≤ |transverse (QPRLT1.ofBox e x) (0 + z.val)| := by
  obtain ⟨z,hz,hm⟩ := hh.ord i
  have hk' := hk _ (hi hz)
  have hc := QPRLT1.resBox_subset_box e hk'
  have hu : rowMask e w z.val = true := by
    by_contra hn
    simp [transverse,LR.omegaOfMask,hn] at hm
    norm_num at hm
  simp [rowMask,hk'] at hu
  refine ⟨z,hz,?_⟩
  rw [zero_add,QUPreLine.transverse_ofBox_mem e x hc]
  exact QUJetPref.hard_of_prod h hc hk' hu
end
section
def prefixValue (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : QPT1Price.RowKey)
    (x : QPT1Price.coords e → ℝ) : ℝ :=
  QUT1Zero.prefE (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (rowMask e r) (QPRLT1.ofBox e x) 0 L (QPRLT1.labL r.2.2.1) -
    QUT1Zero.prefE (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (rowMask e r) (QPRLT1.ofBox e x) 0 L (QPRLT1.labL r.2.2.2)

variable (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : QPT1Price.RowKey)
theorem prefD_line_soft (z : QPT1Price.coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (_hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hsoft : ((d : ℕ) : ℤ) ∉ r.2.1) (u : ℝ) :
    prefixValue F γ L e r (Function.update z (QUT1Zero.kOf e d hd) u) =
      prefixValue F γ L e r (Function.update z (QUT1Zero.kOf e d hd) 0) := by
  have hω := QUPreLine.line_pivot e z d hd
  have hf := QUPreLine.onlyField_pivot e z d hd
  have hy : rowMask e r ((d : ℕ) : ℤ) = false := by
    simp [rowMask, hsoft]
  show QUT1Zero.prefE (F.P γ) (F.n γ) (rowMask e r) (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)) 0 L
        (QPRLT1.labL r.2.2.1) -
      QUT1Zero.prefE (F.P γ) (F.n γ) (rowMask e r) (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)) 0 L
        (QPRLT1.labL r.2.2.2) =
    QUT1Zero.prefE (F.P γ) (F.n γ) (rowMask e r) (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) 0)) 0 L
        (QPRLT1.labL r.2.2.1) -
      QUT1Zero.prefE (F.P γ) (F.n γ) (rowMask e r) (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) 0)) 0 L
        (QPRLT1.labL r.2.2.2)
  have h1 := QUPreLine.prefE_still hω (F.P γ) (F.n γ) (rowMask e r) 0 L (QPRLT1.labL r.2.2.1)
    (y₀ := ((d : ℕ) : ℤ)) (by simpa using hy) (by simpa using hf) u
  have h2 := QUPreLine.prefE_still hω (F.P γ) (F.n γ) (rowMask e r) 0 L (QPRLT1.labL r.2.2.2)
    (y₀ := ((d : ℕ) : ℤ)) (by simpa using hy) (by simpa using hf) u
  rw [h1, h2]
end
section
variable {L : ℕ} {e : CD.Key} {γ : ℝ}
theorem geo_mask {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {c : QPT2Cat.T2Class}
    {w : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ} (hτ : (F.n γ).τ0 ≤ 1) (h : w ∈ QPBXTCCertP.domR T F γ L e c) :
    QAPair.PhysicalMask (F.n γ).τ0 (classMask (QPT2Cat.Qu e) c) (QPT2Cat.QuC e) w := by
  intro i hi
  by_cases hm : i ∈ QPT2Cat.Qu e
  · refine ⟨(h.1 i hm).2.1, fun hh => h.2.1 i ?_ hm⟩
    simpa [classMask, hm] using hh
  · have hn : i ∉ QPT2Cat.QuC e := by rw [QPT2Cat.mem_QuC_iff]; simp [hm]; omega
    simp only [transverse, QPT2Cat.ofSample, dite_eq_right hn, abs_one]
    exact ⟨le_rfl,fun _ => hτ⟩
end
end QAInside
