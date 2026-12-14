import imbrie.QRCC0

/-! # Specialization of the auxiliary localization estimates to interior masks -/

set_option autoImplicit false
namespace QAInside
open scoped Classical
open ImbrieModel PX

def rowMask (e : CD.Key) (r : QPT1Price.RowKey) (y : ℤ) : Bool :=
  decide (y ∈ r.2.1 ∧ y ∈ QPT1Def.resBox e)

def classMask (Q : Finset ℤ) (c : QPT2Cat.T2Class) (y : ℤ) : Bool :=
  decide (y ∈ c.mask ∧ y ∈ Q)

variable {L : ℕ}

theorem agrees₁ {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (hle : CD.lo e + 1 ≤ CD.hi e) :
    LR.MaskAgree L ⟨CD.lo e + 1, CD.hi e, hle⟩ 0 μ (rowMask e r) := by
  intro i h1 h2
  simp only at h1 h2
  have hx : ((i : ℕ) : ℤ) ∈ QPT1Def.resBox e := Finset.mem_Icc.mpr ⟨h1,h2⟩
  unfold rowMask
  rw [← hW.2.2.2.2.2.2]
  simp [QPT1Price.maskQ,hx]

theorem agrees₂ {F : QPRun.RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ} {e : CD.Key}
    {c : QPT2Cat.T2Class} (hc : QPRLT2.LocData F γ L ω j e c) (hle : CD.lo e + 1 ≤ CD.hi e) :
    LR.MaskAgree L ⟨CD.lo e + 1, CD.hi e, hle⟩ 0 (PX.SB.mask (F.n γ) ω) (classMask (QPT2Cat.Qu e) c) := by
  intro i h1 h2
  simp only at h1 h2
  have hx : ((i : ℕ) : ℤ) ∈ QPT2Cat.Qu e := Finset.mem_Icc.mpr ⟨h1,h2⟩
  unfold classMask SB.mask Birth.Stage.hardMask
  rw [decide_eq_decide]
  simp [hx,QULg.mem_mask_iff hc]

theorem agrees {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key}
    {c : QPT2Cat.T2Class} (hc : QPRLT2.LocData F γ L ω j e c) (r : QPT1Price.RowKey)
    (hr : r.2.1 = QPT1Price.maskQ e (SB.mask (F.n γ) ω)) :
    classMask (QPT2Cat.Qu e) c = rowMask e r := by
  funext y
  unfold rowMask classMask
  rw [decide_eq_decide, hr, QRCC0.resBox_eq_Qu]
  by_cases hq : y ∈ QPT2Cat.Qu e
  · have h1 := QULg.mem_mask_iff hc (x := y)
    simp [QPT1Price.maskQ,QRCC0.resBox_eq_Qu,hq,h1,SB.mask,Birth.Stage.hardMask]
  · simp [hq]

theorem inside_of_true {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j)
    {y : ℤ} (_hy1 : CD.lo e + 1 ≤ y) (_hy2 : y ≤ CD.hi e)
    (h : rowMask e r y = true) : μ y = true := by
  have hh := (of_decide_eq_true h).1
  rw [← hW.2.2.2.2.2.2] at hh
  exact (Finset.mem_filter.mp hh).2

def PtD (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : QPT1Price.RowKey) (y : QPT1Price.coords e → ℝ) : Prop :=
  (∀ z ∈ CD.box e, 0 ≤ z → QPCyl.BlockUnit (QPRLT1.ofBox e y) z) ∧
    (∀ z ∈ QPT1Def.resBox e, z ∈ r.2.1 → (F.n γ).τ0 ≤ |transverse (QPRLT1.ofBox e y) z|) ∧
    QPT1Def.BirthTestsIn F par' γ L (QPRLT1.ofBox e y) (rowMask e r) (QPRLT1.decH r.1) e

theorem ptD_of_dom {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {e : CD.Key} {c : QPT2Cat.T2Class} {r : QPT1Price.RowKey}
    (hm : classMask (QPT2Cat.Qu e) c = rowMask e r) {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hD : QPT2Cat.ofSample (QPT2Cat.QuC e) x ∈ QPT2Cat.Dom T F γ L (QPT2Cat.Qu e) c)
    (hx : QPT1Def.BirthTestsIn F par' γ L (QPT2Cat.ofSample (QPT2Cat.QuC e) x) (rowMask e r) (QPRLT1.decH r.1) e) :
    PtD F par' γ L e r (QPMR2.extB e x) := by
  rw [PtD, QPMR2.ofBox_extB]
  refine ⟨fun z hz hz0 => ?_, fun z hzQ hz => ?_, hx⟩
  · by_cases hq : z ∈ QPT2Cat.Qu e
    · exact hD.1 z hq
    · have hC : z ∉ QPT2Cat.QuC e := by
        unfold QPT2Cat.QuC
        split_ifs with h
        · exfalso
          apply hq
          simp only [CD.box, Finset.mem_Icc] at hz
          simp only [QPT2Cat.Qu, Finset.mem_Icc]
          omega
        · exact hq
      simp [QPCyl.BlockUnit, QPT2Cat.ofSample, hC, field, transverse, bond]
  · have h1 : classMask (QPT2Cat.Qu e) c z = true := by
      rw [hm]
      unfold rowMask
      simp [hz,hzQ]
    have hzc : z ∈ c.mask := by
      unfold classMask at h1
      have hzQ' : z ∈ QPT2Cat.Qu e := hzQ
      simpa [hzQ'] using h1
    exact hD.2.1 z hzc hzQ

end QAInside

