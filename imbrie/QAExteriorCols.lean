import imbrie.QASelectedBox
import imbrie.QPRLT1

/-! # Two exterior intervals see none of the varied coordinates -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRLT1

namespace QAProtected
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "H₀" => decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (decH r.1.1) k)}

variable {Q : PP.Iv}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)


theorem off_box {F : QPRun.RuleFam} {b : FH.BirthRec} {x y : QPT1Price.coords e → ℝ}
    {S : Finset (QPT1Price.coords e)} (ho : ∀ c, c ∉ S → x c = y c)
    (hf : ∀ z ∈ QUBxRowsRef.bbox F γ L b.k b.S, ∀ c ∈ S,
      (c.1.1 : ℤ) + 1 < z ∨ z < c.1.1) :
    QRM11L.AgreeRd F γ L b (ofBox e x) (ofBox e y) := by
  have eq : ∀ z ∈ QUBxRowsRef.bbox F γ L b.k b.S, ∀ w : ℤ, z-1 ≤ w → w ≤ z →
      (ofBox e x).1 w = (ofBox e y).1 w ∧ (ofBox e x).2.1 w = (ofBox e y).2.1 w ∧
        (ofBox e x).2.2 w = (ofBox e y).2.2 w := by
    intro z hz w h1 h2
    by_cases hw : w ∈ CD.box e
    · have h : ∀ i, x (QFEtCol.mk e hw i) = y (QFEtCol.mk e hw i) := by
        intro i
        apply ho
        intro hc
        have hh : w+1 < z ∨ z < w := hf z hz _ hc
        omega
      simp [ofBox,QPT2Cat.ofSample,hw,QFEtCol.mk] at h ⊢
      exact ⟨h 0,h 1,h 2⟩
    · simp [ofBox,QPT2Cat.ofSample,hw]
  exact ⟨fun z hz => eq z hz z (by omega) le_rfl,
    fun hz => (eq 0 hz (-1) (by omega) (by omega)).2.2⟩

def exteriorRec (m : ℕ) (I : PP.Iv) : FH.BirthRec := ⟨m,I,I,I⟩

def Far (B : PP.Iv) (k : ℕ) (I : PP.Iv) : Prop :=
  I.hi ≤ B.lo - 500000 * (QPConstEx.aT (k+1) : ℤ) ∨
    B.hi + 500000 * (QPConstEx.aT (k+1) : ℤ) ≤ I.lo

omit [QRPC.Adm Crec] in
theorem off_far {J : ℕ} (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q)
    {I : PP.Iv} (hi : 0 ≤ I.hi) (hf : Far (I1OpStep.tB τ) k I)
    {x y : QPT1Price.coords e → ℝ} (ho : ∀ c, c ∉ QARadial.columns e B₀ → x c = y c) :
    QRM11L.AgreeRd F₀ γ L (exteriorRec (k+1) I) (ofBox e x) (ofBox e y) := by
  refine off_box ho ?_
  intro z hz c hc
  obtain ⟨h1,h2⟩ := column_bound h hreg hc
  have hp := pad_bound (Crec := Crec) (P := P) (γ := γ) (k := k+1)
  let m := QPGeoFz.padK F₀ γ (k+1)
  have hz' : z ∈ (boxOf 0 L I m).sites := hz
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hz'
  rw [QPKeys.boxOf_lo] at hl
  have hu' := hu.trans (box_upper I m hi)
  have hr := (QPConstEx.aT_ratio_nat (k+1)).2
  have ha := QPConstEx.aT_ge k
  dsimp [m] at hl hu'
  unfold Far at hf
  omega

end QAProtected
