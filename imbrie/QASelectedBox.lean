import imbrie.QASelectedSep

/-! # The full birth radius and both sites of its incoming bond are protected -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP

namespace QAProtected
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "H₀" => QPRLT1.decH (Prod.fst (Prod.fst r))
variable {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)}

variable {Q : PP.Iv}
local notation "B₀" => I1WRun.boxS (QPRun.RuleFam.bp F₀) (QPRun.RuleFam.P F₀ γ) 0 L (k+1) (I1VCompose.tS τ)

theorem box_upper (I : PP.Iv) (d : ℕ) (hh : 0 ≤ I.hi) :
    (boxOf 0 L I d).hi ≤ I.hi + d := by
  have hl := I.le
  unfold boxOf Birth.Geometry.Ival.clip absIv Birth.Geometry.Ival.ofEnds Birth.Geometry.Ival.pad
    Birth.Geometry.Ival.hi
  simp only [zero_add]
  push_cast
  omega

theorem guard_width (hreg : Register H₀ Q) (τ : I1OpStep.TIx L (I1OpRun.birthsAt H₀ k)) :
    ((I1VCompose.tS τ).len : ℤ) ≤ 216 * (QPConstEx.aT (k+1) : ℤ) := by
  have hm := rec_mem (show QFEtM4.qOf r τ ∈ I1OpRun.birthsAt H₀ k from List.get_mem _ _)
  have h := FH.LAdm.glen hreg _ hm
  change (I1VCompose.tS τ).len ≤ ⌊(216 : ℝ) * (QPConstEx.aT (k+1) : ℝ)⌋₊ at h
  have he : (216 : ℝ) * (QPConstEx.aT (k+1) : ℝ) = ((216 * QPConstEx.aT (k+1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [he,Nat.floor_natCast] at h
  exact_mod_cast h

theorem pad_bound : QPGeoFz.padK (QXFinal3.F3g Crec P QUConst.qStar) γ k ≤ 42371 * QPConstEx.aT (k+1) :=
  QPPiv9b.pad_le_F3 (P := P) (q := QUConst.qStar) (γ := γ) k

theorem column_bound {J : ℕ} (h : QAChoose.Selected J r k τ) (hreg : Register H₀ Q)
    {c : QPT1Price.coords e} (hc : c ∈ QARadial.columns e B₀) :
    (I1OpStep.tB τ).lo - 50000 * (QPConstEx.aT (k+1) : ℤ) ≤ c.1.1 ∧
    c.1.1 ≤ (I1OpStep.tB τ).hi + 50000 * (QPConstEx.aT (k+1) : ℤ) := by
  obtain ⟨d,_,hd⟩ := h.meets
  have he : (I1OpStep.tB τ).Sub (I1VCompose.tS τ) :=
    FH.LAdm.BS hreg _ (rec_mem (show QFEtM4.qOf r τ ∈ I1OpRun.birthsAt H₀ k from List.get_mem _ _))
  have hs := (mem_clip.mp hd).1
  have ht := (mem_clip.mp hd).2
  have hl := guard_width hreg τ
  rw [QPPiv9b.len_eq] at hl
  have hp := pad_bound (Crec := Crec) (P := P) (γ := γ) (k := k)
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (QARadial.columns_sub _ _ hc)).2
  let I := I1VCompose.tS τ
  let m := QPGeoFz.padK F₀ γ k
  change (boxOf 0 L I m).lo - 1 ≤ c.1.1 at h1
  change c.1.1 ≤ (boxOf 0 L I m).hi at h2
  have hI : 0 ≤ I.hi := le_trans (Int.natCast_nonneg _) (ht.trans he.2)
  rw [QPKeys.boxOf_lo] at h1
  have hu := h2.trans (box_upper I m hI)
  have hlow := he.1
  have hupp := he.2
  have := QPConstEx.aT_ge k
  dsimp [I,m] at hu h1
  constructor <;> omega

end QAProtected
