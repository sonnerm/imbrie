import imbrie.QUCoreBlock
import imbrie.QFEtR6Frz

/-! # QFEtM4 · the `CoreM4Out` supply from the BirthRun residuals (worker `et6-m4`, round six)

Log: `QF_ET_et6-m4.md`.

* (a) `coreM4Out_of_birthRun`: `QFEtR6Frz.CoreM4Out` at `S := boxCoords e (boxS … (k + 1) q.2.2)` from the
  residuals of `QUDRBirth.BirthRun.toBlock` (the structure `BirthRun` replaced by its fields).
* (b) `box_of_tested`: the box clause of `BirthRun` from `Tested`.
* (c) `coreM4Out_F3g`: (a) at `F3g`, `D*`.

The abbreviations `qOf`, `ycOf`, `zaOf`, `zbOf`, `SOf` are reducible and only name the expressions of
`QUCore.lamD_own`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical NNReal BigOperators
open MeasureTheory Set
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPCyl QPRun QPEvents QPObs QPT1Def

namespace QFEtM4
open QPT1Price QPRLT1 QPDR QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2aRun QUO2a I1OpStep
  I1OpRun I1WRun

section Abbrevs
variable {L : ℕ} (r : RowKey'') {k : ℕ}

/-- the birth `q` of `τ₀` -/
abbrev qOf (τ₀ : TIx L (birthsAt (decH r.1.1) k)) : PP.Iv × PP.Iv × PP.Iv :=
  (birthsAt (decH r.1.1) k).get τ₀.1

/-- the context `u|_{S∖B}` -/
abbrev ycOf (τ₀ : TIx L (birthsAt (decH r.1.1) k)) :
    I1FEmb.Cfg (RS.clip L (qOf r τ₀).2.2 \ RS.clip L (qOf r τ₀).2.1) :=
  I1FEmb.rs (RS.clip L (qOf r τ₀).2.2 \ RS.clip L (qOf r τ₀).2.1) (labL r.1.2.2.1)

/-- the inside label `u|_B` -/
abbrev zaOf (τ₀ : TIx L (birthsAt (decH r.1.1) k)) : BHFibers.Inside (RS.clip L (qOf r τ₀).2.1) :=
  (BHFibers.labels (RS.clip L (qOf r τ₀).2.1) (labL r.1.2.2.1)).1

/-- the inside label `v|_B` -/
abbrev zbOf (τ₀ : TIx L (birthsAt (decH r.1.1) k)) : BHFibers.Inside (RS.clip L (qOf r τ₀).2.1) :=
  (BHFibers.labels (RS.clip L (qOf r τ₀).2.1) (labL r.1.2.2.2)).1

end Abbrevs

/-- **(a)** The `CoreM4Out` supply from the residuals of `BirthRun.toBlock` (the fields of `BirthRun` as
hypotheses; `hG` dropped, `ha` kept). -/
theorem coreM4Out_of_birthRun (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') (k : ℕ) (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (D : Set (coords e → ℝ))
    (ω₀ : Disorder)
    (hsub : D ⊆ QPRLT1.Dr F par' γ L e r.1)
    (hB : (RS.clip L (qOf r τ₀).2.1).Nonempty)
    (hbox : ∀ x ∈ D,
      (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r.1 k x).st.k
        (qOf r τ₀).2.2).sites ⊆ resBox e)
    (z_ne : zaOf r τ₀ ≠ zbOf r τ₀)
    (S_ne : (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)).Nonempty)
    (m_le : F.bp.κB * (((F.P γ).a (k + 1) : ℕ) : ℝ) ≤ F.bp.κB * n / F.par.qm)
    (N_hom : ∀ x, ∀ u : ℝ, 0 < u →
      QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀)
          (dil (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)) u x) =
        u * QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x)
    (norm : ∀ x ∈ D, ∀ c ∈ QPDRP9.boxCoords e
        (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2),
      |x c| ≤ QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x)
    (herm : ∀ x, 0 < QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x →
      (QUDRBirth.birthSlice F par' γ L e r.1 k (qOf r τ₀) (ycOf r τ₀)
        (dil (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2))
          (QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x)⁻¹ x)).IsHermitian)
    (hom : ∀ x ∈ D, 0 < QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x →
      QUDRBirth.SpecHomN
        (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2))
        (QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀))
        (fun z => QUDRBirth.reidx (QUDRBirth.birthSlice F par' γ L e r.1 k (qOf r τ₀) (ycOf r τ₀) z)) x)
    (ha : (F.P γ).a (k + 1) = F.par.a (k + 1))
    (hrad : ∀ x ∈ D, 0 < QUDRBirth.birthRad F par' γ L e r.1 k (qOf r τ₀) x) :
    QFEtR6Frz.CoreM4Out F par' γ L e n r τ₀ D
      (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)) := by
  have R : QUDRBirth.BirthRun F par' γ L e n r.1 D k (qOf r τ₀) (ycOf r τ₀) :=
    ⟨hsub, List.get_mem _ _, hB, hbox⟩
  set B := R.toBlock (zaOf r τ₀) (zbOf r τ₀) z_ne
    (QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)) S_ne m_le N_hom
    norm herm hom with hB'
  refine ⟨B.toM4, rfl, ha, fun x hx => ?_⟩
  obtain ⟨hA, -⟩ := QUDRBirth.gap_of_gapOK (ycOf r τ₀) R.hB
    (QUDRBirth.gapOK_of_Dr (R.sub hx) R.mem (R.box x hx))
  have hA' : (BHFibers.slice (RS.clip L (qOf r τ₀).2.1)
      (birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r.1 k x) (qOf r τ₀).1 (qOf r τ₀).2.1)
      (I1WRun.ctxOut (RS.clip L (qOf r τ₀).2.1) (RS.clip L (qOf r τ₀).2.2) (ycOf r τ₀))).IsHermitian := hA
  rw [QUDRBirth.BirthBlock.eigΛ_eq B hx (hrad x hx) hA, QUCore.lamD_own F par' γ L e r.1 x k τ₀]
  unfold I1WRun.lam
  rw [dite_eq_left hA']
  rfl


/-- **(b)** The box clause of `BirthRun` from `Tested`: the box at the post-pass clock `k + 1`
(`QUDRBirth.zL_k`). -/
theorem box_of_tested {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (h : QUGCbStmt.Tested F γ L e r x k q) :
    (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k q.2.2).sites ⊆
      resBox e := by
  rw [QUDRBirth.zL_k]
  exact h.2.2

section F3g
open QXFinal3
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)

/-- **(c)** `coreM4Out_of_birthRun` at `F3g`, `par' = qStar.par1`, `D = D*`: `hsub` from `dStar_sub`,
`hbox` from `Tested` at every point of `D*` (via (b)). -/
theorem coreM4Out_F3g (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (k : ℕ)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (ω₀ : Disorder)
    (hB : (RS.clip L (qOf r τ₀).2.1).Nonempty)
    (htest : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUGCbStmt.Tested (F3g Crec P QUConst.qStar) γ L e r.1 x k (qOf r τ₀))
    (z_ne : zaOf r τ₀ ≠ zbOf r τ₀)
    (S_ne : (QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
      ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)).Nonempty)
    (m_le : (F3g Crec P QUConst.qStar).bp.κB * ((((F3g Crec P QUConst.qStar).P γ).a (k + 1) : ℕ) : ℝ) ≤
      (F3g Crec P QUConst.qStar).bp.κB * n / (F3g Crec P QUConst.qStar).par.qm)
    (N_hom : ∀ x, ∀ u : ℝ, 0 < u →
      QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀)
          (dil (QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
            ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)) u x) =
        u * QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) x)
    (norm : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
        ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2),
      |x c| ≤ QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) x)
    (herm : ∀ x, 0 < QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k
        (qOf r τ₀) x →
      (QUDRBirth.birthSlice (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀)
        (ycOf r τ₀)
        (dil (QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
          ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2))
          (QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) x)⁻¹
          x)).IsHermitian)
    (hom : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      0 < QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) x →
      QUDRBirth.SpecHomN
        (QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
          ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2))
        (QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀))
        (fun z => QUDRBirth.reidx (QUDRBirth.birthSlice (F3g Crec P QUConst.qStar)
          QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) (ycOf r τ₀) z)) x)
    (hrad : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      0 < QUDRBirth.birthRad (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 k (qOf r τ₀) x) :
    QFEtR6Frz.CoreM4Out (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r τ₀
      (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (QPDRP9.boxCoords e (I1WRun.boxS (F3g Crec P QUConst.qStar).bp
        ((F3g Crec P QUConst.qStar).Pr γ ω₀) 0 L (k + 1) (qOf r τ₀).2.2)) :=
  coreM4Out_of_birthRun (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r k τ₀ _ ω₀
    (fun _ hx => (QCDom.dStar_sub _ _ _ _ _ _ _ hx).1) hB
    (fun x hx => box_of_tested (htest x hx)) z_ne S_ne m_le N_hom norm herm hom rfl hrad

/-- The third conjunct of `CoreM4Out` at `D = D*` has exactly the type of the `hlam` field of
`QFEtR6Frz.CoreDisjunctR6Stmt`. -/
example (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (k : ℕ)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (S : Finset (coords e))
    (h : QFEtR6Frz.CoreM4Out (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r τ₀
      (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) :
    ∃ M : QUDRBirth.CoreM4 (F3g Crec P QUConst.qStar) γ e n
        (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r),
      M.S = S ∧
      (∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        QPDR.eigΛ M.K M.ia M.ib x =
        QUCore.lamD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (ownAt (F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀) := by
  obtain ⟨M, hS, -, hlam⟩ := h
  exact ⟨M, hS, fun x hx => hlam x hx⟩

end F3g

end QFEtM4

#print axioms QFEtM4.coreM4Out_of_birthRun
#print axioms QFEtM4.box_of_tested
#print axioms QFEtM4.coreM4Out_F3g
