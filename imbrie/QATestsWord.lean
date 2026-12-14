import imbrie.QATestsPersist

/-! # Ordinary grade floor for local runs

The initial ordinary floor comes from the prefix recurrence at arbitrary
masks and sample points, and is preserved at every clock of the local run.
-/

set_option autoImplicit false

noncomputable section

namespace QATests

open MBL ImbrieModel PX PX.RS PX.SB PX.FC

variable {L : ℕ} {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- The initial ordinary floor uses just the prefix recurrence, so
it applies at arbitrary masks and sample points. -/
theorem local_floor_zero (P : PX.Params) (n : Birth.Stage.Numerics) (m : ℤ → Bool)
    (ω : Disorder) (plus : Config L) (i : (startStYm P n m ω 0 L plus).ord.idx) :
    P.a 1 ≤ ((startStYm P n m ω 0 L plus).ord.entry i).grade := by
  have hfloor : ∀ k, K P < ((ordFamYm P n m ω 0 L).term k).degree := by
    rintro (k | k)
    · exact Prefix.run_floor _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)
    · exact w_tailFam_floor _ k
  change P.a 1 ≤ (I1ZDefs.ordRT _ i.1).deg
  rw [(QUSup.ord_metaYm P n m ω 0 L i.1).1]
  have hh : P.a 1 - 1 < (ordTermYm P n m ω 0 L i.1).degree :=
    hfloor ((ordIsoYm P n m ω 0 L).e.symm i.1.1)
  omega

/-- The local run has the ordinary grade floor at every clock, for
any point, history and diagonalization rule. -/
theorem local_floor (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (par' : I1FRun.Params) (L : ℕ) (e : CD.Key) (r : QPT1Price.RowKey)
    (D : Diag L) (x : QPT1Price.coords e → ℝ) (s : ℕ) :
    ∀ i : (QUGCbStmt.runLD F par' γ L e r D x s).Y.st.ord.idx,
      (F.Pr γ (QPRLT1.ofBox e x)).a (QUGCbStmt.runLD F par' γ L e r D x s).Y.st.k ≤
        ((QUGCbStmt.runLD F par' γ L e r D x s).Y.st.ord.entry i).grade := by
  induction s with
  | zero => exact local_floor_zero (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) (F.plus L)
  | succ s ih =>
    have hP := PX.SJ.withRq_valid F.bp (F.P γ) (QPRLT1.ofBox e x) 0 hL.valid
    have hG := QULj.gf_wRunC (par := par') (W := QPT1Def.WT F par' γ (QPRLT1.ofBox e x)) (D := D) (ω := QPRLT1.ofBox e x) (o := 0)
      (Y0 := fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e r) (QPRLT1.ofBox e x) 0 L (F.plus L))
      (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1) rfl (QPRLT1.decH_sorted r.1) hP
      (QULj.pendGF_startStYm _ _ _ _ _ _ _) (QULj.gf_startStYm _ _ _ _ _ _ _) s
    let X := QUGCbStmt.runLD F par' γ L e r D x s
    let P := F.Pr γ (QPRLT1.ofBox e x)
    have hfl := QRCLS.floor_cpassC P hP X.Y (I1WTRun.compPrimT par' P X.F X.gt X.Y.st)
      (I1JPass.IsLongF P X.Y.st) hG ih
    exact QRCLS.floor_stepData P D (QUGCdStmt.passD F par' γ L e r D x s) (QUGCbStmt.runLD F par' γ L e r D x (s+1)).F
      (I1OpRun.birthsAt (QPRLT1.decH r.1) s) hfl

end QATests
