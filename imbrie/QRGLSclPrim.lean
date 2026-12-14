import imbrie.I1FHom
import imbrie.QRGLScl
import imbrie.QRGLSclPrimSc
import imbrie.QPMRPrimD

/-! # QRGLSclPrim · proof of `QRGLScl.SclPrimStmt` (the completed primitives scale: `gd` by `t`, shells equal). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP

namespace QRGLScl.PrimAux

variable {L : ℕ}

theorem rad_smul' {t : ℝ} (ht : 0 < t) (ω : Disorder) (Q : Birth.Geometry.Ival) :
    rad (QRM11L.smulD t ω) Q = t * rad ω Q := by
  unfold rad Birth.Records.radius
  have : (∑ x ∈ Q.sites, (field (QRM11L.smulD t ω) x ^ 2 +
        transverse (QRM11L.smulD t ω) x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (QRM11L.smulD t ω) k ^ 2) =
      t ^ 2 * (∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [field, transverse, QRM11L.smulD]; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [bond, QRM11L.smulD]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

theorem rq_smul (F : QPRun.RuleFam) (γ : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder)
    (Q : PX.Partition L) (B : Finset (Fin Q.n)) (k : ℕ) :
    (F.Pr γ (QRM11L.smulD t ω)).rq L Q B k = t * (F.Pr γ ω).rq L Q B k := by
  show PX.RT.rqW F.bp (F.P γ) (QRM11L.smulD t ω) 0 L Q B k = t * PX.RT.rqW F.bp (F.P γ) ω 0 L Q B k
  unfold PX.RT.rqW
  exact rad_smul' ht _ _

theorem S_same {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e) :
    (x'.Y.st.S : Op L) = x.Y.st.S := by
  rw [QPMRPrimD.S_eq e, QPMRPrimD.S_eq (I1QRel.RIso.refl x.Y)]
  simp only [hv.gate]
  rfl

theorem phys_same {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e)
    (W : Op L) : I1OpPhys.phys x'.Y.st W = I1OpPhys.phys x.Y.st W := by
  show star (x'.Y.st.S : Op L) * W * (x'.Y.st.S : Op L) = star (x.Y.st.S : Op L) * W * x.Y.st.S
  rw [S_same e hv]

theorem phys_smul (X : PX.State L) (c : ℂ) (W : Op L) :
    I1OpPhys.phys X (c • W) = c • I1OpPhys.phys X W := by
  show star (X.S : Op L) * (c • W) * (X.S : Op L) = c • (star (X.S : Op L) * W * X.S)
  rw [mul_smul_comm, smul_mul_assoc]


theorem tabSum_scale {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e)
    (K : Finset (Fin L)) :
    I1TCover.tabSum x'.Y.st K = (t : ℂ) • I1TCover.tabSum x.Y.st K := by
  rw [QPMRPrimD.tabSum_eq e K]
  unfold I1TCover.tabSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv.atom, phys_smul, phys_same e hv]

theorem coreOfReg_scale {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e)
    (hg : GtScl t x.gt x'.gt) (Pc : PP.Core) :
    I1TCover.coreOfReg x'.Y.st x'.gt Pc = I1FHom.scaleCore t (I1TCover.coreOfReg x.Y.st x.gt Pc) := by
  unfold I1TCover.coreOfReg I1FHom.scaleCore
  simp only [tabSum_scale e hv, hg Pc.iv]

theorem coreList_scale {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e)
    (hg : GtScl t x.gt x'.gt) (F : PP.Reg) :
    I1TCover.coreList x'.Y.st F x'.gt = (I1TCover.coreList x.Y.st F x.gt).map (I1FHom.scaleCore t) := by
  unfold I1TCover.coreList
  rw [List.map_map]
  exact List.map_congr_left fun Pc _ => coreOfReg_scale e hv hg Pc

theorem TmapL_scale (par : I1FRun.Params) {t : ℝ} (ht : t ≠ 0) (cl : List (I1FRun.Core L)) (V : Op L) :
    I1TCover.TmapL par (cl.map (I1FHom.scaleCore t)) ((t : ℂ) • V) =
      (t : ℂ) • I1TCover.TmapL par cl V := by
  unfold I1TCover.TmapL
  have : I1TCover.freeL (cl.map (I1FHom.scaleCore t)) = I1TCover.freeL cl := by
    ext i
    simp [I1TCover.freeL, I1FHom.scaleCore]
  rw [this, I1FTens.pinch_smul, I1FHom.Tlist_scale par cl ht]

theorem gd_scale (par' : I1FRun.Params) (P P' : PX.Params) {t : ℝ} (ht : 0 < t)
    {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e) (hF : x'.F = x.F)
    (hg : GtScl t x.gt x'.gt) (i : x.Y.st.ord.idx) :
    (I1WTRun.compPrimT par' P' x'.F x'.gt x'.Y.st).gd (e.eo i) =
      (t : ℂ) • (I1WTRun.compPrimT par' P x.F x.gt x.Y.st).gd i := by
  show I1WTRun.splitT par' x'.Y.st x'.F x'.gt (x'.Y.st.ord.entry (e.eo i)).op =
    (t : ℂ) • I1WTRun.splitT par' x.Y.st x.F x.gt (x.Y.st.ord.entry i).op
  unfold I1WTRun.splitT
  rw [hF, S_same e hv, phys_same e hv, hv.ord, phys_smul, coreList_scale e hv hg,
    TmapL_scale par' ht.ne']
  simp only [mul_smul_comm, smul_mul_assoc]


theorem goff_scale {t : ℝ} {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e)
    (i : x.Y.st.ord.idx) :
    Weak.goff x'.Y.st (e.eo i) = (t : ℂ) • Weak.goff x.Y.st i := by
  unfold Weak.goff Weak.gd
  rw [hv.ord]
  ext a b
  simp only [pinch, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

theorem A_scale (F : QPRun.RuleFam) (γ : ℝ) {ω : Disorder} {t : ℝ} (ht : 0 < t)
    {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e) (y : Config L)
    (i : x.Y.st.ord.idx) (s : ShellIx x.Y.st.aIdx) :
    Weak.A (F.Pr γ (QRM11L.smulD t ω)) { x'.Y.st with plus := y } (e.eo i)
        (I1QNat.smap e.ea s) =
      Weak.A (F.Pr γ ω) { x.Y.st with plus := y } i s := by
  rw [QPMRPrimA.A_eq]
  refine (QPMRPrimA.roster_shell (I1ZDefs.rosterView x.Y) (I1ZDefs.rosterView x'.Y) e.ea e.eo e.ep
    e.eg e.view (hA := x.Y.st.aFin) (hA' := x'.Y.st.aFin)
    (fun Q B k g => PX.fW (F.Pr γ (QRM11L.smulD t ω)).χ
      ((F.Pr γ (QRM11L.smulD t ω)).rq L Q B k * (F.Pr γ (QRM11L.smulD t ω)).δ g)) y
    (fun j z => ((x'.Y.st.atom j).op z z).re) (Weak.goff x'.Y.st (e.eo i)) i s).trans ?_
  rw [QPMRPrimA.A_eq, goff_scale e hv]
  let _ : Fintype x.Y.st.aIdx := x.Y.st.aFin
  have hsc : Sc 1 t (fW (F.Pr γ ω).χ ((F.Pr γ ω).rq L x.Y.st.part (x.Y.st.ord.entry i).book x.Y.st.k *
        (F.Pr γ ω).δ (x.Y.st.ord.entry i).grade))
      (fW (F.Pr γ (QRM11L.smulD t ω)).χ
        ((F.Pr γ (QRM11L.smulD t ω)).rq L x.Y.st.part (x.Y.st.ord.entry i).book x.Y.st.k *
          (F.Pr γ (QRM11L.smulD t ω)).δ (x.Y.st.ord.entry i).grade)) := by
    rw [rq_smul F γ ht, mul_assoc]
    exact fW_Sc _ ht _
  exact kShell_scale (ι := x.Y.st.aIdx) x.Y.st.part y (x.Y.st.ord.entry i).book
    (fun j => (x.Y.st.atom j).book) (fun j z => ((x.Y.st.atom j).op z z).re)
    (fun j z => ((x'.Y.st.atom (e.ea j)).op z z).re) ht (fun j z => by simp [hv.atom]) hsc
    (Weak.goff x.Y.st i) s


theorem coreUnits_scale {t : ℝ} {g g' : PP.Iv → ℝ × ℝ} (hg : GtScl t g g') (F : PP.Reg) :
    (I1WPrim.coreUnits F g' : I1WPrim.Units L) = I1WPrim.coreUnits F g := by
  unfold I1WPrim.coreUnits
  refine List.map_congr_left fun c _ => ?_
  simp [hg c.iv]

theorem shell_scale (F : QPRun.RuleFam) (γ : ℝ) {ω : Disorder} {t : ℝ} (ht : 0 < t)
    {x x' : I1WRun.WSt L} (e : I1QRel.RIso x.Y x'.Y) (hv : SclVals t e) (hF : x'.F = x.F)
    (hg : GtScl t x.gt x'.gt) (i : x.Y.st.ord.idx) (s : ShellIx x.Y.st.aIdx) :
    I1WPrim.shellS (F.Pr γ (QRM11L.smulD t ω)) (I1WPrim.coreUnits x'.F x'.gt) x'.Y.st (e.eo i)
        (I1QNat.smap e.ea s) =
      I1WPrim.shellS (F.Pr γ ω) (I1WPrim.coreUnits x.F x.gt) x.Y.st i s := by
  unfold I1WPrim.shellS
  rw [hF, coreUnits_scale hg, QPMRPrimA.plus_eq e]
  exact Finset.sum_congr rfl fun y _ => by rw [A_scale F γ ht e hv y i s]

end QRGLScl.PrimAux

namespace QRGLScl
open PrimAux

/-- **PRIM**: the completed primitives scale (`gd` by `t`, the shells equal). -/
theorem sclPrim (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : SclPrimStmt F par' γ := by
  intro L ω t ht x x' e hv hF hg i
  exact ⟨gd_scale par' _ _ ht e hv hF hg i, fun s => shell_scale F γ ht e hv hF hg i s⟩

end QRGLScl
