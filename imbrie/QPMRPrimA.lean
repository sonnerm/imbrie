import imbrie.QPMR
import imbrie.QUGaugeMeas
import imbrie.QUGaugeBorel

/-!
# MEASRUN, row PRIM-A

The shells of Definition S are measurable along a presentation of the run.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL ImbrieModel PX PX.PW PX.RS QUGaugeBorel

namespace QPMRPrimA

open QPMR

section Kernel
variable {L : ℕ}

/-- The PV atom of a booking and a diagonal value (as `Transfer.atomOf`). -/
def atomD (P : Partition L) (bk : Finset (Fin P.n)) (dv : Config L → ℝ) :
    PV.Atom P.n (Config L) where
  sup := bk
  val := fun c => dv (Transfer.dec P (PV.splice bk c fun _ => 0))
  reads := fun u u' h => by
    have : PV.splice bk u (fun _ => 0) = PV.splice bk u' (fun _ => 0) := by
      funext j
      by_cases hj : j ∈ bk <;> simp [PV.splice, hj, h j]
    simp only [this]

/-- The PV frame from data. -/
def frD (P : Partition L) (y : Config L) (B : Finset (Fin P.n)) {ι : Type}
    (bk : ι → Finset (Fin P.n)) (dv : ι → Config L → ℝ) : PV.Frame P.n (Config L) ι where
  plus := y
  p := lo B
  q := hi B
  atom j := atomD P (bk j) (dv j)

/-- The shell from data. -/
def kShell (P : Partition L) (y : Config L) (B : Finset (Fin P.n)) {ι : Type} [Fintype ι]
    (bk : ι → Finset (Fin P.n)) (dv : ι → Config L → ℝ) (f : ℝ → ℝ) (G : Op L)
    (t : ShellIx ι) : Op L :=
  antisym (Transfer.pull P (t.pv (frD P y B bk dv) f (Transfer.lift P G)))

theorem A_eq (P : PX.Params) (X : State L) (y : Config L) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    Weak.A P { X with plus := y } i t =
      kShell X.part y (X.ord.entry i).book (fun j => (X.atom j).book)
        (fun j z => ((X.atom j).op z z).re) (fW P.χ (Weak.win P X i)) (Weak.goff X i) t := rfl

end Kernel

section Reindex
set_option linter.unusedSectionVars false
variable {n : ℕ} {σ : Type} {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem frame_gap (ea : ι ≃ ι') (F : PV.Frame n σ ι) (F' : PV.Frame n σ ι')
    (hp : F'.plus = F.plus) (hP : F'.p = F.p) (hq : F'.q = F.q)
    (ha : ∀ j, F'.atom (ea j) = F.atom j) (l r : ℕ) (u v : PV.Cfg n σ) :
    F'.gap l r u v = F.gap l r u v := by
  have hΔ : ∀ j, F'.Δ (ea j) l r u v = F.Δ j l r u v := by
    intro j
    simp only [PV.Frame.Δ, PV.Frame.ev, PV.Frame.win, ha, hp, hP, hq]
  unfold PV.Frame.gap
  rw [← Equiv.sum_comp ea]
  exact Finset.sum_congr rfl fun j _ => hΔ j

theorem frame_Δ (ea : ι ≃ ι') (F : PV.Frame n σ ι) (F' : PV.Frame n σ ι')
    (hp : F'.plus = F.plus) (hP : F'.p = F.p) (hq : F'.q = F.q)
    (ha : ∀ j, F'.atom (ea j) = F.atom j) (j : ι) (l r : ℕ) (u v : PV.Cfg n σ) :
    F'.Δ (ea j) l r u v = F.Δ j l r u v := by
  simp only [PV.Frame.Δ, PV.Frame.ev, PV.Frame.win, ha, hp, hP, hq]

theorem frame_pv (ea : ι ≃ ι') (F : PV.Frame n σ ι) (F' : PV.Frame n σ ι')
    (hp : F'.plus = F.plus) (hP : F'.p = F.p) (hq : F'.q = F.q)
    (ha : ∀ j, F'.atom (ea j) = F.atom j) (f : ℝ → ℝ) (W : PV.Mat n σ) (t : ShellIx ι) :
    (smap ea t).pv F' f W = t.pv F f W := by
  have hg := frame_gap ea F F' hp hP hq ha
  have hD := frame_Δ ea F F' hp hP hq ha
  have hb : ∀ j l r u v, F'.bI (ea j) l r u v = F.bI j l r u v := by
    intro j l r u v; simp only [PV.Frame.bI, hD]
  have he : ∀ j l r u v, F'.eI (ea j) l r u v = F.eI j l r u v := by
    intro j l r u v; simp only [PV.Frame.eI, hD]
  have hc : ∀ j l r u v, F'.cI (ea j) l r u v = F.cI j l r u v := by
    intro j l r u v; simp only [PV.Frame.cI, he]
  have hd : ∀ j l r u v, F'.dI (ea j) l r u v = F.dI j l r u v := by
    intro j l r u v; simp only [PV.Frame.dI, hD]
  cases t <;>
    simp only [smap, ShellIx.pv, PV.Frame.base, PV.Frame.phi, PV.Frame.oneL, PV.Frame.oneR,
      PV.Frame.mixD, PV.Frame.mixBC, PV.Frame.mixBE, hg, hb, he, hc, hd]

end Reindex

section Roster
variable {L : ℕ}

theorem roster_shell (R R' : I1ZDefs.Roster L) (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (h : I1QRel.reindex R ea eo ep eg = R')
    [hA : Fintype R.aIdx] [hA' : Fintype R'.aIdx]
    (ff : ∀ Q : Partition L, Finset (Fin Q.n) → ℕ → ℕ → ℝ → ℝ) (y : Config L)
    (dv' : R'.aIdx → Config L → ℝ) (G : Op L) (i : R.oIdx) (t : ShellIx R.aIdx) :
    kShell R'.part y (R'.ometa (eo i)).2.2.2 R'.abook dv'
        (ff R'.part (R'.ometa (eo i)).2.2.2 R'.k (R'.ometa (eo i)).1) G (smap ea t) =
      kShell R.part y (R.ometa i).2.2.2 R.abook (fun j => dv' (ea j))
        (ff R.part (R.ometa i).2.2.2 R.k (R.ometa i).1) G t := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G', gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos',
    Nres', G'', gmeta', orig'⟩
  dsimp only at ea eo ep eg i ⊢
  simp only [I1QRel.reindex, I1ZDefs.Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, h7, -, h9, -⟩ := h
  simp only [heq_eq_eq] at h7 h9
  rw [← h7, ← h9]
  simp only [Equiv.symm_apply_apply]
  unfold kShell
  rw [frame_pv ea (frD part y (ometa i).2.2.2 abook fun j => dv' (ea j))
    (frD part y (ometa i).2.2.2 (fun j => abook (ea.symm j)) dv') rfl rfl rfl
    (fun j => by simp [frD])]

end Roster

section Meas
variable {L : ℕ} {α : Type} [MeasurableSpace α]
open ImbrieModel.RecordStage (first second)

theorem emeas_antisym {K : α → Op L} (h : EMeas K) : EMeas fun a => antisym (K a) := by
  intro u v
  simp only [antisym, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  exact (((h u v).sub (Complex.continuous_conj.measurable.comp (h v u)))).const_mul _

theorem meas_first (χ : Birth.Stage.Cutoff) (hPV : Measurable (fun p : ℝ × ℝ => PX.fW χ p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (PX.fW χ p.1) p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (deriv (PX.fW χ p.1)) p.2))
    {w a b : α → ℝ} (hw : Measurable w) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => first (PX.fW χ (w x)) (a x) (b x) := by
  unfold first
  refine Measurable.ite (measurableSet_eq_fun ha hb) (hPV.2.1.comp (hw.prodMk ha)) ?_
  exact ((hPV.1.comp (hw.prodMk ha)).sub (hPV.1.comp (hw.prodMk hb))).div (ha.sub hb)

theorem meas_second (χ : Birth.Stage.Cutoff) (hPV : Measurable (fun p : ℝ × ℝ => PX.fW χ p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (PX.fW χ p.1) p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (deriv (PX.fW χ p.1)) p.2))
    {w a b c : α → ℝ} (hw : Measurable w) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) :
    Measurable fun x => second (PX.fW χ (w x)) (a x) (b x) (c x) := by
  unfold second
  refine Measurable.ite (measurableSet_eq_fun ha hc) ?_ ?_
  · refine Measurable.ite (measurableSet_eq_fun ha hb) ((hPV.2.2.comp (hw.prodMk ha)).div_const _) ?_
    exact ((hPV.2.1.comp (hw.prodMk ha)).sub (meas_first χ hPV hw ha hb)).div (ha.sub hb)
  · exact ((meas_first χ hPV hw ha hb).sub (meas_first χ hPV hw hc hb)).div (ha.sub hc)

end Meas

section KMeas
variable {L : ℕ} {α : Type} [MeasurableSpace α]

theorem kShell_meas (P : Partition L) (y : Config L) (B : Finset (Fin P.n)) {ι : Type} [Fintype ι]
    (bk : ι → Finset (Fin P.n)) (dv : α → ι → Config L → ℝ)
    (hdv : ∀ j z, Measurable fun a => dv a j z) (χ : Birth.Stage.Cutoff)
    (hPV : Measurable (fun p : ℝ × ℝ => PX.fW χ p.1 p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (PX.fW χ p.1) p.2) ∧
    Measurable (fun p : ℝ × ℝ => deriv (deriv (PX.fW χ p.1)) p.2))
    {w : α → ℝ} (hw : Measurable w) {G : α → Op L} (hG : EMeas G) (t : ShellIx ι) :
    EMeas fun a => kShell P y B bk (dv a) (PX.fW χ (w a)) (G a) t := by
  have hΔ : ∀ j l r u v, Measurable fun a => (frD P y B bk (dv a)).Δ j l r u v := by
    intro j l r u v
    have hev : ∀ a S u, (frD P y B bk (dv a)).ev S u =
        (frD P y B bk (fun _ _ => (0 : ℝ))).ev S u := fun _ _ _ => rfl
    have hwin : ∀ a l r, (frD P y B bk (dv a)).win l r =
        (frD P y B bk (fun _ _ => (0 : ℝ))).win l r := fun _ _ _ => rfl
    simp only [PV.Frame.Δ, hev, hwin]
    simp only [frD, atomD]
    refine Measurable.sub ?_ ?_ <;> exact hdv _ _
  have hgap : ∀ l r u v, Measurable fun a => (frD P y B bk (dv a)).gap l r u v := by
    intro l r u v
    unfold PV.Frame.gap
    exact Finset.measurable_sum _ fun j _ => hΔ j l r u v
  have hbI : ∀ j l r u v, Measurable fun a => (frD P y B bk (dv a)).bI j l r u v := by
    intro j l r u v; simp only [PV.Frame.bI]; exact (hΔ _ _ _ _ _).sub (hΔ _ _ _ _ _)
  have heI : ∀ j l r u v, Measurable fun a => (frD P y B bk (dv a)).eI j l r u v := by
    intro j l r u v; simp only [PV.Frame.eI]; exact (hΔ _ _ _ _ _).sub (hΔ _ _ _ _ _)
  have hcI : ∀ j l r u v, Measurable fun a => (frD P y B bk (dv a)).cI j l r u v := by
    intro j l r u v; simp only [PV.Frame.cI]; exact heI _ _ _ _ _
  have hdI : ∀ j l r u v, Measurable fun a => (frD P y B bk (dv a)).dI j l r u v := by
    intro j l r u v; simp only [PV.Frame.dI]
    exact (((hΔ _ _ _ _ _).sub (hΔ _ _ _ _ _)).sub (hΔ _ _ _ _ _)).add (hΔ _ _ _ _ _)
  have hf : ∀ g : α → ℝ, Measurable g → Measurable fun a => PX.fW χ (w a) (g a) :=
    fun g hg => hPV.1.comp (hw.prodMk hg)
  refine emeas_antisym ?_
  intro u v
  have hl : Measurable fun a => Transfer.lift P (G a) (Transfer.enc P u) (Transfer.enc P v) := by
    simp only [Transfer.lift, Transfer.pad_enc, Transfer.dec_enc, ite_true]
    exact hG u v
  show Measurable fun a => (t.pv (frD P y B bk (dv a)) (PX.fW χ (w a))
    (Transfer.lift P (G a))) (Transfer.enc P u) (Transfer.enc P v)
  cases t <;>
    simp only [ShellIx.pv, PV.Frame.base, PV.Frame.phi, PV.Frame.oneL, PV.Frame.oneR,
      PV.Frame.mixD, PV.Frame.mixBC, PV.Frame.mixBE, PV.ofScalar] <;>
    refine Measurable.mul (Complex.measurable_ofReal.comp ?_) hl
  · exact hf _ (hgap _ _ _ _)
  · exact (heI _ _ _ _ _).mul (meas_first χ hPV hw (hgap _ _ _ _) (hgap _ _ _ _))
  · exact (hbI _ _ _ _ _).mul (meas_first χ hPV hw (hgap _ _ _ _) (hgap _ _ _ _))
  · exact (hdI _ _ _ _ _).mul (meas_first χ hPV hw (hgap _ _ _ _) (hgap _ _ _ _))
  · exact ((hbI _ _ _ _ _).mul (hcI _ _ _ _ _)).mul
      (meas_second χ hPV hw (hgap _ _ _ _) (hgap _ _ _ _) (hgap _ _ _ _))
  · exact ((hbI _ _ _ _ _).mul (heI _ _ _ _ _)).mul
      (meas_second χ hPV hw (hgap _ _ _ _) (hgap _ _ _ _) (hgap _ _ _ _))

end KMeas

section Main
variable {L : ℕ}

theorem plus_eq {Y Y' : GState L} (e : I1QRel.RIso Y Y') : Y'.st.plus = Y.st.plus :=
  (congrArg I1ZDefs.Roster.plus e.view).symm

theorem emeas_goff {α : Type} [MeasurableSpace α] {K : α → Op L} (h : EMeas K) :
    EMeas fun a => K a - pinch (K a) := by
  intro u v
  simp only [Matrix.sub_apply, pinch, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ite_false, sub_zero]; exact h u v

theorem emeas_sum {α : Type} [MeasurableSpace α] {ι : Type} (s : Finset ι) {K : ι → α → Op L}
    (h : ∀ i, EMeas (K i)) : EMeas fun a => ∑ i ∈ s, K i a := by
  intro u v
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun i _ => h i u v

theorem meas_wt {α : Type} [MeasurableSpace α] (F₀ : PP.Reg) (g : α → PP.Iv → ℝ × ℝ)
    (hg : ∀ C, Measurable fun a => g a C) (z ℓ : Config L) :
    Measurable fun a => I1WPrim.wt (I1WPrim.coreUnits F₀ (g a)) z ℓ := by
  have hfree : ∀ a, I1WPrim.freeOf (I1WPrim.coreUnits F₀ (g a)) =
      I1WPrim.freeOf (I1WPrim.coreUnits F₀ (fun _ => (0, 0)) : I1WPrim.Units L) := by
    intro a
    ext i
    simp only [I1WPrim.freeOf, I1WPrim.coreUnits, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Finset.mem_filter, Finset.mem_univ, true_and]
  have hprod : ∀ l : List PP.Core, Measurable fun a =>
      ((l.map fun c => ((clip L c.iv, (g a c.iv).1) : Finset (Fin L) × ℝ)).map
        fun c => c.2 * I1WPrim.agree c.1 z ℓ + (1 - c.2) / 2 ^ c.1.card).prod := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (((measurable_fst.comp (hg c.iv)).mul measurable_const).add
        (((measurable_const.sub (measurable_fst.comp (hg c.iv))).div_const _))).mul ih
  unfold I1WPrim.wt
  simp only [hfree]
  exact (hprod F₀.cores).mul measurable_const

theorem primA (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QPMR.PrimAStmt F par' γ L e := by
  intro hPV _ T w p _ i t
  have hPVχ := hPV (F.P γ).χ
  -- the shells of Definition S
  show EMeas fun x : T => ∑ y : Config L,
    ((I1WPrim.wt (I1WPrim.coreUnits (w x).F (w x).gt) (w x).Y.st.plus y : ℝ) : ℂ) •
      Weak.A (F.Pr γ (QPRLT1.ofBox e x)) { (w x).Y.st with plus := y } ((p.pres.e x).eo i)
        (smap (p.pres.e x).ea t)
  refine emeas_sum _ fun y => ?_
  -- the weight
  have hwt : Measurable fun x : T =>
      I1WPrim.wt (I1WPrim.coreUnits (w x).F (w x).gt) (w x).Y.st.plus y := by
    have h1 : (fun x : T => I1WPrim.wt (I1WPrim.coreUnits (w x).F (w x).gt) (w x).Y.st.plus y) =
        fun x : T => I1WPrim.wt (I1WPrim.coreUnits p.F₀ (fun C => (w x).gt C))
          p.pres.Y₀.st.plus y := by
      funext x
      rw [p.hF x, plus_eq (p.pres.e x)]
    rw [h1]
    exact meas_wt p.F₀ (fun (x : T) C => (w x).gt C) (fun C => p.gt C) _ _
  refine EMeas.smul (Complex.measurable_ofReal.comp hwt) ?_
  -- the shell at the label `y`
  let Y₀ := p.pres.Y₀
  have key : ∀ x : T, Weak.A (F.Pr γ (QPRLT1.ofBox e x)) { (w x).Y.st with plus := y }
      ((p.pres.e x).eo i) (smap (p.pres.e x).ea t) =
      kShell Y₀.st.part y (Y₀.st.ord.entry i).book (fun j => (Y₀.st.atom j).book)
        (fun j z => (((w x).Y.st.atom ((p.pres.e x).ea j)).op z z).re)
        (PX.fW (F.P γ).χ (PX.RP.rad (QPRLT1.ofBox e x) (PX.RT.boxP F.bp (F.P γ) 0 L Y₀.st.part
          (Y₀.st.ord.entry i).book Y₀.st.k) * (F.P γ).δ (Y₀.st.ord.entry i).grade))
        ((((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op) -
          pinch (((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op)) t := by
    intro x
    rw [A_eq]
    exact roster_shell (I1ZDefs.rosterView Y₀) (I1ZDefs.rosterView (w x).Y) (p.pres.e x).ea
      (p.pres.e x).eo (p.pres.e x).ep (p.pres.e x).eg (p.pres.e x).view (hA := Y₀.st.aFin)
      (hA' := (w x).Y.st.aFin) (fun Q B k g => PX.fW (F.Pr γ (QPRLT1.ofBox e x)).χ
        ((F.Pr γ (QPRLT1.ofBox e x)).rq L Q B k * (F.Pr γ (QPRLT1.ofBox e x)).δ g)) y
      (fun j z => (((w x).Y.st.atom j).op z z).re)
      ((((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op) -
        pinch (((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op)) i t
  have hfun : (fun x : T => Weak.A (F.Pr γ (QPRLT1.ofBox e x)) { (w x).Y.st with plus := y }
      ((p.pres.e x).eo i) (smap (p.pres.e x).ea t)) = _ := funext key
  rw [hfun]
  have hG := emeas_goff (p.pres.ord i)
  refine kShell_meas Y₀.st.part y (Y₀.st.ord.entry i).book (fun j => (Y₀.st.atom j).book)
    (fun (x : T) j z => (((w x).Y.st.atom ((p.pres.e x).ea j)).op z z).re) ?_ (F.P γ).χ hPVχ
    (w := fun x : T => PX.RP.rad (QPRLT1.ofBox e x) (PX.RT.boxP F.bp (F.P γ) 0 L Y₀.st.part
          (Y₀.st.ord.entry i).book Y₀.st.k) * (F.P γ).δ (Y₀.st.ord.entry i).grade) ?_
    hG t
  · intro j z
    exact Complex.measurable_re.comp (p.pres.atom j z z)
  · exact ((QUGaugeMeas.measurable_rad_ofBox e _).comp measurable_subtype_coe).mul
      measurable_const

end Main

end QPMRPrimA
