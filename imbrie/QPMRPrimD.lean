import imbrie.QPMR
import imbrie.QUGaugeBorel

/-!
# QPMRPrimD · PRIM-D of package MEASRUN

`primD`: the completed split values `gd = splitT …` are entrywise measurable along a presentation
of the run.  Reusable: `emeas_adFun` (`adFun (K x) (φ x) (X x)` is entrywise measurable for
entrywise measurable `K`, `X` and jointly measurable `φ`), `emeas_localize`, `emeas_pinch`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory MBL Matrix QUGaugeBorel

namespace QPMRPrimD

section General

variable {Ω : Type*} [MeasurableSpace Ω]

theorem emeas_sum {ι n m : Type*} [Fintype n] [Fintype m] (s : Finset ι)
    {f : ι → Ω → Matrix n m ℂ} (h : ∀ i ∈ s, EMeas (f i)) : EMeas fun ω => ∑ i ∈ s, f i ω :=
  fun a b => by
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun i hi => h i hi a b

theorem emeas_pinch {L : ℕ} (F : Finset (Fin L)) {A : Ω → Op L} (hA : EMeas A) :
    EMeas fun ω => I1FTens.pinch F (A ω) := fun s t => by
  show Measurable fun ω => I1FTens.pinch F (A ω) s t
  simp only [I1FTens.pinch_apply]
  exact Measurable.ite (MeasurableSet.const _) (hA s t) measurable_const

theorem emeas_localize {L : ℕ} (S : Finset (Fin L)) {A : Ω → Op L} (hA : EMeas A) :
    EMeas fun ω => localize S (A ω) := fun s t => by
  show Measurable fun ω => localize S (A ω) s t
  simp only [localize, Matrix.of_apply]
  exact Measurable.ite (MeasurableSet.const _)
    ((Finset.measurable_sum _ fun w _ => hA _ _).const_mul _) measurable_const

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank-one projector of the `a`-th column of `Wm K`. -/
def Qm (K : Matrix n n ℂ) (a : n) : Matrix n n ℂ :=
  QPDFull.Wm K * diagonal (Pi.single a 1) * star (QPDFull.Wm K)

theorem emeas_Qm {K : Ω → Matrix n n ℂ} (hK : EMeas K) (a : n) : EMeas fun ω => Qm (K ω) a :=
  ((QPDFull.emeas_Wm hK).mul (emeas_const _)).mul (QPDFull.emeas_Wm hK).star

theorem Qm_mul {K : Matrix n n ℂ} (hK : K.IsHermitian) (a b : n) :
    Qm K a * Qm K b = QPDFull.Wm K * diagonal (Pi.single a 1 * Pi.single b 1) *
      star (QPDFull.Wm K) := by
  have h1 := QPDFull.star_Wm_mul hK
  unfold Qm
  calc _ = QPDFull.Wm K * diagonal (Pi.single a 1) * (star (QPDFull.Wm K) * QPDFull.Wm K) *
        diagonal (Pi.single b 1) * star (QPDFull.Wm K) := by simp only [mul_assoc]
    _ = _ := by rw [h1, mul_one, mul_assoc (QPDFull.Wm K), diagonal_mul_diagonal]; rfl

theorem Qm_isRes {K : Matrix n n ℂ} (hK : K.IsHermitian) : I1FCalc.IsRes (Qm K) where
  idem a := by
    rw [Qm_mul hK]
    have : (Pi.single a (1 : ℂ) * Pi.single a 1 : n → ℂ) = Pi.single a 1 := by
      funext c; by_cases hc : c = a
      · subst hc; simp
      · simp [hc]
    rw [this]; rfl
  orth a b hab := by
    rw [Qm_mul hK]
    have : (Pi.single a (1 : ℂ) * Pi.single b 1 : n → ℂ) = 0 := by
      funext c
      by_cases hc : c = a
      · subst hc; simp [hab]
      · simp [hc]
    rw [this]; simp
  sum := by
    have h1 := QPDFull.Wm_mul_star hK
    simp only [Qm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : ∑ a : n, (diagonal (Pi.single a (1 : ℂ)) : Matrix n n ℂ) = 1 := by
      ext i j
      simp only [Matrix.sum_apply, diagonal_apply, Pi.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this, mul_one, h1]

theorem Qm_star (K : Matrix n n ℂ) (a : n) : star (Qm K a) = Qm K a := by
  simp only [Qm, star_mul, star_star, mul_assoc]
  congr 2
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext c; simp [Pi.single_apply]

theorem Qm_res {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    K = I1FCalc.resOp (Qm K) (eig K) := by
  have h1 := QPDFull.Wm_mul_star hK
  have h2 := QPDFull.mul_Wm hK
  unfold I1FCalc.resOp Qm
  have : ∑ a : n, ((eig K a : ℝ) : ℂ) • (QPDFull.Wm K * diagonal (Pi.single a 1) *
      star (QPDFull.Wm K)) = QPDFull.Wm K * diagonal (fun a => ((eig K a : ℝ) : ℂ)) *
        star (QPDFull.Wm K) := by
    have e : (diagonal (fun a => ((eig K a : ℝ) : ℂ)) : Matrix n n ℂ) =
        ∑ a : n, ((eig K a : ℝ) : ℂ) • diagonal (Pi.single a (1 : ℂ)) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij
        simp [Finset.sum_ite_eq]
      · simp [hij]
    rw [e, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
  rw [this, ← h2, mul_assoc, h1, mul_one]

/-- **`adFun` is entrywise measurable.** -/
theorem emeas_adFun {K X : Ω → Matrix n n ℂ} (hK : EMeas K) (hX : EMeas X) (φ : Ω → ℝ → ℂ)
    (hφ : Measurable fun p : Ω × ℝ => φ p.1 p.2) :
    EMeas fun ω => I1FCalc.adFun (K ω) (φ ω) (X ω) := by
  have e : (fun ω => I1FCalc.adFun (K ω) (φ ω) (X ω)) = fun ω =>
      if (K ω).IsHermitian then ∑ a, ∑ b, φ ω (eig (K ω) a - eig (K ω) b) •
        (Qm (K ω) a * X ω * Qm (K ω) b) else 0 := by
    funext ω
    by_cases h : (K ω).IsHermitian
    · simp only [h, ↓reduceIte]
      exact I1FCalc.adFun_eq (Qm_isRes h) (Qm_star _) _ (Qm_res h) _ _
    · simp [I1FCalc.adFun, h]
  rw [e]
  refine QPDFull.EMeas.ite' (measurableSet_herm hK) ?_ (emeas_const 0)
  refine emeas_sum _ fun a _ => emeas_sum _ fun b _ => ?_
  refine EMeas.smul ?_ (((emeas_Qm hK a).mul hX).mul (emeas_Qm hK b))
  exact hφ.comp (measurable_id.prodMk ((measurable_eig hK a).sub (measurable_eig hK b)))

end General

/-! ## The frame and the physical values along a renaming -/

section Frame

variable {L : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem gates_parts_eq (P' P : PX.Partition L) (h : P' = P)
    (g : Fin P'.n → Matrix.unitaryGroup (Config L) ℂ) :
    ((ImbrieModel.BHComponents.gates (P'.parts g) : Matrix.unitaryGroup (Config L) ℂ) : Op L) =
      (List.ofFn fun c : Fin P.n => ((g (Fin.cast (by rw [h]) c) : Matrix.unitaryGroup (Config L) ℂ) :
        Op L)).prod := by
  subst h
  simp only [ImbrieModel.BHComponents.gates, PX.Partition.parts, Fin.cast_eq_self]
  rw [List.map_ofFn]
  have := Submonoid.coe_list_prod (unitary (Matrix (Config L) (Config L) ℂ))
    (List.ofFn (Prod.snd ∘ fun j => (P'.cell j, g j)))
  simp only [Function.comp_def] at this ⊢
  rw [this, List.map_ofFn]
  rfl

open PX.PW

theorem S_eq {Y₀ Y : GState L} (e : I1QRel.RIso Y₀ Y) :
    (Y.st.S : Op L) = (List.ofFn fun c : Fin Y₀.st.part.n =>
      ((Y.st.gate (QPMR.cellE e c) : Matrix.unitaryGroup (Config L) ℂ) : Op L)).prod :=
  gates_parts_eq Y.st.part Y₀.st.part e.part_eq _

theorem emeas_S {T : Set Ω} {Y : Ω → GState L} (p : QPMR.Pres T Y) :
    EMeas fun x : T => ((Y x).st.S : Op L) := by
  have : (fun x : T => ((Y x).st.S : Op L)) = fun x : T =>
      ((List.finRange p.Y₀.st.part.n).map fun c =>
        ((Y x).st.gate (QPMR.cellE (p.e x) c) : Op L)).prod := by
    funext x
    rw [S_eq (p.e x), List.ofFn_eq_map]
  rw [this]
  exact emeas_list_prod (Ω := T) _ (fun c x => ((Y x).st.gate (QPMR.cellE (p.e x) c) : Op L))
    fun c _ => p.gate c

theorem emeas_phys {T : Set Ω} {Y : Ω → GState L} (p : QPMR.Pres T Y) {W : T → Op L}
    (hW : EMeas W) : EMeas fun x : T => I1OpPhys.phys (Y x).st (W x) :=
  (((emeas_S p).star).mul hW).mul (emeas_S p)

theorem reindex_akind {R R' : I1ZDefs.Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (h : I1QRel.reindex R ea eo ep eg = R')
    (j : R.aIdx) : R'.akind (ea j) = R.akind j := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos',
    Nres', G', gmeta', orig'⟩
  dsimp only at ea eo ep eg j ⊢
  simp only [I1QRel.reindex, I1ZDefs.Roster.mk.injEq] at h
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  simp only [heq_eq_eq] at h6
  rw [← h6]
  simp

theorem isTab_iff_erase {Z : PX.State L} (j : Z.aIdx) (K : Finset (Fin L)) :
    I1TCover.IsTabOf Z j K ↔ I1ZDefs.eraseρ (Z.atom j).kind = .table K 0 := by
  unfold I1TCover.IsTabOf
  generalize (Z.atom j).kind = k
  cases k <;> simp [I1ZDefs.eraseρ]

theorem isTabOf_iff {Y₀ Y : GState L} (e : I1QRel.RIso Y₀ Y) (j : Y₀.st.aIdx)
    (K : Finset (Fin L)) :
    I1TCover.IsTabOf Y.st (e.ea j) K ↔ I1TCover.IsTabOf Y₀.st j K := by
  have h : I1ZDefs.eraseρ (Y.st.atom (e.ea j)).kind = I1ZDefs.eraseρ (Y₀.st.atom j).kind :=
    reindex_akind (R := I1ZDefs.rosterView Y₀) (R' := I1ZDefs.rosterView Y) e.ea e.eo e.ep
      e.eg e.view j
  rw [isTab_iff_erase, isTab_iff_erase, h]

theorem tabSum_eq {Y₀ Y : GState L} (e : I1QRel.RIso Y₀ Y) (K : Finset (Fin L)) :
    I1TCover.tabSum Y.st K = ∑ j ∈ Finset.univ.filter (fun j => I1TCover.IsTabOf Y₀.st j K),
      I1OpPhys.phys Y.st (Y.st.atom (e.ea j)).op := by
  unfold I1TCover.tabSum
  exact (Finset.sum_equiv e.ea (by intro j; simp [isTabOf_iff e]) (fun _ _ => rfl)).symm

theorem emeas_tabSum {T : Set Ω} {Y : Ω → GState L} (p : QPMR.Pres T Y) (K : Finset (Fin L)) :
    EMeas fun x : T => I1TCover.tabSum (Y x).st K := by
  have : (fun x : T => I1TCover.tabSum (Y x).st K) = fun x : T =>
      ∑ j ∈ Finset.univ.filter (fun j => I1TCover.IsTabOf p.Y₀.st j K),
        I1OpPhys.phys (Y x).st ((Y x).st.atom ((p.e x).ea j)).op := by
    funext x; exact tabSum_eq (p.e x) K
  rw [this]
  exact emeas_sum (Ω := T) _ fun j _ => emeas_phys p (p.atom j)

end Frame

section TList

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

theorem emeas_Tcore (par : I1FRun.Params) (hψ : Measurable par.ψ) (c : Ω → I1FRun.Core L)
    (B : Finset (Fin L)) (hB : ∀ ω, (c ω).B = B) (hK : EMeas fun ω => (c ω).K)
    (hg : Measurable fun ω => (c ω).g) (hχ : Measurable fun ω => (c ω).χ) {W : Ω → Op L}
    (hW : EMeas W) : EMeas fun ω => I1FRun.Tcore par (c ω) (W ω) := by
  unfold I1FRun.Tcore
  refine EMeas.add (EMeas.smul (Complex.measurable_ofReal.comp hχ) ?_)
    (EMeas.smul (Complex.measurable_ofReal.comp (measurable_const.sub hχ)) ?_)
  · refine emeas_adFun hK hW (fun ω y => ((par.ψ (y / (c ω).g) : ℝ) : ℂ)) ?_
    exact Complex.measurable_ofReal.comp
      (hψ.comp (measurable_snd.div (hg.comp measurable_fst)))
  · have : (fun ω => I1FTens.tau (c ω).B (W ω)) = fun ω => localize Bᶜ (W ω) := by
      funext ω; rw [hB ω]; rfl
    rw [this]
    exact emeas_localize _ hW

theorem emeas_Tlist {β : Type*} (par : I1FRun.Params) (hψ : Measurable par.ψ) (l : List β)
    (c : β → Ω → I1FRun.Core L) (B : β → Finset (Fin L)) (hB : ∀ b ω, (c b ω).B = B b)
    (hK : ∀ b, EMeas fun ω => (c b ω).K) (hg : ∀ b, Measurable fun ω => (c b ω).g)
    (hχ : ∀ b, Measurable fun ω => (c b ω).χ) :
    ∀ {W : Ω → Op L}, EMeas W → EMeas fun ω => I1FRun.Tlist par (l.map fun b => c b ω) (W ω) := by
  induction l with
  | nil => intro W hW; exact hW
  | cons b l ih =>
    intro W hW
    exact ih (emeas_Tcore par hψ (c b) (B b) (hB b) (hK b) (hg b) (hχ b) hW)

end TList

open ImbrieModel PX.RS

/-- **PRIM-D.** -/
theorem primD (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QPMR.PrimDStmt F par' γ L e := by
  intro hPar T w p hT i
  have hψ : Measurable par'.ψ := hPar.1
  set free0 : Finset (Fin L) := Finset.univ.filter fun i => ∀ Pc ∈ I1TCover.regIn (L := L) p.F₀,
    i ∉ clip L Pc.iv with hfree0
  let c : PP.Core → (T → I1FRun.Core L) := fun Pc x =>
    I1TCover.coreOfReg (w x).Y.st (w x).gt Pc
  have key : ∀ x : T, (I1WTRun.compPrimT par' (F.Pr γ (QPRLT1.ofBox e x)) (w x).F (w x).gt
      (w x).Y.st).gd ((p.pres.e x).eo i) =
      ((w x).Y.st.S : Op L) * I1FRun.Tlist par' ((I1TCover.regIn (L := L) p.F₀).map fun Pc => c Pc x)
        (I1FTens.pinch free0 (I1OpPhys.phys (w x).Y.st
          ((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op)) * star ((w x).Y.st.S : Op L) := by
    intro x
    show I1WTRun.splitT par' (w x).Y.st (w x).F (w x).gt _ = _
    unfold I1WTRun.splitT I1TCover.TmapL I1TCover.coreList
    rw [p.hF x]
    have hf : I1TCover.freeL ((I1TCover.regIn (L := L) p.F₀).map
        (I1TCover.coreOfReg (w x).Y.st (w x).gt)) = free0 := by
      ext j
      simp only [I1TCover.freeL, List.mem_map, I1TCover.coreOfReg, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Finset.mem_filter, Finset.mem_univ, true_and, hfree0]
    rw [hf]
  have : (fun x : T => (I1WTRun.compPrimT par' (F.Pr γ (QPRLT1.ofBox e x)) (w x).F (w x).gt
      (w x).Y.st).gd ((p.pres.e x).eo i)) = fun x : T =>
      ((w x).Y.st.S : Op L) * I1FRun.Tlist par' ((I1TCover.regIn (L := L) p.F₀).map fun Pc => c Pc x)
        (I1FTens.pinch free0 (I1OpPhys.phys (w x).Y.st
          ((w x).Y.st.ord.entry ((p.pres.e x).eo i)).op)) * star ((w x).Y.st.S : Op L) :=
    funext key
  rw [this]
  refine ((emeas_S p.pres).mul ?_).mul (emeas_S p.pres).star
  refine emeas_Tlist par' hψ _ c (fun Pc => clip L Pc.iv) (fun _ _ => rfl) ?_ ?_ ?_
    (emeas_pinch _ (emeas_phys p.pres (p.pres.ord i)))
  · intro Pc
    exact emeas_tabSum p.pres _
  · intro Pc
    exact measurable_snd.comp (p.gt _)
  · intro Pc
    exact measurable_fst.comp (p.gt _)

end QPMRPrimD
