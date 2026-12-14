import imbrie.QPMRCPassIso
import imbrie.QUGaugeBorel

/-!
# QPMRCPassMeas · measurability of the values of the completed weak pass along a family of renamings

Generic entrywise-measurability helpers (`emeas_*`) and the environment `Env` (a family of states
`Yf x` renamed from a reference `G₀`, with the values of the roster and the primitives measurable),
under which the pass quantities `cap`, `Ahat`, `Aghat`, `R`, `Ahat_tot`, `nest`, `wOp`, `qOp`, `zOp`,
`gen`, `newU` are entrywise measurable (`QPMRCPass` assembles the presentation).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.FC QUGaugeBorel

namespace QPMRCPassMeas

/-- The `ℚ`-algebra structure used for `exp` on `Op L`, as in `FCPass` (same term). -/
local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op L)

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

theorem emeas_measurable {ι : Type*} {K : Ω → Matrix ι ι ℂ} (h : EMeas K) : Measurable K :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j

theorem emeas_norm {K : Ω → Op L} (h : EMeas K) : Measurable fun x => ‖K x‖ :=
  continuous_norm.measurable.comp (emeas_measurable h)

theorem emeas_exp {K : Ω → Op L} (h : EMeas K) : EMeas fun x => NormedSpace.exp (K x) := fun i j => by
  have hc : Continuous (fun A : Op L => NormedSpace.exp A i j) :=
    (NormedSpace.exp_continuous (𝔸 := Op L)).matrix_elem i j
  exact hc.measurable.comp (emeas_measurable h)

theorem emeas_rsmul {K : Ω → Op L} {c : Ω → ℝ} (hc : Measurable c) (h : EMeas K) :
    EMeas fun x => ((c x : ℝ) : ℂ) • K x :=
  EMeas.smul (Complex.measurable_ofReal.comp hc) h

theorem emeas_comm {A B : Ω → Op L} (hA : EMeas A) (hB : EMeas B) :
    EMeas fun x => PX.comm (A x) (B x) :=
  (hA.mul hB).sub (hB.mul hA)

theorem emeas_sum {ι : Type*} (s : Finset ι) {f : ι → Ω → Op L} (h : ∀ i ∈ s, EMeas (f i)) :
    EMeas fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using emeas_const (Ω := Ω) (0 : Op L)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem emeas_foldl {β : Type*} (l : List β) (f : β → Ω → Op L → Op L) (F : Ω → Op L)
    (hF : EMeas F) (hf : ∀ b ∈ l, ∀ G : Ω → Op L, EMeas G → EMeas fun x => f b x (G x)) :
    EMeas fun x => l.foldl (fun Y b => f b x Y) (F x) := by
  induction l generalizing F with
  | nil => exact hF
  | cons b l ih =>
    simp only [List.foldl_cons]
    exact ih _ (hf b (by simp) F hF) fun c hc G hG => hf c (List.mem_cons_of_mem _ hc) G hG

theorem measurableSet_emeas_zero {K : Ω → Op L} (h : EMeas K) : MeasurableSet {x | K x = 0} := by
  have : {x | K x = 0} = ⋂ i, ⋂ j, {x | K x i j = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx i j; rw [hx]; rfl
    · intro hx; ext i j; exact hx i j
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (h i j) measurable_const

end Helpers

/-! ## Roster facts along a renaming of states -/

section Facts
variable {L : ℕ}

theorem facts {Y Y' : GState L} (e : I1QRel.RIso Y Y') {P P' : Params} (hm : I1QNat.SameMeta P P') :
    (∀ i, e.eo i ∈ Weak.sel P' Y'.st ↔ i ∈ Weak.sel P Y.st) ∧
    (∀ i, Weak.Crowded P' Y'.st (e.eo i) ↔ Weak.Crowded P Y.st i) ∧
    (∀ i t, I1QNat.smap e.ea t ∈ Weak.acc P' Y'.st (e.eo i) ↔ t ∈ Weak.acc P Y.st i) ∧
    (∀ i t, Weak.tGrade P' Y'.st (e.eo i) (I1QNat.smap e.ea t) = Weak.tGrade P Y.st i t) ∧
    (∀ i t, Weak.tWeight P' Y'.st (e.eo i) (I1QNat.smap e.ea t) = Weak.tWeight P Y.st i t) := by
  obtain ⟨W', rfl, x, hxa, hxo, hxp, hxg⟩ := QPMRCPassIso.exists_over' e
  replace hxa := eq_of_heq hxa
  replace hxo := eq_of_heq hxo
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_⟩
  · rw [← hxo]; exact I1QNat.sel_iff x hm i
  · rw [← hxo]; exact I1QNat.crowded_iff x hm i
  · rw [← hxo, ← hxa]; exact I1QNat.acc_iff x hm i t
  · rw [← hxo, ← hxa]; exact I1QNat.tGrade_eq x hm i t
  · rw [← hxo, ← hxa]; exact I1QNat.tWeight_eq x hm i t

/-- The parameters read by the roster and by the majorants agree. -/
structure SameMetaM (P P' : Params) : Prop where
  sm : I1QNat.SameMeta P P'
  eps : P'.ε = P.ε
  bb : P'.B = P.B

theorem tM_eq {Y Y' : GState L} (e : I1QRel.RIso Y Y') {P P' : Params} (hm : SameMetaM P P')
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Weak.tM P' Y'.st (e.eo i) (I1QNat.smap e.ea t) = Weak.tM P Y.st i t := by
  obtain ⟨-, -, -, hg, hw⟩ := facts (P := P) (P' := P') e hm.sm
  unfold Weak.tM
  rw [hw i t, hg i t]
  unfold Params.M Params.Γ
  rw [hm.eps, hm.bb]

end Facts

section SEq
variable {L : ℕ}

theorem S_eq (X : State L) (n : ℕ) (h : n = X.part.n) :
    (X.S : Op L) = (List.ofFn fun c : Fin n => (X.gate (Fin.cast h c) : Op L)).prod := by
  subst h
  unfold State.S BHComponents.gates
  show ((List.map Prod.snd (List.ofFn fun j => (X.part.cell j, X.gate j))).prod : Op L) = _
  rw [List.map_ofFn, Submonoid.coe_list_prod, List.map_ofFn]
  rfl

end SEq

/-! ## The environment and the pass quantities -/

section Env
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}

/-- **A family of states renamed from a reference, with measurable values.** -/
structure Env (S : Set Ω) (G₀ : GState L) (P₀ : Params) (lng₀ : G₀.st.ord.idx → Prop)
    (Yf : S → GState L) (Pf : S → Params) (πf : ∀ x, I1WPass.Prim (Yf x).st)
    (lngf : ∀ x, (Yf x).st.ord.idx → Prop) where
  ex : ∀ x, I1QRel.RIso G₀ (Yf x)
  hm : ∀ x, SameMetaM P₀ (Pf x)
  hL : ∀ x, I1JNat.LngAgree P₀ (ex x).eo lng₀ (lngf x)
  ord : ∀ i, EMeas fun x : S => ((Yf x).st.ord.entry ((ex x).eo i)).op
  atom : ∀ j, EMeas fun x : S => ((Yf x).st.atom ((ex x).ea j)).op
  rho : ∀ j, Measurable fun x : S => QPMR.kρ ((Yf x).st.atom ((ex x).ea j)).kind
  pend : ∀ q, EMeas fun x : S => ((Yf x).st.pend.entry ((ex x).ep q)).op
  gate : ∀ c, EMeas fun x : S => ((Yf x).st.gate (QPMR.cellE (ex x) c) : Op L)
  U : EMeas fun x : S => ((Yf x).st.U : Op L)
  gd : ∀ i, EMeas fun x : S => (πf x).gd ((ex x).eo i)
  A : ∀ i t, EMeas fun x : S => (πf x).A ((ex x).eo i) (I1QNat.smap (ex x).ea t)

variable {S : Set Ω} {G₀ : GState L} {P₀ : Params} {lng₀ : G₀.st.ord.idx → Prop}
  {Yf : S → GState L} {Pf : S → Params} {πf : ∀ x, I1WPass.Prim (Yf x).st}
  {lngf : ∀ x, (Yf x).st.ord.idx → Prop}
  (E : Env S G₀ P₀ lng₀ Yf Pf πf lngf)
include E

theorem Env.cap_meas (i : G₀.st.ord.idx) (t : ShellIx G₀.st.aIdx) :
    Measurable fun x : S => I1WPass.cap (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)
      (I1QNat.smap (E.ex x).ea t) := by
  have hA := emeas_norm (E.A i t)
  by_cases hc : Weak.Crowded P₀ G₀.st i
  · have : (fun x : S => I1WPass.cap (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)
        (I1QNat.smap (E.ex x).ea t)) = fun _ => 1 := by
      funext x
      have := ((facts (E.ex x) (E.hm x).sm).2.1 i).2 hc
      simp [I1WPass.cap, this]
    rw [this]
    exact measurable_const
  · have : (fun x : S => I1WPass.cap (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)
        (I1QNat.smap (E.ex x).ea t)) =
        fun x => if ‖(πf x).A ((E.ex x).eo i) (I1QNat.smap (E.ex x).ea t)‖ = 0 then 1 else
          min 1 (Weak.tM P₀ G₀.st i t /
            ‖(πf x).A ((E.ex x).eo i) (I1QNat.smap (E.ex x).ea t)‖) := by
      funext x
      have hc' : ¬ Weak.Crowded (Pf x) (Yf x).st ((E.ex x).eo i) :=
        fun h => hc (((facts (E.ex x) (E.hm x).sm).2.1 i).1 h)
      simp only [I1WPass.cap, hc', ↓reduceIte, tM_eq (E.ex x) (E.hm x) i t]
    rw [this]
    exact Measurable.ite (measurableSet_eq_fun hA measurable_const) measurable_const
      (measurable_const.min (measurable_const.div hA))

theorem Env.ahat_meas (i : G₀.st.ord.idx) (t : ShellIx G₀.st.aIdx) :
    EMeas fun x : S => I1WPass.Ahat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)
      (I1QNat.smap (E.ex x).ea t) :=
  emeas_rsmul (E.cap_meas i t) (E.A i t)

theorem Env.aghat_meas (i : G₀.st.ord.idx) :
    EMeas fun x : S => I1WPass.Aghat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i) := by
  have : (fun x : S => I1WPass.Aghat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)) =
      fun x => ∑ t ∈ Weak.acc P₀ G₀.st i, I1WPass.Ahat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)
        (I1QNat.smap (E.ex x).ea t) := by
    funext x
    unfold I1WPass.Aghat
    symm
    exact Finset.sum_equiv (I1QNat.smapEquiv (E.ex x).ea)
      (fun t => ((facts (E.ex x) (E.hm x).sm).2.2.1 i t).symm) (fun t _ => rfl)
  rw [this]
  exact emeas_sum _ fun t _ => E.ahat_meas i t

theorem Env.D_meas : EMeas fun x : S => (Yf x).st.D := by
  have : (fun x : S => (Yf x).st.D) =
      fun x => ∑ j : G₀.st.aIdx, ((Yf x).st.atom ((E.ex x).ea j)).op := by
    funext x
    unfold State.D
    exact ((E.ex x).ea.sum_comp fun j => ((Yf x).st.atom j).op).symm
  rw [this]
  exact emeas_sum _ fun j _ => E.atom j

theorem Env.goff_meas (i : G₀.st.ord.idx) :
    EMeas fun x : S => I1WPass.goff (Yf x).st (πf x) ((E.ex x).eo i) :=
  (E.ord i).sub (E.gd i)

theorem Env.R_meas (i : G₀.st.ord.idx) (hi : i ∈ Weak.sel P₀ G₀.st) :
    EMeas fun x : S => R (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i) := by
  by_cases h : lng₀ i
  · have : (fun x : S => R (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i)) =
        fun x => ((Yf x).st.ord.entry ((E.ex x).eo i)).op := by
      funext x
      have := (E.hL x i hi).2 h
      simp [R, this]
    rw [this]
    exact E.ord i
  · have : (fun x : S => R (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i)) =
        fun x => I1WPass.goff (Yf x).st (πf x) ((E.ex x).eo i) +
          PX.comm (I1WPass.Aghat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i)) (Yf x).st.D := by
      funext x
      have : ¬ lngf x ((E.ex x).eo i) := fun h' => h ((E.hL x i hi).1 h')
      simp [R, this]
    rw [this]
    exact (E.goff_meas i).add (emeas_comm (E.aghat_meas i) E.D_meas)

theorem Env.nest_meas (F : S → Op L) (hF : EMeas F)
    (l : List (G₀.st.ord.idx × ShellIx G₀.st.aIdx)) :
    EMeas fun x : S => QPMRCPassIso.nestR (Pf x) (Yf x).st (πf x) (F x)
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2)) := by
  have : (fun x : S => QPMRCPassIso.nestR (Pf x) (Yf x).st (πf x) (F x)
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2))) =
      fun x => l.foldl (fun Y p => PX.comm (I1WPass.Ahat (Pf x) (Yf x).st (πf x) ((E.ex x).eo p.1)
        (I1QNat.smap (E.ex x).ea p.2)) Y) (F x) := by
    funext x
    simp only [QPMRCPassIso.nestR, List.foldl_map]
  rw [this]
  exact emeas_foldl l (fun p x Y => PX.comm (I1WPass.Ahat (Pf x) (Yf x).st (πf x)
    ((E.ex x).eo p.1) (I1QNat.smap (E.ex x).ea p.2)) Y) F hF
    fun p _ G hG => emeas_comm (E.ahat_meas p.1 p.2) hG

theorem Env.sOpR_meas (i : G₀.st.ord.idx) (κ : Weak.SeedKind)
    (h : κ ≠ Weak.SeedKind.unsel → i ∈ Weak.sel P₀ G₀.st) :
    EMeas fun x : S => QPMRCPassIso.sOpR (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i, κ) := by
  cases κ with
  | unsel => exact E.ord i
  | diag => exact E.gd i
  | off => exact E.goff_meas i
  | res => exact E.R_meas i (h (by simp))
  | long => exact E.ord i

theorem Env.wOpR_meas (i : G₀.st.ord.idx) (κ : Weak.SeedKind) (m : ℕ)
    (h : κ ≠ Weak.SeedKind.unsel → i ∈ Weak.sel P₀ G₀.st)
    (l : List (G₀.st.ord.idx × ShellIx G₀.st.aIdx)) :
    EMeas fun x : S => QPMRCPassIso.wOpR (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i, κ) m
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2)) := by
  unfold QPMRCPassIso.wOpR
  exact emeas_rsmul (c := fun _ => QPMRCPassIso.coefR κ m) measurable_const
    (E.nest_meas _ (E.sOpR_meas i κ h) l)

theorem Env.qOpR_meas (F : S → Op L) (hF : EMeas F) (m : ℕ)
    (l : List (G₀.st.ord.idx × ShellIx G₀.st.aIdx)) :
    EMeas fun x : S => QPMRCPassIso.qOpR (Pf x) (Yf x).st (πf x) (F x) m
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2)) := by
  unfold QPMRCPassIso.qOpR
  exact emeas_rsmul (c := fun _ => (1 : ℝ) / m.factorial) measurable_const (E.nest_meas F hF l)

theorem Env.zOpR_meas (i : G₀.st.ord.idx) (hi : i ∈ Weak.sel P₀ G₀.st) (m : ℕ)
    (l : List (G₀.st.ord.idx × ShellIx G₀.st.aIdx)) :
    EMeas fun x : S => QPMRCPassIso.zOpR (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i) m
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2)) := by
  have : (fun x : S => QPMRCPassIso.zOpR (Pf x) (Yf x).st (πf x) (lngf x) ((E.ex x).eo i) m
      (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2))) =
      fun x => ((if lng₀ i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial : ℝ) : ℂ) •
        QPMRCPassIso.nestR (Pf x) (Yf x).st (πf x) (R (Pf x) (Yf x).st (πf x) (lngf x)
          ((E.ex x).eo i)) (l.map fun p => ((E.ex x).eo p.1, I1QNat.smap (E.ex x).ea p.2)) := by
    funext x
    unfold QPMRCPassIso.zOpR
    have := E.hL x i hi
    by_cases h : lng₀ i
    · simp [h, this.2 h]
    · have h' : ¬ lngf x ((E.ex x).eo i) := fun h' => h (this.1 h')
      simp [h, h']
  rw [this]
  exact emeas_rsmul (c := fun _ => (if lng₀ i then (1 : ℝ) / m.factorial else 1 / (m + 1).factorial))
    measurable_const (E.nest_meas _ (E.R_meas i hi) l)

theorem Env.Ahat_tot_meas :
    EMeas fun x : S => Ahat_tot (Pf x) (Yf x).st (πf x) (lngf x) := by
  have : (fun x : S => Ahat_tot (Pf x) (Yf x).st (πf x) (lngf x)) =
      fun x => ∑ i ∈ (Weak.sel P₀ G₀.st).filter (fun i => ¬ lng₀ i),
        I1WPass.Aghat (Pf x) (Yf x).st (πf x) ((E.ex x).eo i) := by
    funext x
    unfold Ahat_tot
    symm
    refine Finset.sum_equiv (E.ex x).eo (fun i => ?_) (fun i _ => rfl)
    unfold short
    rw [Finset.mem_filter, Finset.mem_filter, (facts (E.ex x) (E.hm x).sm).1 i]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((E.hL x i h1).1 h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ((E.hL x i h1).2 h)⟩
  rw [this]
  exact emeas_sum _ fun i _ => E.aghat_meas i

theorem Env.S_meas : EMeas fun x : S => ((Yf x).st.S : Op L) := by
  have : (fun x : S => ((Yf x).st.S : Op L)) = fun x =>
      ((List.finRange G₀.st.part.n).map fun c =>
        ((Yf x).st.gate (QPMR.cellE (E.ex x) c) : Op L)).prod := by
    funext x
    rw [S_eq (Yf x).st G₀.st.part.n (congrArg Partition.n (E.ex x).part_eq).symm, List.ofFn_eq_map]
    rfl
  rw [this]
  exact emeas_list_prod (List.finRange G₀.st.part.n)
    (fun c x => ((Yf x).st.gate (QPMR.cellE (E.ex x) c) : Op L)) fun c _ => E.gate c

theorem Env.gen_meas : EMeas fun x : S => gen (Pf x) (Yf x).st (πf x) (lngf x) :=
  ((E.S_meas.star).mul E.Ahat_tot_meas).mul E.S_meas

theorem Env.newU_meas :
    EMeas fun x : S => ((newU (Pf x) (Yf x).st (πf x) (lngf x) : unitaryGroup (Config L) ℂ) : Op L) :=
  (emeas_exp E.gen_meas).mul E.U

end Env

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}

/-- **Restriction along a measurable map** of the parameter set. -/
def Env.comp {S S' : Set Ω} {G₀ : GState L} {P₀ : Params} {lng₀ : G₀.st.ord.idx → Prop}
    {Yf : S → GState L} {Pf : S → Params} {πf : ∀ x, I1WPass.Prim (Yf x).st}
    {lngf : ∀ x, (Yf x).st.ord.idx → Prop} (E : Env S G₀ P₀ lng₀ Yf Pf πf lngf)
    (g : S' → S) (hg : Measurable g) :
    Env S' G₀ P₀ lng₀ (fun y => Yf (g y)) (fun y => Pf (g y)) (fun y => πf (g y))
      (fun y => lngf (g y)) where
  ex y := E.ex (g y)
  hm y := E.hm (g y)
  hL y := E.hL (g y)
  ord i := QPMR.emeas_comp (E.ord i) hg
  atom j := QPMR.emeas_comp (E.atom j) hg
  rho j := (E.rho j).comp hg
  pend q := QPMR.emeas_comp (E.pend q) hg
  gate c := QPMR.emeas_comp (E.gate c) hg
  U := QPMR.emeas_comp E.U hg
  gd i := QPMR.emeas_comp (E.gd i) hg
  A i t := QPMR.emeas_comp (E.A i t) hg

/-- **Change of the reference** along a fixed renaming. -/
def Env.reframe {S : Set Ω} {G₀ G₁ : GState L} {P₀ P₁ : Params}
    {lng₀ : G₀.st.ord.idx → Prop} {Yf : S → GState L} {Pf : S → Params}
    {πf : ∀ x, I1WPass.Prim (Yf x).st} {lngf : ∀ x, (Yf x).st.ord.idx → Prop}
    (E : Env S G₀ P₀ lng₀ Yf Pf πf lngf) (g : I1QRel.RIso G₁ G₀) (lng₁ : G₁.st.ord.idx → Prop)
    (hm₁ : ∀ x, SameMetaM P₁ (Pf x))
    (hL₁ : ∀ x, I1JNat.LngAgree P₁ (g.trans (E.ex x)).eo lng₁ (lngf x)) :
    Env S G₁ P₁ lng₁ Yf Pf πf lngf where
  ex x := g.trans (E.ex x)
  hm := hm₁
  hL := hL₁
  ord i := E.ord (g.eo i)
  atom j := E.atom (g.ea j)
  rho j := E.rho (g.ea j)
  pend q := E.pend (g.ep q)
  gate c := E.gate (QPMR.cellE g c)
  U := E.U
  gd i := E.gd (g.eo i)
  A i t := by
    have := E.A (g.eo i) (I1QNat.smap g.ea t)
    simp only [I1QNat.smap_smap] at this
    exact this

end Transfer

end QPMRCPassMeas
