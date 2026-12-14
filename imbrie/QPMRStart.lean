import imbrie.QPMR
import imbrie.QUGaugeBorel
import imbrie.I1ZRoster
import imbrie.I1ZSkel
import imbrie.I1YRoster
import imbrie.I1YSkel
import imbrie.I1YDefs
import imbrie.I1ZDefs

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QUGaugeBorel

namespace QPMRStart

open PX.FC PX.SB I1ZRoster I1ZSkel I1YRoster I1YSkel I1YDefs I1ZDefs

theorem roster_fstartY (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) :
    rosterView (fstartY P n μ ω o L plus) = rosterRYof (yOut P μ o L) (yOrigs P μ o L) (live_orig P μ o) plus := by
  rfl

private theorem reindex_refl_of {L : ℕ} {R R' R₀ : Roster L}
    (h1 : R = R₀) (h2 : R' = R₀)
    (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx)
    (ha : HEq ea (Equiv.refl R₀.aIdx)) (ho : HEq eo (Equiv.refl R₀.oIdx))
    (hp : HEq ep (Equiv.refl R₀.pIdx)) (hg : HEq eg (Equiv.refl R₀.gIdx)) :
    I1QRel.reindex R ea eo ep eg = R' := by
  subst h1; subst h2; cases ha; cases ho; cases hp; cases hg; rfl

/-- The renaming between the canonical starts at two samples (the index types do not read the
sample). -/
def isoStart (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω ω' : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) :
    I1QRel.RIso (fstartY P n μ ω o L plus) (fstartY P n μ ω' o L plus) :=
  ⟨Equiv.refl ((Fin L ⊕ Fin (L + 1)) ⊕ PosIdxY (sOutYm P μ o L)),
    Equiv.refl (OrdIdxY (sOutYm P μ o L)),
    Equiv.refl (PendIdxY (sOrigsYm P μ o L)),
    Equiv.refl (OrigIdxY (sOrigsYm P μ o L)),
    reindex_refl_of (roster_fstartY P n μ ω o L plus) (roster_fstartY P n μ ω' o L plus)
      _ _ _ _ HEq.rfl HEq.rfl HEq.rfl HEq.rfl⟩

/-! ## Measurable families of sectors -/

section Sectors
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}

/-- The measurability hypotheses on the sample. -/
structure SampleMeas (ω : Ω → Disorder) : Prop where
  field : ∀ y, Measurable fun x => field (ω x) y
  trans : ∀ y, Measurable fun x => transverse (ω x) y
  bond : ∀ y, Measurable fun x => bond (ω x) y

/-- The default sector (zero). -/
def dT (b : Bool) : Prefix.Term L b where
  degree := 1
  positive := Nat.one_pos
  visit := Birth.Geometry.Ival.point 0
  flip := 0
  row := fun _ => 0
  inside := fun _ _ => rfl
  reads := fun _ _ _ => rfl
  paired := fun s => by simp

/-- **A family of sectors with the data of a roster term and Borel rows.** -/
def RegM {b : Bool} (f : Ω → Prefix.Term L b) (y : RT L) : Prop :=
  (∀ x, skOf (f x) = y.sk) ∧ ∀ s, Measurable fun x => (f x).row s

/-- **A family of lists with the data of a roster list, entry by entry, with Borel rows.** -/
inductive LM {b : Bool} : (Ω → List (Prefix.Term L b)) → List (RT L) → Prop
  | nil {xs : Ω → List (Prefix.Term L b)} : (∀ x, xs x = []) → LM xs []
  | cons {xs : Ω → List (Prefix.Term L b)} {y : RT L} {ys : List (RT L)}
      (h : Ω → Prefix.Term L b) (t : Ω → List (Prefix.Term L b)) :
      (∀ x, xs x = h x :: t x) → RegM h y → LM t ys → LM xs (y :: ys)

theorem LM.congr {b : Bool} {xs xs' : Ω → List (Prefix.Term L b)} {ys : List (RT L)}
    (h : LM xs ys) (e : ∀ x, xs x = xs' x) : LM xs' ys := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem LM.lsk {b : Bool} {xs : Ω → List (Prefix.Term L b)} {ys : List (RT L)} (h : LM xs ys) :
    ∀ x, LSk (xs x) ys := by
  induction h with
  | nil e => intro x; rw [e x]; rfl
  | cons h t e hh _ ih => intro x; rw [e x]; exact lsk_cons.mpr ⟨hh.1 x, ih x⟩

theorem lm_append {b : Bool} {xs xs' : Ω → List (Prefix.Term L b)} {ys ys' : List (RT L)}
    (h : LM xs ys) (h' : LM xs' ys') : LM (fun x => xs x ++ xs' x) (ys ++ ys') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons hd t e hh _ ih => exact LM.cons hd _ (fun x => by simp [e x]) hh ih

theorem lm_single {b : Bool} {f : Ω → Prefix.Term L b} {y : RT L} (h : RegM f y) :
    LM (fun x => [f x]) [y] := LM.cons f (fun _ => []) (fun _ => rfl) h (LM.nil fun _ => rfl)

theorem lm_filter {b : Bool} {xs : Ω → List (Prefix.Term L b)} {ys : List (RT L)}
    {p : Prefix.Term L b → Bool} {q : RT L → Bool} (h : LM xs ys)
    (hpq : ∀ a y, skOf a = y.sk → p a = q y) :
    LM (fun x => (xs x).filter p) (ys.filter q) := by
  induction h with
  | nil e => exact LM.nil fun x => by simp [e x]
  | @cons xs y ys hd t e hh _ ih =>
    by_cases hq : q y = true
    · rw [List.filter_cons_of_pos hq]
      refine LM.cons hd (fun x => (t x).filter p) (fun x => ?_) hh ih
      rw [e x, List.filter_cons_of_pos (by rw [hpq _ _ (hh.1 x)]; exact hq)]
    · rw [List.filter_cons_of_neg hq]
      refine ih.congr fun x => ?_
      rw [e x, List.filter_cons_of_neg (by rw [hpq _ _ (hh.1 x)]; exact hq)]

theorem lm_flatMap {b c : Bool} {xs : Ω → List (Prefix.Term L b)} {ys : List (RT L)}
    {B : Ω → Prefix.Term L b → List (Prefix.Term L c)} {g : RT L → List (RT L)} (h : LM xs ys)
    (hB : ∀ (f : Ω → Prefix.Term L b) y, RegM f y → LM (fun x => B x (f x)) (g y)) :
    LM (fun x => (xs x).flatMap (B x)) (ys.flatMap g) := by
  induction h with
  | nil e => exact LM.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    rw [List.flatMap_cons]
    refine (lm_append (hB hd _ hh) ih).congr fun x => ?_
    simp [e x]

theorem lm_map {b c : Bool} {xs : Ω → List (Prefix.Term L b)} {ys : List (RT L)}
    {M : Ω → Prefix.Term L b → Prefix.Term L c} {g : RT L → RT L} (h : LM xs ys)
    (hM : ∀ (f : Ω → Prefix.Term L b) y, RegM f y → RegM (fun x => M x (f x)) (g y)) :
    LM (fun x => (xs x).map (M x)) (ys.map g) := by
  induction h with
  | nil e => exact LM.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    exact LM.cons (fun x => M x (hd x)) (fun x => (t x).map (M x)) (fun x => by simp [e x])
      (hM hd _ hh) ih

theorem lm_range {b : Bool} (N : ℕ) {f : ℕ → Ω → List (Prefix.Term L b)} {g : ℕ → List (RT L)}
    (h : ∀ k, LM (f k) (g k)) :
    LM (fun x => (List.range N).flatMap fun k => f k x) ((List.range N).flatMap g) := by
  induction N with
  | zero => exact LM.nil fun _ => rfl
  | succ N ih =>
    rw [List.range_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact lm_append ih (h N)

theorem LM.get {b : Bool} {xs : Ω → List (Prefix.Term L b)} {ys : List (RT L)} (h : LM xs ys) :
    ∀ (p : ℕ) (hp : p < ys.length), RegM (fun x => (xs x).getD p (dT b)) ys[p] := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 y0 ys0 hd t e hh _ ih =>
    intro p hp
    cases p with
    | zero =>
      refine ⟨fun x => ?_, fun s => ?_⟩
      · simpa [e x] using hh.1 x
      · have : (fun x => ((xs0 x).getD 0 (dT b)).row s) = fun x => (hd x).row s :=
          funext fun x => by simp [e x]
        rw [show ((fun x => (xs0 x).getD 0 (dT b)) : Ω → Prefix.Term L b) = _ from rfl]
        exact this ▸ hh.2 s
    | succ p =>
      have := ih p (by simpa using hp)
      refine ⟨fun x => ?_, fun s => ?_⟩
      · simpa [e x] using this.1 x
      · have h2 : (fun x => ((xs0 x).getD (p + 1) (dT b)).row s) =
            fun x => ((t x).getD p (dT b)).row s := funext fun x => by simp [e x]
        exact h2 ▸ this.2 s

end Sectors

/-! ## The constructors of the prefix keep Borel rows -/

section Prims
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ} {ω : Ω → Disorder}

theorem measB_bareEnergy (h : SampleMeas ω) (o : ℤ) (s : Config L) :
    Measurable fun x => bareEnergy (ω x) o s := by
  unfold bareEnergy
  refine Measurable.add (Finset.measurable_sum _ fun i _ => (h.field _).mul_const _)
    (Finset.measurable_sum _ fun k _ => ((h.bond _).mul_const _).mul_const _)

theorem measB_radius (h : SampleMeas ω) (Q : Birth.Geometry.Ival) :
    Measurable fun x => Birth.Records.radius Q (ω x) := by
  unfold Birth.Records.radius
  refine Measurable.sqrt (Measurable.add ?_ ?_)
  · exact Finset.measurable_sum _ fun z _ =>
      ((h.field z).pow_const 2).add ((h.trans z).pow_const 2)
  · exact Finset.measurable_sum _ fun z _ => (h.bond z).pow_const 2

theorem measB_fδ (χ : Birth.Stage.Cutoff) : Measurable fun p : ℝ × ℝ => χ.fδ p.1 p.2 := by
  unfold Birth.Stage.Cutoff.fδ
  exact (χ.smooth.continuous.measurable.comp (measurable_snd.div measurable_fst)).div measurable_snd

theorem regM_leaf (h : SampleMeas ω) (γ : ℝ) (o : ℤ) (i : Fin L) :
    RegM (fun x => Prefix.leaf γ (ω x) o i) (rLeaf i) :=
  ⟨fun _ => rfl, fun _ => measurable_const.mul (h.trans _)⟩

theorem regM_scale {f : Ω → Prefix.Regular L} {y y' : RT L} (hf : RegM f y) (c : ℝ)
    (hy : y'.sk = y.sk) : RegM (fun x => Prefix.scale c (f x)) y' :=
  ⟨fun x => by rw [hy]; exact hf.1 x, fun s => measurable_const.mul (hf.2 s)⟩

theorem regM_off {f : Ω → Prefix.Regular L} {y : RT L} (hf : RegM f y) :
    RegM (fun x => Prefix.offPart (f x)) (yOff y) := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  simp only [Prefix.offPart, Prefix.scale]
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  simp only [e]
  exact measurable_const.mul (hf.2 s)

theorem regM_diag {f : Ω → Prefix.Regular L} {y : RT L} (hf : RegM f y) :
    RegM (fun x => Prefix.diagonalPart (f x)) (yDiag y) := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  simp only [Prefix.diagonalPart, Prefix.scale]
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  simp only [e]
  exact measurable_const.mul (hf.2 s)

theorem regM_invert (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (o : ℤ)
    {f : Ω → Prefix.Regular L} {y : RT L} (hf : RegM f y) :
    RegM (fun x => Prefix.invert χ n (ω x) o (f x)) y := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  have e := fun x => sk_eq_iff.mp (hf.1 x)
  simp only [Prefix.invert]
  have hv : ∀ x, (f x).visit = y.visit := fun x => (e x).2.1
  have hg : Measurable fun x => Prefix.gap (ω x) o (f x) s := by
    unfold Prefix.gap
    simp only [(e _).2.2]
    exact (measB_bareEnergy h o s).sub (measB_bareEnergy h o _)
  have hc : Measurable fun x => Prefix.cutoff n (ω x) o y.visit := by
    unfold Prefix.cutoff
    exact (measB_radius h _).mul_const _
  have : (fun x => χ.fδ (Prefix.cutoff n (ω x) o (f x).visit) (Prefix.gap (ω x) o (f x) s) *
      (f x).row s) =
      fun x => χ.fδ (Prefix.cutoff n (ω x) o y.visit) (Prefix.gap (ω x) o (f x) s) * (f x).row s :=
    funext fun x => by rw [hv x]
  show Measurable fun x => χ.fδ (Prefix.cutoff n (ω x) o (f x).visit)
    (Prefix.gap (ω x) o (f x) s) * (f x).row s
  rw [this]
  exact ((measB_fδ χ).comp (hc.prodMk hg)).mul (hf.2 s)

theorem regM_residual (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) {f : Ω → Prefix.Regular L} {y : RT L} (hf : RegM f y) :
    RegM (fun x => Prefix.residual χ n (ω x) o (f x)) y := by
  refine ⟨fun x => hf.1 x, fun s => ?_⟩
  have e := fun x => sk_eq_iff.mp (hf.1 x)
  have hi := (regM_invert h χ n o hf).2 s
  have hg : Measurable fun x => Prefix.gap (ω x) o (f x) s := by
    unfold Prefix.gap
    simp only [(e _).2.2]
    exact (measB_bareEnergy h o s).sub (measB_bareEnergy h o _)
  exact (hf.2 s).sub (hg.mul hi)

theorem regM_bracket {g : Ω → Prefix.Generator L} {f : Ω → Prefix.Regular L} {g' y : RT L}
    (hg : RegM g g') (hf : RegM f y) : RegM (fun x => Prefix.bracket (g x) (f x)) (rBracket g' y) := by
  have eg := fun x => sk_eq_iff.mp (hg.1 x)
  have ef := fun x => sk_eq_iff.mp (hf.1 x)
  refine ⟨fun x => ?_, fun s => ?_⟩
  · rw [sk_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [Prefix.bracket, rBracket, (eg x).1, (ef x).1]
    · simp [Prefix.bracket, rBracket, (eg x).2.1, (ef x).2.1]
    · simp [Prefix.bracket, rBracket, (eg x).2.2, (ef x).2.2]
  · simp only [Prefix.bracket]
    simp only [fun x => (eg x).2.2, fun x => (ef x).2.2]
    exact ((hg.2 s).mul (hf.2 _)).sub ((hf.2 s).mul (hg.2 _))

end Prims

/-! ## Lists and the run -/

section Lists
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ} {ω : Ω → Disorder}

theorem emeas_value {b : Bool} {f : Ω → Prefix.Term L b} {y : RT L} (hf : RegM f y) :
    EMeas fun x => (f x).value := by
  intro s t
  have e : ∀ x, (f x).flip = y.flip := fun x => (sk_eq_iff.mp (hf.1 x)).2.2
  simp only [Prefix.Term.value, GraphRotation.op, e]
  by_cases hts : t = s + y.flip
  · simp only [hts, ite_true]
    exact Complex.measurable_ofReal.comp (hf.2 s)
  · simp only [hts, ite_false]
    exact measurable_const

theorem emeas_total {b : Bool} {gs : Ω → List (Prefix.Term L b)} {gs' : List (RT L)}
    (h : LM gs gs') : EMeas fun x => Prefix.total (gs x) := by
  induction h with
  | nil e => intro s t; simp only [e, Prefix.total_nil]; exact measurable_const
  | cons hd t e hh _ ih =>
    intro s u
    simp only [e, Prefix.total_cons]
    exact (emeas_value hh s u).add (ih s u)

theorem emeas_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Ω → Matrix ι ι ℂ}
    (hK : EMeas K) : EMeas fun x => NormedSpace.exp (K x) := by
  have hm : Measurable K := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hK i j
  have hexp : Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
    open scoped Matrix.Norms.L2Operator in
    exact continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt
  have := hexp.measurable.comp hm
  intro i j
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp this)

theorem lm_children {g : Ω → Prefix.Generator L} {g' : RT L} (hg : RegM g g')
    {xs : Ω → List (Prefix.Regular L)} {ys : List (RT L)} (h : LM xs ys) :
    LM (fun x => Prefix.children (g x) (xs x)) (rChildren g' ys) := by
  unfold Prefix.children rChildren
  refine lm_flatMap h (B := fun x a => if Prefix.Joins (g x).visit a.visit then
    [Prefix.bracket (g x) a] else []) ?_
  intro f y hf
  have hj : ∀ x, Prefix.Joins (g x).visit (f x).visit ↔ rJoins g'.visit y.visit = true := by
    intro x
    rw [(sk_eq_iff.mp (hg.1 x)).2.1, (sk_eq_iff.mp (hf.1 x)).2.1]; simp [rJoins, Prefix.Joins]
  by_cases hJ : rJoins g'.visit y.visit = true
  · simp only [hJ, ite_true]
    refine (lm_single (regM_bracket hg hf)).congr fun x => ?_
    simp [(hj x).mpr hJ]
  · simp only [hJ]
    exact LM.nil fun x => by simp [hj x, hJ]

theorem lm_layer {gs : Ω → List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LM gs gs')
    {xs : Ω → List (Prefix.Regular L)} {ys : List (RT L)} (h : LM xs ys) (p : ℕ) :
    LM (fun x => Prefix.layer (gs x) (xs x) p) (rLayer gs' ys p) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    refine lm_flatMap hg (B := fun x g => Prefix.children g (Prefix.layer (gs x) (xs x) p)) ?_
    intro f y hf
    exact lm_children hf ih

theorem lm_scale {xs : Ω → List (Prefix.Regular L)} {ys : List (RT L)} (h : LM xs ys) (c : ℝ)
    (q : ℚ) : LM (fun x => (xs x).map (Prefix.scale c)) (ys.map (rScale q)) :=
  lm_map h (M := fun _ => Prefix.scale c) (fun _ _ hf => regM_scale hf c rfl)

theorem lm_correction {gs : Ω → List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LM gs gs')
    {off ord : Ω → List (Prefix.Regular L)} {off' ord' : List (RT L)} (ho : LM off off')
    (hr : LM ord ord') (k : ℕ) :
    LM (fun x => Prefix.correction (gs x) (off x) (ord x) k) (rCorrection gs' off' ord' k) :=
  lm_append (lm_scale (lm_layer hg ho _) _ _) (lm_scale (lm_layer hg hr _) _ _)

theorem lm_leaves (h : SampleMeas ω) (γ : ℝ) (o : ℤ) (L : ℕ) :
    LM (fun x => Prefix.leaves γ (ω x) o L) (rLeaves L) := by
  unfold Prefix.leaves rLeaves
  have key : ∀ (m : ℕ) (f : Fin m → Fin L),
      LM (fun x => List.ofFn fun i => Prefix.leaf γ (ω x) o (f i))
        (List.ofFn fun i => rLeaf (f i)) := by
    intro m
    induction m with
    | zero => intro f; exact LM.nil fun _ => rfl
    | succ m ih =>
      intro f
      simp only [List.ofFn_succ]
      exact LM.cons (fun x => Prefix.leaf γ (ω x) o (f 0))
        (fun x => List.ofFn fun i => Prefix.leaf γ (ω x) o (f i.succ)) (fun _ => rfl)
        (regM_leaf h γ o (f 0)) (ih _)
  exact key L id

/-- **A prefix state with Borel sectors against a roster state.** -/
structure RunM {N : ℕ} (s : Ω → Prefix.State L N) (r : RState L) : Prop where
  diag : LM (fun x => (s x).diagonal) r.diagonal
  reg : LM (fun x => (s x).regular) r.regular
  U : EMeas fun x => ((s x).U : Op L)

theorem sel_pq (j : ℕ) (a : Prefix.Regular L) (y : RT L) (h : skOf a = y.sk) :
    Prefix.select j a = rSelect j y := by
  simp [Prefix.select, rSelect, (sk_eq_iff.mp h).1]

theorem runM_advance (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) (N j : ℕ) {s : Ω → Prefix.State L N} {r : RState L} (hr : RunM s r) :
    RunM (fun x => Prefix.advance χ n (ω x) o j (s x)) (yAdvance N j r) := by
  have hc : LM (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (rSelect j)) := lm_filter hr.reg (sel_pq j)
  have hn : LM (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !rSelect j a) :=
    lm_filter hr.reg (fun a y ha => by rw [sel_pq j a y ha])
  have hds : LM (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) :=
    lm_append hr.diag (lm_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => regM_diag hf)
  have hoff : LM (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) :=
    lm_map hc (M := fun _ => Prefix.offPart) fun f y hf => regM_off hf
  have hgs : LM (fun x => Prefix.generators χ n (ω x) o j (s x)) (yGens j r) := by
    have := lm_map hc (M := fun x a => Prefix.invert χ n (ω x) o (Prefix.offPart a))
      (g := yOff) fun f y hf => regM_invert h χ n o (regM_off hf)
    refine this.congr fun x => ?_
    simp [Prefix.generators, List.map_map, Function.comp_def]
  have hord := lm_append hds hn
  have hcor := fun k => lm_correction hgs hoff hord k
  refine ⟨hds, lm_append hn (lm_range N hcor), ?_⟩
  intro a b
  show Measurable fun x => (((Prefix.rotation (Prefix.generators χ n (ω x) o j (s x)) *
    (s x).U : Matrix.unitaryGroup (Config L) ℂ) : Op L)) a b
  have := ((emeas_exp (emeas_total hgs)).mul hr.U) a b
  simpa [Prefix.rotation] using this

end Lists

/-! ## Evaluation along the family isomorphisms -/

section Ev
variable {L : ℕ}

theorem getD_eq {b : Bool} (xs : List (Prefix.Term L b)) (i : Fin xs.length) :
    xs.get i = xs.getD i.val (dT b) := by
  simp [List.getD_eq_getElem?_getD]

theorem ev_ofList {xs : List (Prefix.Regular L)} {ys : List (RT L)} (h : LSk xs ys)
    (j : Fin ys.length) :
    (SFam.ofList xs).term ((FIso.ofList h).e.symm j) = xs.getD j.val (dT false) := by
  show xs.get (Fin.cast h.length.symm j) = _
  rw [getD_eq]; rfl

theorem ev_series {w : ℕ → List (Prefix.Regular L)} {w' : ℕ → List (RT L)}
    (h : ∀ k, LSk (w k) (w' k)) (j : Σ k : ℕ, Fin (w' k).length) :
    (SFam.series w).term ((FIso.series h).e.symm j) = (w j.1).getD j.2.val (dT false) := by
  obtain ⟨k, p⟩ := j
  show (w k).get (Fin.cast (h k).length.symm p) = _
  rw [getD_eq]; rfl

theorem ev_rotate {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    {F : SFam L} {G : RFam L} (I : FIso F G) (i : G.idx) (m : ℕ)
    (p : Fin (rLayer gs' [G.term i] m).length) :
    (F.rotate gs).term ((FIso.rotate hg I).e.symm ⟨i, m, p⟩) =
      Prefix.scale ((m.factorial : ℝ)⁻¹)
        ((Prefix.layer gs [F.term (I.e.symm i)] m).getD p.val (dT false)) := by
  obtain ⟨z, rfl⟩ := I.e.surjective i
  rw [Equiv.symm_apply_apply]
  have : (FIso.rotate hg I).e.symm ⟨I.e z, m, p⟩ = ⟨z, m, Fin.cast
      (lsk_layer hg (lsk_single (I.sk z)) m).length.symm p⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  rw [this]
  show Prefix.scale _ ((Prefix.layer gs [F.term z] m).get _) = _
  rw [getD_eq]; rfl

theorem ev_integral {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs')
    {x : Prefix.Regular L} {x' : RT L} (hx : skOf x = x'.sk) (m : ℕ)
    (p : Fin (rLayer gs' [x'] m).length) :
    (SFam.integral gs x).term ((FIso.integral hg hx).e.symm ⟨m, p⟩) =
      Prefix.scale (((m + 1).factorial : ℝ)⁻¹) ((Prefix.layer gs [x] m).getD p.val (dT false)) := by
  have : (FIso.integral hg hx).e.symm ⟨m, p⟩ = ⟨m, Fin.cast
      (lsk_layer hg (lsk_single hx) m).length.symm p⟩ := by
    exact (Equiv.symm_apply_eq _).2 rfl
  rw [this]
  show Prefix.scale _ ((Prefix.layer gs [x] m).get _) = _
  rw [getD_eq]; rfl

end Ev

/-! ## The run -/

section RunSec
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ} {ω : Ω → Disorder}

theorem runM_run (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ k, RunM (fun x => Prefix.run χ n N mask γ (ω x) o L k) (yRun N mask o L k)
  | 0 => by
    refine ⟨LM.nil fun _ => rfl, ?_, fun a b => measurable_const⟩
    exact lm_filter (lm_leaves h γ o L) (fun a y ha => by simp [(sk_eq_iff.mp ha).2.1])
  | k + 1 => runM_advance h χ n o N (k + 1) (runM_run h χ n N mask γ o k)

theorem adv_data (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics)
    (o : ℤ) (N j : ℕ) {s : Ω → Prefix.State L N} {r : RState L} (hr : RunM s r) :
    LM (fun x => Prefix.generators χ n (ω x) o j (s x)) (yGens j r) ∧
    LM (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) ∧
    LM (fun x => ((s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart) ++ (s x).regular.filter fun a => !Prefix.select j a)
      ((r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) ++
        r.regular.filter fun a => !rSelect j a) := by
  have hc : LM (fun x => ((s x).regular.filter (Prefix.select j)))
      (r.regular.filter (rSelect j)) := lm_filter hr.reg (sel_pq j)
  have hn : LM (fun x => ((s x).regular.filter fun a => !Prefix.select j a))
      (r.regular.filter fun a => !rSelect j a) :=
    lm_filter hr.reg (fun a y ha => by rw [sel_pq j a y ha])
  have hds : LM (fun x => (s x).diagonal ++ ((s x).regular.filter (Prefix.select j)).map
        Prefix.diagonalPart)
      (r.diagonal ++ (r.regular.filter (rSelect j)).map yDiag) :=
    lm_append hr.diag (lm_map hc (M := fun _ => Prefix.diagonalPart) fun f y hf => regM_diag hf)
  have hoff : LM (fun x => ((s x).regular.filter (Prefix.select j)).map Prefix.offPart)
      ((r.regular.filter (rSelect j)).map yOff) :=
    lm_map hc (M := fun _ => Prefix.offPart) fun f y hf => regM_off hf
  refine ⟨?_, hoff, lm_append hds hn⟩
  have := lm_map hc (M := fun x a => Prefix.invert χ n (ω x) o (Prefix.offPart a))
    (g := yOff) fun f y hf => regM_invert h χ n o (regM_off hf)
  refine this.congr fun x => ?_
  simp [Prefix.generators, List.map_map, Function.comp_def]

theorem ev_add_inl {F F' : SFam L} {G G' : RFam L} (I : FIso F G) (J : FIso F' G') (j : G.idx) :
    (F.add F').term ((FIso.add I J).e.symm (Sum.inl j)) = F.term (I.e.symm j) := rfl

theorem ev_add_inr {F F' : SFam L} {G G' : RFam L} (I : FIso F G) (J : FIso F' G') (j : G'.idx) :
    (F.add F').term ((FIso.add I J).e.symm (Sum.inr j)) = F'.term (J.e.symm j) := rfl

theorem tailM (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ (k : ℕ) (j : (rTailFam (yRun N mask o L k).tail).idx),
      RegM (fun x => (tailFam (Prefix.run χ n N mask γ (ω x) o L k).tail).term
        ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L k).tail).e.symm j))
        ((rTailFam (yRun N mask o L k).tail).term j)
  | 0, j => Empty.elim j
  | k + 1, j => by
    have ih := tailM h χ n N mask γ o k
    have hr := runM_run h χ n N mask γ o (L := L) k
    obtain ⟨hgs, hoff, hord⟩ := adv_data h χ n o N (k + 1) hr
    refine ⟨fun x => (tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).sk_symm j, ?_⟩
    intro s
    rcases j with ⟨i, m, p⟩ | ⟨kk, p⟩
    · have e1 : ∀ x, (tailFam (Prefix.run χ n N mask γ (ω x) o L (k + 1)).tail).term
          ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).e.symm
            (Sum.inl ⟨i, m, p⟩)) =
          Prefix.scale ((m.factorial : ℝ)⁻¹)
            ((Prefix.layer (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
              [(tailFam (Prefix.run χ n N mask γ (ω x) o L k).tail).term
                ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L k).tail).e.symm i)] m).getD p.val
              (dT false)) := fun x =>
        (ev_add_inl _ _ _).trans (ev_rotate _ _ i m p)
      have hl := lm_layer hgs (lm_single (ih i)) m
      have := (hl.get p.val p.2).2 s
      simp only [e1]
      exact measurable_const.mul this
    · have e1 : ∀ x, (tailFam (Prefix.run χ n N mask γ (ω x) o L (k + 1)).tail).term
          ((tailIso _ _ (run_relY χ n N mask γ (ω x) o L (k + 1)).tail).e.symm
            (Sum.inr ⟨kk, p⟩)) =
          ((Prefix.correction (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
              (((Prefix.run χ n N mask γ (ω x) o L k).regular.filter (Prefix.select (k + 1))).map
                Prefix.offPart)
              (((Prefix.run χ n N mask γ (ω x) o L k).diagonal ++
                ((Prefix.run χ n N mask γ (ω x) o L k).regular.filter (Prefix.select (k + 1))).map
                  Prefix.diagonalPart) ++
                (Prefix.run χ n N mask γ (ω x) o L k).regular.filter
                  (fun a => !Prefix.select (k + 1) a)) (kk + N)).getD p.val (dT false)) := fun x =>
        (ev_add_inr _ _ _).trans (ev_series _ _)
      have hl := lm_correction hgs hoff hord (kk + N)
      have := (hl.get p.val p.2).2 s
      simp only [e1]
      exact this

end RunSec

/-! ## The pending families -/

section Pending
variable {L : ℕ}

/-- The evaluators of the families of a list of origins: the roster origin and the term at each of
its family indices. -/
abbrev PE (L : ℕ) := Σ ro : ROrig L, ro.fam.idx → Prefix.Regular L

def OLev : {ps : List (POrig L)} → {rs : List (ROrig L)} → OL ps rs → List (PE L)
  | _, _, .nil => []
  | _, _, @OL.cons _ p r _ _ _ _ I tl => ⟨r, fun j => p.fam.term (I.e.symm j)⟩ :: OLev tl

/-- The term of the `p`-th evaluator at the family index `j` of the origin `ro`. -/
def lookup (xs : List (PE L)) (p : ℕ) (ro : ROrig L) (j : ro.fam.idx) : Prefix.Regular L :=
  match xs[p]? with
  | some ⟨ro', f⟩ => if h : ro' = ro then f (cast (by rw [h]) j) else dT false
  | none => dT false

theorem lookup_zero (r : ROrig L) (f : r.fam.idx → Prefix.Regular L) (t : List (PE L))
    (j : r.fam.idx) : lookup (⟨r, f⟩ :: t) 0 r j = f j := by
  simp [lookup]

theorem lookup_succ (a : PE L) (t : List (PE L)) (p : ℕ) (ro : ROrig L) (j : ro.fam.idx) :
    lookup (a :: t) (p + 1) ro j = lookup t p ro j := by
  simp [lookup]

theorem lookup_get : ∀ {ps : List (POrig L)} {rs : List (ROrig L)} (O : OL ps rs)
    (i : Fin ps.length) (j : (rs.get (Fin.cast O.length i)).fam.idx),
    (ps.get i).fam.term ((O.get i).e.symm j) =
      lookup (OLev O) i.val (rs.get (Fin.cast O.length i)) j
  | _, _, .nil, i, _ => i.elim0
  | _, _, @OL.cons _ p r ps' rs' _ _ I tl, ⟨0, _⟩, j =>
    (lookup_zero r (fun j => p.fam.term (I.e.symm j)) (OLev tl) j).symm
  | _, _, .cons _ _ _ tl, ⟨i + 1, hi⟩, j =>
    (lookup_get tl ⟨i, Nat.lt_of_succ_lt_succ hi⟩ j).trans (lookup_succ _ _ _ _ _).symm

theorem olev_append : ∀ {ps ps' : List (POrig L)} {rs rs' : List (ROrig L)} (O : OL ps rs)
    (O' : OL ps' rs'), OLev (O.append O') = OLev O ++ OLev O'
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ _ _ tl, O' => by
    simp only [OL.append, OLev, List.cons_append]
    rw [olev_append tl O']

/-- The evaluator of a rotated origin. -/
def rotE (gs : List (Prefix.Generator L)) (gs' : List (RT L)) (e : PE L) : PE L :=
  ⟨{ e.1 with fam := e.1.fam.rotate gs' }, fun j =>
    Prefix.scale ((j.2.1.factorial : ℝ)⁻¹) ((Prefix.layer gs [e.2 j.1] j.2.1).getD j.2.2.val (dT false))⟩

theorem olev_mapRot {gs : List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LSk gs gs') :
    ∀ {ps : List (POrig L)} {rs : List (ROrig L)} (O : OL ps rs),
      OLev (OL.mapRot hg O) = (OLev O).map (rotE gs gs')
  | _, _, .nil => rfl
  | _, _, @OL.cons _ p r _ _ _ _ I tl => by
    simp only [OL.mapRot, OLev, List.map_cons]
    rw [olev_mapRot hg tl]
    congr 1
    show (⟨_, _⟩ : PE L) = ⟨_, _⟩
    congr 1
    funext j
    obtain ⟨i, m, pp⟩ := j
    exact ev_rotate hg I i m pp

/-- The evaluator of the pair `(x, y)` of an origin map. -/
def entryOf (f : Prefix.Regular L → POrig L) (g : RT L → ROrig L)
    (hI : ∀ x y, skOf x = y.sk → FIso (f x).fam (g y).fam) (x : Prefix.Regular L) (y : RT L) :
    PE L :=
  if hxy : skOf x = y.sk then ⟨g y, fun j => (f x).fam.term ((hI x y hxy).e.symm j)⟩
  else ⟨g y, fun _ => dT false⟩

theorem olev_ofMap (f : Prefix.Regular L → POrig L) (g : RT L → ROrig L)
    (hb : ∀ x y, skOf x = y.sk → (f x).born = (g y).born)
    (hs : ∀ x y, skOf x = y.sk → skOf (f x).seed = (g y).seed.sk)
    (hI : ∀ x y, skOf x = y.sk → FIso (f x).fam (g y).fam) :
    ∀ (xs : List (Prefix.Regular L)) (ys : List (RT L)) (h : LSk xs ys),
      OLev (OL.ofMap f g hb hs hI xs ys h) = List.zipWith (entryOf f g hI) xs ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [OL.ofMap, OLev, List.zipWith_cons_cons]
    rw [olev_ofMap f g hb hs hI xs ys (lsk_cons.mp h).2]
    simp [entryOf, (lsk_cons.mp h).1]
  | [], _ :: _, h => absurd h.length (by simp)
  | _ :: _, [], h => absurd h.length (by simp)

end Pending

section PendM
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ} {ω : Ω → Disorder}

/-- **A family of evaluator lists with Borel values against a roster list of origins.** -/
inductive EL : (Ω → List (PE L)) → List (ROrig L) → Prop
  | nil {xs : Ω → List (PE L)} : (∀ x, xs x = []) → EL xs []
  | cons {xs : Ω → List (PE L)} {r : ROrig L} {rs : List (ROrig L)}
      (f : Ω → r.fam.idx → Prefix.Regular L) (t : Ω → List (PE L)) :
      (∀ x, xs x = ⟨r, f x⟩ :: t x) → (∀ j, RegM (fun x => f x j) (r.fam.term j)) → EL t rs →
      EL xs (r :: rs)

theorem EL.congr {xs xs' : Ω → List (PE L)} {rs : List (ROrig L)} (h : EL xs rs)
    (e : ∀ x, xs x = xs' x) : EL xs' rs := by
  obtain rfl : xs = xs' := funext e
  exact h

theorem el_append {xs xs' : Ω → List (PE L)} {rs rs' : List (ROrig L)} (h : EL xs rs)
    (h' : EL xs' rs') : EL (fun x => xs x ++ xs' x) (rs ++ rs') := by
  induction h with
  | nil e => exact h'.congr fun x => by simp [e x]
  | cons f t e hf _ ih => exact EL.cons f _ (fun x => by simp [e x]) hf ih

theorem el_rot {xs : Ω → List (PE L)} {rs : List (ROrig L)} (h : EL xs rs)
    {gs : Ω → List (Prefix.Generator L)} {gs' : List (RT L)} (hg : LM gs gs') :
    EL (fun x => (xs x).map (rotE (gs x) gs'))
      (rs.map fun r => { r with fam := r.fam.rotate gs' }) := by
  induction h with
  | nil e => exact EL.nil fun x => by simp [e x]
  | @cons xs0 r rs0 f t e hf _ ih =>
    refine EL.cons (r := { r with fam := r.fam.rotate gs' })
      (fun x j => Prefix.scale ((j.2.1.factorial : ℝ)⁻¹)
        ((Prefix.layer (gs x) [f x j.1] j.2.1).getD j.2.2.val (dT false)))
      (fun x => (t x).map (rotE (gs x) gs')) (fun x => ?_) (fun j => ?_) ih
    · rw [e x]; rfl
    · obtain ⟨i, m, pp⟩ := j
      have hl := lm_layer hg (lm_single (hf i)) m
      exact regM_scale (hl.get pp.val pp.2) _ rfl

theorem el_zipWith {xs : Ω → List (Prefix.Regular L)} {ys : List (RT L)} (h : LM xs ys)
    (E : Ω → Prefix.Regular L → RT L → PE L) (g : RT L → ROrig L)
    (hent : ∀ (f : Ω → Prefix.Regular L) (y : RT L), RegM f y →
      ∃ F : Ω → (g y).fam.idx → Prefix.Regular L, (∀ x, E x (f x) y = ⟨g y, F x⟩) ∧
        ∀ j, RegM (fun x => F x j) ((g y).fam.term j)) :
    EL (fun x => List.zipWith (E x) (xs x) ys) (ys.map g) := by
  induction h with
  | nil e => exact EL.nil fun x => by simp [e x]
  | cons hd t e hh _ ih =>
    obtain ⟨F, hF, hFr⟩ := hent hd _ hh
    exact EL.cons F (fun x => List.zipWith (E x) (t x) _) (fun x => by simp [e x, hF x]) hFr ih

theorem el_lookup {xs : Ω → List (PE L)} {rs : List (ROrig L)} (h : EL xs rs) :
    ∀ (p : ℕ) (hp : p < rs.length) (j : (rs[p]).fam.idx),
      RegM (fun x => lookup (xs x) p rs[p] j) (rs[p].fam.term j) := by
  induction h with
  | nil e => intro p hp; simp at hp
  | @cons xs0 r rs0 f t e hf _ ih =>
    intro p hp j
    cases p with
    | zero =>
      have e2 : (fun x => lookup (xs0 x) 0 r j) = fun x => f x j :=
        funext fun x => by rw [e x]; exact lookup_zero _ _ _ j
      exact e2 ▸ hf j
    | succ p =>
      have hp' : p < rs0.length := by simpa using hp
      have e2 : (fun x => lookup (xs0 x) (p + 1) (rs0[p]'hp') j) =
          fun x => lookup (t x) p (rs0[p]'hp') j :=
        funext fun x => by rw [e x]; exact lookup_succ _ _ _ _ _
      exact e2 ▸ ih p hp' j

theorem elM (h : SampleMeas ω) (χ : Birth.Stage.Cutoff) (n : Birth.Stage.Numerics) (N : ℕ)
    (mask : ℤ → Bool) (γ : ℝ) (o : ℤ) :
    ∀ k, EL (fun x => OLev (prunOLY χ n N mask γ (ω x) o L k)) (yPrun N mask o L k)
  | 0 => by
    have hl : LM (fun x => (Prefix.leaves γ (ω x) o L).filter fun a => !mask (o + a.visit.lo))
        ((rLeaves L).filter fun a => !mask (o + a.visit.lo)) :=
      lm_filter (lm_leaves h γ o L) (fun a y ha => by simp [(sk_eq_iff.mp ha).2.1])
    refine (el_zipWith hl (fun _ => entryOf (fun x => ⟨0, x, SFam.ofList [x]⟩)
      (fun y => ⟨0, y, RFam.ofList [y]⟩) (fun _ _ h => FIso.ofList (lsk_single h)))
      (fun y => ⟨0, y, RFam.ofList [y]⟩) ?_).congr fun x => ?_
    · intro f y hf
      refine ⟨fun x _ => f x, fun x => ?_, fun j => ?_⟩
      · simp only [entryOf, hf.1 x, ↓reduceDIte]
        congr 1
        funext j
        obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact ev_ofList _ _
      · obtain ⟨jv, hjv⟩ := j
        have : jv = 0 := by simpa using hjv
        subst this
        exact hf
    · exact (olev_ofMap _ _ _ _ _ _ _ _).symm
  | k + 1 => by
    have ih := elM h χ n N mask γ o k
    have hr := runM_run h χ n N mask γ o (L := L) k
    obtain ⟨hgs, hoff, -⟩ := adv_data h χ n o N (k + 1) hr
    refine (el_append (el_rot ih hgs) (el_zipWith hoff (fun x => entryOf
      (fun a => ⟨k + 1, Prefix.residual χ n (ω x) o a, SFam.integral
        (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
        (Prefix.residual χ n (ω x) o a)⟩)
      (fun y => ⟨k + 1, y, RFam.integral (yGens (k + 1) (yRun N mask o L k)) y⟩)
      (fun a y hay => FIso.integral (x := Prefix.residual χ n (ω x) o a) (hgs.lsk x) hay))
      (fun y => ⟨k + 1, y, RFam.integral (yGens (k + 1) (yRun N mask o L k)) y⟩) ?_)).congr
      fun x => ?_
    · intro f y hf
      refine ⟨fun x j => (SFam.integral
        (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
        (Prefix.residual χ n (ω x) o (f x))).term ((FIso.integral (x := Prefix.residual χ n (ω x) o (f x)) (hgs.lsk x) (hf.1 x)).e.symm j),
        fun x => ?_, fun j => ?_⟩
      · simp only [entryOf, hf.1 x, ↓reduceDIte]
      · obtain ⟨m, pp⟩ := j
        have hl := lm_layer hgs (lm_single (regM_residual h χ n o hf)) m
        have e2 : (fun x => (SFam.integral
            (Prefix.generators χ n (ω x) o (k + 1) (Prefix.run χ n N mask γ (ω x) o L k))
            (Prefix.residual χ n (ω x) o (f x))).term
              ((FIso.integral (x := Prefix.residual χ n (ω x) o (f x)) (hgs.lsk x) (hf.1 x)).e.symm ⟨m, pp⟩)) =
            fun x => Prefix.scale (((m + 1).factorial : ℝ)⁻¹)
              ((Prefix.layer (Prefix.generators χ n (ω x) o (k + 1)
                (Prefix.run χ n N mask γ (ω x) o L k)) [Prefix.residual χ n (ω x) o (f x)] m).getD
                pp.val (dT false)) := funext fun x => ev_integral _ _ m pp
        rw [e2]
        exact regM_scale (hl.get pp.val pp.2) _ rfl
    · show _ = OLev (OL.append _ _)
      rw [olev_append]
      congr 1
      · exact (olev_mapRot _ _).symm
      · exact (olev_ofMap _ _ _ _ _ _ _ _).symm

end PendM

/-! ## Countability -/

theorem cnt_tail {L : ℕ} : ∀ t : RTail L, Countable (rTailFam t).idx
  | .zero => by unfold rTailFam RFam.empty; infer_instance
  | .series w => by
    unfold rTailFam RFam.series; infer_instance
  | .rotate gs t => by
    have := cnt_tail t
    show Countable (Σ i : (rTailFam t).idx, Σ m : ℕ, Fin (rLayer gs [(rTailFam t).term i] m).length)
    infer_instance
  | .add a b => by
    have := cnt_tail a
    have := cnt_tail b
    show Countable ((rTailFam a).idx ⊕ (rTailFam b).idx)
    infer_instance

def FamCnt {L : ℕ} (os : List (ROrig L)) : Prop := ∀ r ∈ os, Countable r.fam.idx

theorem famCnt_yPrun {L : ℕ} (N : ℕ) (mask : ℤ → Bool) (o : ℤ) :
    ∀ k, FamCnt (yPrun N mask o L k)
  | 0 => by
    intro r hr
    simp only [yPrun, rPinit, List.mem_map] at hr
    obtain ⟨x, -, rfl⟩ := hr
    show Countable (Fin _)
    infer_instance
  | k + 1 => by
    intro r hr
    simp only [yPrun, yPstep, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨p, hp, rfl⟩ | ⟨x, -, rfl⟩
    · have := famCnt_yPrun N mask o k p hp
      show Countable (Σ i : p.fam.idx, Σ m : ℕ, Fin (rLayer _ [p.fam.term i] m).length)
      infer_instance
    · show Countable (Σ m : ℕ, Fin (rLayer _ [x] m).length)
      infer_instance

theorem cntO (P : PX.Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) :
    Countable (OrdIdxY (sOutYm P μ o L)) := by
  have : Countable (ordFamR (sOutYm P μ o L)).idx := by
    have := cnt_tail (sOutYm P μ o L).tail
    show Countable (Fin _ ⊕ (rTailFam _).idx)
    infer_instance
  unfold OrdIdxY OrdIdxR
  infer_instance

theorem cntP (P : PX.Params) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) :
    Countable (PendIdxY (sOrigsYm P μ o L)) := by
  have h := famCnt_yPrun (K P) μ o (L := L) (K P)
  have : ∀ r : Fin (sOrigsYm P μ o L).length, Countable ((sOrigsYm P μ o L).get r).fam.idx :=
    fun r => h _ (List.get_mem _ _)
  unfold PendIdxY PendIdxR
  infer_instance

section Meas
variable {Ω : Type} [MeasurableSpace Ω] (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
  (ω : Ω → Disorder) (o : ℤ) (L : ℕ)

theorem posM (h : SampleMeas ω) (i : PosIdxR (sOutYm P μ o L)) :
    EMeas fun x => (posTermYm P n μ (ω x) o L i).value := by
  have hr := runM_run h P.χ n (K P) μ P.γ o (L := L) (K P)
  have hg := hr.diag.get i.1.val (by simp [sOutYm, yOut])
  have e : (fun x => (posTermYm P n μ (ω x) o L i).value) =
      fun x => (((Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).diagonal).getD i.1.val
        (dT false)).value := funext fun x => by
    exact congrArg Prefix.Term.value (getD_eq (Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).diagonal _)
  rw [e]
  exact emeas_value hg

theorem ordM (h : SampleMeas ω) (i : OrdIdxR (sOutYm P μ o L)) :
    EMeas fun x => (ordTermYm P n μ (ω x) o L i).value := by
  have hr := runM_run h P.χ n (K P) μ P.γ o (L := L) (K P)
  obtain ⟨j, hj⟩ := i
  rcases j with p | j
  · have hg := hr.reg.get p.val (by simpa [sOutYm, yOut] using p.2)
    have e : (fun x => (ordTermYm P n μ (ω x) o L ⟨Sum.inl p, hj⟩).value) =
        fun x => (((Prefix.run P.χ n (K P) μ P.γ (ω x) o L (K P)).regular).getD p.val
          (dT false)).value := funext fun x => by
      exact congrArg Prefix.Term.value ((ev_add_inl _ _ p).trans (ev_ofList _ p))
    rw [e]
    exact emeas_value hg
  · have hg := tailM h P.χ n (K P) μ P.γ o (K P) j
    exact emeas_value (f := fun x => (ordTermYm P n μ (ω x) o L ⟨Sum.inr j, hj⟩))
      (y := (rTailFam (yRun (K P) μ o L (K P)).tail).term j) hg

theorem pendM (h : SampleMeas ω) (q : PendIdxR (sOrigsYm P μ o L)) :
    EMeas fun x => (pendTermYm P n μ (ω x) o L q).value := by
  obtain ⟨r, j, hj⟩ := q
  have hl := el_lookup (elM h P.χ n (K P) μ P.γ o (L := L) (K P)) r.val r.2 j
  have e : (fun x => (pendTermYm P n μ (ω x) o L ⟨r, j, hj⟩).value) =
      fun x => (lookup (OLev (prunOLY P.χ n (K P) μ P.γ (ω x) o L (K P))) r.val
        ((sOrigsYm P μ o L).get r) j).value :=
    funext fun x => congrArg Prefix.Term.value
      (lookup_get (prunOLY P.χ n (K P) μ P.γ (ω x) o L (K P)) (origIdxYm P n μ (ω x) o L r) j)
  rw [e]
  exact emeas_value hl

theorem UM (h : SampleMeas ω) :
    EMeas fun x => ((outYm P n μ (ω x) o L).U : Op L) :=
  (runM_run h P.χ n (K P) μ P.γ o (L := L) (K P)).U

theorem bareM (ω : Ω → Disorder) (o : ℤ) (L : ℕ) (h : SampleMeas ω) (b : Fin L ⊕ Fin (L + 1)) :
    EMeas fun x => bareTerm (ω x) o b := by
  intro s t
  rcases b with i | k
  · simp only [bareTerm, Matrix.diagonal_apply]
    split_ifs
    · exact (Complex.measurable_ofReal.comp ((h.field _).mul_const _))
    · exact measurable_const
  · simp only [bareTerm, Matrix.diagonal_apply]
    split_ifs
    · exact (Complex.measurable_ofReal.comp (((h.bond _).mul_const _).mul_const _))
    · exact measurable_const

def presStart (h : SampleMeas ω) (plus : Config L) (x₀ : Ω) :
    QPMR.Pres (Set.univ : Set Ω) fun x => fstartY P n μ (ω x) o L plus where
  Y₀ := fstartY P n μ (ω x₀) o L plus
  cO := cntO P μ o L
  cP := cntP P μ o L
  e x := isoStart P n μ (ω x₀) (ω x) o L plus
  atom j := by
    have key : EMeas fun x => atomOpYm P n μ (ω x) o L j := by
      rcases j with b | i
      · exact bareM ω o L h b
      · exact posM P n μ ω o L h i.1
    exact fun a b => (key a b).comp measurable_subtype_coe
  rho j := measurable_const (a := QPMR.kρ (kindY (sOutYm P μ o L) j))
  ord i := fun a b => ((ordM P n μ ω o L h i.1 a b).comp measurable_subtype_coe)
  pend q := fun a b => ((pendM P n μ ω o L h q.1 a b).comp measurable_subtype_coe)
  gate c := fun a b => measurable_const
  U := fun a b => ((UM P n μ ω o L h a b).comp measurable_subtype_coe)

end Meas

theorem startStYm_rq (P : PX.Params) (q : (L : ℕ) → (Pt : PX.Partition L) → Finset (Fin Pt.n) → ℕ → ℝ)
    (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) :
    startStYm P n μ ω o L plus = startStYm { P with rq := q } n μ ω o L plus := by
  refine I1OpStep.state_ext rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl ?_ ?_ ?_ rfl rfl
  · exact heq_of_eq (funext fun j => by cases j <;> rfl)
  · exact HEq.rfl
  · exact HEq.rfl

theorem fstartY_rq (P : PX.Params) (q : (L : ℕ) → (Pt : PX.Partition L) → Finset (Fin Pt.n) → ℕ → ℝ)
    (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L) :
    fstartY P n μ ω o L plus = fstartY { P with rq := q } n μ ω o L plus :=
  I1OpStep.gstate_ext (startStYm_rq P q n μ ω o L plus) rfl HEq.rfl

/-- **START.** The canonical formal start at the local sample and the local mask is piecewise
presented (one piece: the index types of the start do not read the sample). -/
theorem start (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : QPT1Price.RowKey) :
    QPMR.StartStmt F γ L e r := by
  intro _hT
  have h : SampleMeas (fun x : QPT1Price.coords e → ℝ => QPRLT1.ofBox e x) :=
    ⟨QPMeasRun.measurable_ofBox_field e, QPMeasRun.measurable_ofBox_transverse e,
      QPMeasRun.measurable_ofBox_bond e⟩
  refine QPMR.Piecewise.of MeasurableSet.univ ⟨?_⟩
  exact (presStart (F.P γ) (F.n γ) (QPRLT1.maskL e r) (fun x : QPT1Price.coords e → ℝ => QPRLT1.ofBox e x) 0 L h
    (F.plus L) 0).congr (fun x => by
      rw [fstartY_rq (F.Pr γ (QPRLT1.ofBox e x)) (F.P γ).rq,
        QPMR.rqVar_Pr F γ (fun y : QPT1Price.coords e → ℝ => QPRLT1.ofBox e y) x])

end QPMRStart
