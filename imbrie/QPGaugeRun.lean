import imbrie.QPGaugeAlg

/-! # GAUGE · run level (`QP_GAUGE_log.md` §5 item 6)

* `cjOps p Y`: the state `Y` with every operator (atoms, ordinary and pending records) conjugated
  by the diagonal phase `p`; `physG Y`: `Y` with the write-only gates and frame `U` forgotten;
  **`GaugeEq p Y Y'`** `:= physG Y' = physG (cjOps p Y)` (a plain equality: the index types of `Y'`
  are those of `Y`).
* Proved one-step facts: `birthOp_gauge` (the birth matrix is phase-conjugate),
  `ruleGate_gauge` (the rule's gate has the same value: eigenvalues of slices are invariant),
  `guardIv_gauge`, `regG_gauge` (the register step is the same, given equal seeds), and
  `seedList_gauge`.
* `Invariant` (gauge-invariant readouts), `Factorised` and `GaugeRel` (cell-factorised phases). -/

noncomputable section
open scoped Classical

namespace QPGauge

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

variable {L : ℕ}

/-! ## The relation -/

/-- Apply a map to every operator of a state (atoms, ordinary and pending records). -/
def mapOps (m : Op L → Op L) (Y : GState L) : GState L where
  st :=
    { Y.st with
      atom := fun j => { Y.st.atom j with op := m (Y.st.atom j).op }
      ord := ⟨Y.st.ord.idx, fun i => { Y.st.ord.entry i with op := m (Y.st.ord.entry i).op }⟩
      pend := ⟨Y.st.pend.idx, fun q => { Y.st.pend.entry q with op := m (Y.st.pend.entry q).op }⟩ }
  geo := Y.geo
  orig := Y.orig

theorem mapOps_id (Y : GState L) : mapOps id Y = Y := rfl

/-- Conjugate every operator of a state by the phase `p`. -/
def cjOps (p : Phase (Config L)) (Y : GState L) : GState L := mapOps (cj p.U) Y

/-- Forget the write-only parts (gates and the weak frame). -/
def physG (Y : GState L) : GState L where
  st := { Y.st with gate := fun _ => 1, U := 1 }
  geo := Y.geo
  orig := Y.orig

/-- **Gauge relation**: `Y'` is `Y` with its operators phase-conjugated by `p`, up to gates and
`U`. -/
def GaugeEq (p : Phase (Config L)) (Y Y' : GState L) : Prop := physG Y' = physG (cjOps p Y)

/-- The trivial phase. -/
def Phase.one : Phase (Config L) := ⟨fun _ => 1, fun _ => by simp⟩

theorem Phase.one_U : (Phase.one : Phase (Config L)).U = 1 := by
  apply Subtype.ext; show diagonal _ = 1; rfl

theorem cjOps_one (Y : GState L) : physG (cjOps Phase.one Y) = physG Y := by
  have h1 : cj (Phase.one : Phase (Config L)).U = id := by
    funext A; rw [Phase.one_U]; simp [cj]
  unfold cjOps; rw [h1, mapOps_id]

theorem gaugeEq_refl (Y : GState L) : GaugeEq Phase.one Y Y := (cjOps_one Y).symm

/-! ## Linear-equivalence form of `cj` (for `tsum`) -/

/-- `cj p.U` as a continuous linear equivalence of `Op L`. -/
def cjL (p : Phase (Config L)) : Op L ≃L[ℂ] Op L :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := cj p.U
      invFun := cj p.inv.U
      map_add' := cj_add _
      map_smul' := fun c A => cj_smul _ c A
      left_inv := fun A => by
        show cj p.inv.U (cj p.U A) = A
        rw [show p.inv.U = star p.U from Subtype.ext (Phase.inv_U p)]; exact cj_star_cj _ _
      right_inv := fun A => by
        show cj p.U (cj p.inv.U A) = A
        have h := cj_star_cj (star p.U) A
        rw [star_star] at h
        rwa [show p.inv.U = star p.U from Subtype.ext (Phase.inv_U p)] }

theorem cjL_apply (p : Phase (Config L)) (A : Op L) : cjL p A = cj p.U A := rfl

theorem cj_tsum {ι : Type*} (p : Phase (Config L)) (f : ι → Op L) :
    ∑' i, cj p.U (f i) = cj p.U (∑' i, f i) := by
  simp only [← cjL_apply]
  exact (ContinuousLinearEquiv.map_tsum (cjL p) (f := f)).symm

/-! ## The birth matrix, the gate, the guard, the register -/

theorem birthOp_physG (P : Params) (Z : GState L) (C B : PP.Iv) :
    birthOp P (physG Z) C B = birthOp P Z C B := by
  unfold birthOp AsgAtom AsgPend; dsimp only [physG]; rfl

theorem birthOp_cjOps (P : Params) (p : Phase (Config L)) (Z : GState L) (C B : PP.Iv) :
    birthOp P (cjOps p Z) C B = cj p.U (birthOp P Z C B) := by
  unfold birthOp
  rw [cj_add, cj_sum, ← cj_tsum]
  have h2 : ∀ q : Z.st.pend.idx,
      (if AsgPend P Z C q then cj p.U (Z.st.pend.entry q).op else 0) =
        cj p.U (if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) := by
    intro q; split_ifs <;> simp [cj_zero]
  exact congrArg₂ (· + ·) rfl (tsum_congr h2)

/-- **The birth matrix of a gauge-related state is phase-conjugate.** -/
theorem birthOp_gauge (P : Params) {p : Phase (Config L)} {Z Z' : GState L} (h : GaugeEq p Z Z')
    (C B : PP.Iv) : birthOp P Z' C B = cj p.U (birthOp P Z C B) := by
  rw [← birthOp_physG, h, birthOp_physG, birthOp_cjOps]

theorem asgSites_gauge {p : Phase (Config L)} {Z Z' : GState L} (h : GaugeEq p Z Z') (B : PP.Iv) :
    asgSites Z' B = asgSites Z B := by
  have e1 : asgSites Z' B = asgSites (physG Z') B := by
    unfold asgSites AsgAtom; dsimp only [physG]; rfl
  have e2 : asgSites (physG (cjOps p Z)) B = asgSites Z B := by
    unfold asgSites AsgAtom; dsimp only [physG, cjOps, mapOps]; rfl
  rw [e1, h, e2]

theorem guardIv_gauge {p : Phase (Config L)} {Z Z' : GState L} (h : GaugeEq p Z Z') (R : PP.Reg)
    (B : PP.Iv) : guardIv Z' R B = guardIv Z R B := by
  unfold guardIv; rw [asgSites_gauge h]

theorem k_gauge {p : Phase (Config L)} {Z Z' : GState L} (h : GaugeEq p Z Z') : Z'.st.k = Z.st.k := by
  have := congrArg (fun Y => Y.st.k) h; exact this

/-- Hermitian with a property of the eigenvalues, transported along a phase conjugation. -/
theorem herm_eig_cj {n : Type*} [Fintype n] [DecidableEq n] (r : Phase n) (S : Matrix n n ℂ)
    (Pr : (n → ℝ) → Prop) :
    (∃ h : (cj r.U S).IsHermitian, Pr h.eigenvalues) ↔ ∃ h : S.IsHermitian, Pr h.eigenvalues := by
  constructor
  · rintro ⟨h, hp⟩
    have hS : S.IsHermitian := by
      have := cj_isHermitian (star r.U) h; rwa [cj_star_cj] at this
    have e := eigenvalues_cj hS r.U h
    exact ⟨hS, e ▸ hp⟩
  · rintro ⟨hS, hp⟩
    have h := cj_isHermitian r.U hS
    have e := eigenvalues_cj hS r.U h
    exact ⟨h, e ▸ hp⟩

/-- **The rule's gate has the same value on gauge-related states.** -/
theorem ruleGate_gauge (bp : BoxPar) (P : Params) (ω : Disorder) (o : ℤ) {p : Phase (Config L)}
    {Z Z' : GState L} (h : GaugeEq p Z Z') (R : PP.Reg) (C B : PP.Iv) :
    ruleGate bp P ω o Z' R C B = ruleGate bp P ω o Z R C B := by
  have hbox : boxB bp P o Z' R B = boxB bp P o Z R B := by
    unfold boxB; rw [guardIv_gauge h, k_gauge h]
  have hh : hardB bp P ω o Z' R B = hardB bp P ω o Z R B := by
    unfold hardB; rw [hbox]
  have ht : thrB bp P ω o Z' R B = thrB bp P ω o Z R B := by
    unfold thrB; rw [hbox, k_gauge h]
  unfold ruleGate gapGate
  rw [hh, ht, birthOp_gauge P h]
  congr 2
  apply propext
  apply forall_congr'; intro e
  rw [slice_cj]
  exact herm_eig_cj _ _ (fun ev => ∀ x y, x ≠ y → thrB bp P ω o Z R B ≤ |ev x - ev y|)

/-- A gate whose value depends only on the gauge class. -/
def GateInv (gate : GateRule L) : Prop :=
  ∀ (p : Phase (Config L)) (Z Z' : GState L), GaugeEq p Z Z' → ∀ R C B, gate Z' R C B = gate Z R C B

theorem ruleGate_inv (bp : BoxPar) (P : Params) (ω : Disorder) (o : ℤ) :
    GateInv (L := L) (ruleGate bp P ω o) :=
  fun _ _ _ h R C B => ruleGate_gauge bp P ω o h R C B

/-- **The register step is the same** on gauge-related runs, given equal seeds. -/
theorem regG_gauge (P : Params) (par : PP.RegParams) {gate : GateRule L} (hg : GateInv gate)
    (pass : Pass L) {p : Phase (Config L)} {Y Y' : GState L} (R : PP.Reg)
    (hk : Y'.st.k = Y.st.k) (hs : seedList P Y' R = seedList P Y R)
    (hp : GaugeEq p (pass Y) (pass Y')) :
    regLogG P par gate pass Y' R = regLogG P par gate pass Y R := by
  unfold regLogG oracleG
  have hG : guardIv (pass Y') R = guardIv (pass Y) R := funext fun B => guardIv_gauge hp R B
  have hT : gate (pass Y') R = gate (pass Y) R := funext fun C => funext fun B => hg p _ _ hp R C B
  rw [hk, hs, hG, hT]

/-! ## Invariant readouts -/

/-- A readout of a state that sees only the gauge class. -/
def Invariant {β : Type*} (f : GState L → β) : Prop :=
  (∀ Y, f (physG Y) = f Y) ∧ ∀ p Y, f (cjOps p Y) = f Y

theorem Invariant.eq {β : Type*} {f : GState L → β} (hf : Invariant f) {p : Phase (Config L)}
    {Y Y' : GState L} (h : GaugeEq p Y Y') : f Y' = f Y := by
  rw [← hf.1 Y', h, hf.1, hf.2]

/-! ## Cell-factorised phases (finding F3) -/

/-- **A cell-factorised phase** for the partition `Q`: a product over cells of phases each of which
reads only the labels of its cell. -/
def Factorised (Q : Partition L) (p : Phase (Config L)) : Prop :=
  ∃ f : Fin Q.n → Config L → ℂ, (∀ c x y, (∀ i ∈ Q.cell c, x i = y i) → f c x = f c y) ∧
    (∀ c x, ‖f c x‖ = 1) ∧ ∀ x, p.φ x = ∏ c, f c x

theorem factorised_one (Q : Partition L) : Factorised Q (Phase.one : Phase (Config L)) :=
  ⟨fun _ _ => 1, fun _ _ _ _ => rfl, fun _ _ => by simp, fun _ => by simp [Phase.one]⟩

/-- The run-level relation: gauge-related by a phase factorised along the current partition. -/
def GaugeRel (p : Phase (Config L)) (Y Y' : GState L) : Prop :=
  GaugeEq p Y Y' ∧ Factorised Y.st.part p

theorem seedList_physG (P : Params) (Y : GState L) (R : PP.Reg) :
    seedList P (physG Y) R = seedList P Y R := by
  have hD : (physG Y).st.D = Y.st.D := by unfold State.D; rfl
  have hA : ∀ (i : (physG Y).st.ord.idx) (t : ShellIx (physG Y).st.aIdx),
      Weak.A P (physG Y).st i t = Weak.A P Y.st i t := fun i t => by
    have hfr : Weak.frame (physG Y).st i = Weak.frame Y.st i := by
      unfold Weak.frame State.pvFrame; dsimp only [physG]
    have hfd : Weak.fd P (physG Y).st i = Weak.fd P Y.st i := by
      unfold Weak.fd Weak.win; dsimp only [physG]
    have hgo : Weak.goff (physG Y).st i = Weak.goff Y.st i := by
      unfold Weak.goff Weak.gd; dsimp only [physG]
    unfold Weak.A; rw [hfr, hfd, hgo]; rfl
  have hR : ∀ i : (physG Y).st.ord.idx, Weak.R P (physG Y).st i = Weak.R P Y.st i := fun i => by
    have hcr : Weak.Crowded P (physG Y).st i ↔ Weak.Crowded P Y.st i := by
      unfold Weak.Crowded; dsimp only [physG]; rfl
    have hres : Weak.reset P (physG Y).st i = Weak.reset P Y.st i := by
      unfold Weak.reset; simp only [hcr]; dsimp only [physG]
    have htg : ∀ t, Weak.tGrade P (physG Y).st i t = Weak.tGrade P Y.st i t := fun t => by
      unfold Weak.tGrade; rw [hres]; dsimp only [physG]
    have htw : ∀ t, Weak.tWeight P (physG Y).st i t = Weak.tWeight P Y.st i t := fun t => by
      unfold Weak.tWeight; rw [hres]; dsimp only [physG]
    have hsh : Weak.shells (physG Y).st i = Weak.shells Y.st i := by
      unfold Weak.shells Weak.conn Weak.frame State.pvFrame State.posSet; dsimp only [physG]; rfl
    have haccP : ∀ t, Weak.Accepted P (physG Y).st i t ↔ Weak.Accepted P Y.st i t := fun t => by
      unfold Weak.Accepted Weak.tBook; rw [htg]; dsimp only [physG]; rfl
    have hacc : Weak.acc P (physG Y).st i = Weak.acc P Y.st i := by
      unfold Weak.acc; simp only [hsh, haccP]; rfl
    have hlong : Weak.IsLong P (physG Y).st i ↔ Weak.IsLong P Y.st i := by
      have hlp : Weak.IsLongPhys P (physG Y).st i ↔ Weak.IsLongPhys P Y.st i := by
        unfold Weak.IsLongPhys; dsimp only [physG]; rfl
      have hadm : Weak.Admitted P (physG Y).st i ↔ Weak.Admitted P Y.st i := by
        unfold Weak.Admitted Weak.tS; simp only [hsh, haccP, hA, htw, htg]; exact Iff.rfl
      unfold Weak.IsLong; rw [hlp, hcr, hadm]
    have hag : Weak.Aghat P (physG Y).st i = Weak.Aghat P Y.st i := by
      unfold Weak.Aghat Weak.Ahat Weak.cap Weak.tM
      simp only [hacc, hcr, hA, htw, htg]; rfl
    have hgo : Weak.goff (physG Y).st i = Weak.goff Y.st i := by
      unfold Weak.goff Weak.gd; dsimp only [physG]
    unfold Weak.R; simp only [hlong, hgo, hag, hD]; dsimp only [physG]
  have hsel : Weak.sel P (physG Y).st = Weak.sel P Y.st := by
    unfold Weak.sel Weak.selSet; dsimp only [physG]; rfl
  have hbase : ∀ i, Weak.base (physG Y).st i = Weak.base Y.st i := fun i => by
    unfold Weak.base Weak.layer; dsimp only [physG]; rfl
  unfold seedList
  rw [hsel]
  refine congrArg (fun f => List.map f (Weak.sel P Y.st).toList) (funext fun i => ?_)
  unfold seedOf
  rw [hbase, hR]
  dsimp only [physG]

/-- **Seeds are invariant**, given that the residual `R_g` (W8) is covariant. -/
theorem seedList_gauge (P : Params) {p : Phase (Config L)} {Y Y' : GState L} (h : GaugeEq p Y Y')
    (hR : ∀ i, Weak.R P (cjOps p Y).st i = cj p.U (Weak.R P Y.st i)) (R : PP.Reg) :
    seedList P Y' R = seedList P Y R := by
  rw [← seedList_physG, h, seedList_physG]
  have hsel : Weak.sel P (cjOps p Y).st = Weak.sel P Y.st := by
    unfold Weak.sel Weak.selSet; dsimp only [cjOps, mapOps]; rfl
  have hbase : ∀ i, Weak.base (cjOps p Y).st i = Weak.base Y.st i := fun i => by
    unfold Weak.base Weak.layer; dsimp only [cjOps, mapOps]; rfl
  unfold seedList
  rw [hsel]
  refine congrArg (fun f => List.map f (Weak.sel P Y.st).toList) (funext fun i => ?_)
  unfold seedOf
  simp only [hbase, hR, ne_eq, cj_eq_zero_iff]
  dsimp only [cjOps, mapOps]

end QPGauge
