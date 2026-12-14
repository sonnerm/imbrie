import imbrie.QPGaugeRun
import imbrie.QPCIScAsm
import imbrie.ADReferenceAssign

/-! # GAUGE · the strong step (`QPGaugeRun.GaugeRunHyp.strong`, `QP_GAUGE_log.md` §3 F3, §8)

* `dataL P D Z lg`: the rule's strong step on the intermediate state `Z` with the register log
  `lg` given (a copy of `RP.ruleDataG` with `regLogG` abstracted); `ruleDataG_eq` (by `rfl`).
* `tall_gauge`: cell rotations `T'_{c'} = r_{c'} T_{c'} Φ*` (each `r_{c'}` a phase), all
  supported on their cells, and a phase `Φ` factorised along a refinement of the partition give
  `T'all = Ψ Tall Φ*` with `Ψ` a phase factorised along the partition (F3).
* `strong_core`: on the same log, gated data for `D` on `Z` and for `D'` on `cjOps p Z` give
  gauge-related outputs.
* **`strong_of`**: the field `strong` of `GaugeRunHyp`, under `Canon D`, `Canon D'`, `τ₀ > 0`,
  `ε > 0`, covariance of the residual (`resid`), diagonal atoms of the `D`-side intermediate
  state, and `IsGated` of both rule data (the branch of `safeDataZ`; along both actual runs this
  is `RP.runW_inv`, for every `Diag`). The run-level sibling `run_gauge'` is not written
  (`QP_GAUGE_log.md` §8). -/

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPGauge

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

variable {L : ℕ}

/-! ## §1 The rule's strong step with the register log abstracted -/

section DataL
variable (P : Params) (D : Diag L) (Z : GState L) (lg : PP.Reg × List PP.Event)

abbrev TIdxL (L : ℕ) (lg : PP.Reg × List PP.Event) :={τ : Fin (births lg.2).length // (clip L ((births lg.2).get τ).2.1).Nonempty}

variable {lg}

def bCL (τ : TIdxL L lg) : PP.Iv := ((births lg.2).get τ.1).1
def bBL (τ : TIdxL L lg) : PP.Iv := ((births lg.2).get τ.1).2.1

variable (lg)

def partL (L : ℕ) (lg : PP.Reg × List PP.Event) : Partition L := partOf L lg.1.cells

def tCellL (L : ℕ) (lg : PP.Reg × List PP.Event) (τ : TIdxL L lg) : Fin (partL L lg).n := (partL L lg).cellOf ((clip L (bBL τ)).min' τ.2)

def rotL (C B : PP.Iv) : unitaryGroup (Config L) ℂ :=
  BHFibers.controlled (clip L B) fun e =>
    D.U (clip L B) (BHFibers.slice (clip L B) (birthOp P Z C B) e)

def strongL : StrongData Z.inter where
  part := partL L lg
  isPart := flagOf L lg.1.cells (partL L lg)
  T := fun c' =>
    if h : ∃ τ : TIdxL L lg, tCellL L lg τ = c' then
      rotL P D Z (bCL (Classical.choose h)) (bBL (Classical.choose h))
    else 1
  plus := Z.st.plus
  tIdx := TIdxL L lg
  tFin := inferInstance
  tCell := tCellL L lg
  tCore := fun τ => clip L (bBL τ)
  asgA := fun j =>
    if h : ∃ τ : TIdxL L lg, AsgAtom Z (bBL τ) j then some (Classical.choose h) else none
  asgQ := fun q =>
    if h : ∃ τ : TIdxL L lg, AsgPend P Z (bCL τ) q then some (Classical.choose h) else none

def retL (o : Z.geo.oIdx) : Bool :=
  decide (Z.geo.live o = true ∧ ∃ τ : TIdxL L lg, (Z.geo.origin o).I ⊆ clip L (bCL τ))

def dataL : GData Z :=
  { strongL P D Z lg with
    rel := fun q => decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && retL Z lg (Z.orig q)
    ret := retL Z lg
    geo' := geoView Z.geo (retL Z lg) lg.1
    omap := id }

theorem ruleDataG_eq (par : PP.RegParams) (gate : GateRule L) (pass : Pass L) (Y : GState L)
    (R : PP.Reg) :
    ruleDataG P par D gate pass Y R = dataL P D (pass Y) (regLogG P par gate pass Y R) := rfl

/-- `dataL`'s output, up to gates and `U`, is the same on `physG Z`. -/
theorem out_physG : physG (dataL P D (physG Z) lg).out = physG (dataL P D Z lg).out := by
  unfold physG
  congr 1
  dsimp only
  congr 1
  · funext x; cases x <;> rfl
  · show Ledger.mk _ _ = Ledger.mk _ _
    congr 1
    funext x; cases x <;> rfl

end DataL

/-! ## §2 Assembly: the output under a gauge of the total rotation -/

section Assembly
variable (P : Params) (D D' : Diag L) (Z : GState L) (lg : PP.Reg × List PP.Event)
  (p : Phase (Config L))

theorem atab_cjOps (τ : TIdxL L lg) :
    (dataL P D' (cjOps p Z) lg).Atab τ = cj p.U ((dataL P D Z lg).Atab τ) := by
  unfold StrongData.Atab
  rw [cj_add, cj_sum, ← cj_tsum]
  congr 1
  refine tsum_congr fun q => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rw [cj_zero]

theorem rho_cjOps (τ : TIdxL L lg) :
    (dataL P D' (cjOps p Z) lg).rho τ = (dataL P D Z lg).rho τ := by
  have ha : ∀ j, Atom.raw ((cjOps p Z).st.atom j) = (Z.st.atom j).raw := fun j => by
    show Atom.raw { Z.st.atom j with op := cj p.U (Z.st.atom j).op } = (Z.st.atom j).raw
    unfold Atom.raw
    split <;> simp_all [norm_cj]
  have hq : ∀ q, ‖((cjOps p Z).st.pend.entry q).op‖ = ‖(Z.st.pend.entry q).op‖ := fun q =>
    norm_cj _ _
  unfold StrongData.rho
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ha j) (tsum_congr fun q => ?_)
  split_ifs with h1 h2 h2
  · exact hq q
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem out_gauge (q : Phase (Config L))
    (hT : ((dataL P D' (cjOps p Z) lg).Tall : Op L) =
      q.U.val * ((dataL P D Z lg).Tall : Op L) * star p.U.val)
    (hd : ∀ j, (Z.st.atom j).op.IsDiag) (hF : ∀ τ, ((dataL P D Z lg).Ftab τ).IsDiag) :
    GaugeEq q (dataL P D Z lg).out (dataL P D' (cjOps p Z) lg).out := by
  have hFt : ∀ τ : TIdxL L lg, (dataL P D' (cjOps p Z) lg).Ftab τ = (dataL P D Z lg).Ftab τ :=
    fun τ => ftab_gauge (dataL P D Z lg).toStrongData (dataL P D' (cjOps p Z) lg).toStrongData
      τ τ hT (atab_cjOps P D D' Z lg p τ) (hF τ)
  have hc : ∀ A : Op L, ((dataL P D' (cjOps p Z) lg).Tall : Op L) * cj p.U A *
      star ((dataL P D' (cjOps p Z) lg).Tall : Op L) =
      cj q.U (((dataL P D Z lg).Tall : Op L) * A * star ((dataL P D Z lg).Tall : Op L)) :=
    fun A => conj_gauge hT A
  unfold GaugeEq physG cjOps mapOps
  rw [GState.mk.injEq]
  refine ⟨?_, rfl, ?_⟩
  swap
  · apply heq_of_eq
    funext x
    rfl
  dsimp only
  rw [State.mk.injEq]
  refine ⟨rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, HEq.rfl, ?_, ?_, ?_, rfl, rfl⟩
  · apply heq_of_eq
    funext x
    cases x with
    | inl j =>
      exact congrArg (fun o => (⟨o, _, _⟩ : Atom L (partL L lg).n))
        ((cj_of_isDiag _ (hd j.1)).trans (cj_of_isDiag _ (hd j.1)).symm)
    | inr τ =>
      exact congrArg₂ (fun o r => (⟨o, .table (clip L (bBL τ)) r, {tCellL L lg τ}⟩ :
          Atom L (partL L lg).n))
        ((hFt τ).trans (cj_of_isDiag _ (hF τ)).symm) (rho_cjOps P D D' Z lg p τ)
  · apply heq_of_eq
    show Ledger.mk _ _ = Ledger.mk _ _
    refine congrArg (Ledger.mk _) (funext fun x => ?_)
    cases x with
    | inl i =>
      exact congrArg (fun o => (⟨o, _, _, _, _⟩ : Record L (partL L lg).n))
        (hc (Z.st.ord.entry i).op)
    | inr r =>
      exact congrArg (fun o => (⟨o, _, _, _, _⟩ : Record L (partL L lg).n))
        (hc (Z.st.pend.entry r.1).op)
  · apply heq_of_eq
    show PLedger.mk _ _ = PLedger.mk _ _
    refine congrArg (PLedger.mk _) (funext fun x => ?_)
    exact congrArg (fun o => (⟨⟨o, _, _, _, _⟩, _⟩ : PRecord L (partL L lg).n))
      (hc (Z.st.pend.entry x.1).op)

end Assembly

/-! ## §3 Cell-factorised gauges of the total rotation (F3) -/

section Tall

/-- The diagonal entries of a diagonal-supported operator read only the support. -/
theorem diag_reads {S : Finset (Fin L)} {M : Op L} (h : MFI.SupportedOn S M) (x y : Config L)
    (hxy : ∀ i ∈ S, x i = y i) : M x x = M y y := by
  have := (CrowdedRun.entries_of_support h).splice x x (fun _ _ => rfl) y
  have e : MBL.splice S x y = y := funext fun i => by
    by_cases hi : i ∈ S
    · simp [MBL.splice, hi, hxy i hi]
    · simp [MBL.splice, hi]
  rw [e] at this; exact this.symm

theorem diag_supp (S : Finset (Fin L)) (f : Config L → ℂ)
    (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : MFI.SupportedOn S (diagonal f) :=
  RegularStage.ReferenceAssign.diagonal_supported_reads S f h

theorem prod_diag {n : ℕ} (d : Fin n → Config L → ℂ) :
    (List.ofFn fun i => (diagonal (d i) : Op L)).prod = diagonal fun x => ∏ i, d i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => d i.succ), diagonal_mul_diagonal]
    congr 1; funext x; rw [Fin.prod_univ_succ]

theorem prod_three {n : ℕ} (A B C : Fin n → Op L)
    (hBA : ∀ i j, i ≠ j → Commute (B i) (A j)) (hCA : ∀ i j, i ≠ j → Commute (C i) (A j))
    (hCB : ∀ i j, i ≠ j → Commute (C i) (B j)) :
    (List.ofFn fun i => A i * B i * C i).prod =
      (List.ofFn A).prod * (List.ofFn B).prod * (List.ofFn C).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have hs : ∀ i j : Fin n, i ≠ j → i.succ ≠ j.succ := fun i j h e => h (Fin.succ_injective _ e)
    rw [ih (fun i => A i.succ) (fun i => B i.succ) (fun i => C i.succ)
      (fun i j h => hBA _ _ (hs i j h)) (fun i j h => hCA _ _ (hs i j h))
      (fun i j h => hCB _ _ (hs i j h))]
    have h1 : Commute (C 0) (List.ofFn fun i => A i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hCA 0 i.succ (Fin.succ_ne_zero i).symm
    have h2 : Commute (C 0) (List.ofFn fun i => B i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hCB 0 i.succ (Fin.succ_ne_zero i).symm
    have h3 : Commute (B 0) (List.ofFn fun i => A i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact hBA 0 i.succ (Fin.succ_ne_zero i).symm
    set PA := (List.ofFn fun i => A i.succ).prod
    set PB := (List.ofFn fun i => B i.succ).prod
    set PC := (List.ofFn fun i => C i.succ).prod
    calc A 0 * B 0 * C 0 * (PA * PB * PC) = A 0 * (B 0 * ((C 0 * PA) * PB) * PC) := by
          simp only [mul_assoc]
      _ = A 0 * (B 0 * ((PA * C 0) * PB) * PC) := by rw [h1.eq]
      _ = A 0 * ((B 0 * PA) * (C 0 * PB) * PC) := by simp only [mul_assoc]
      _ = A 0 * ((PA * B 0) * (PB * C 0) * PC) := by rw [h3.eq, h2.eq]
      _ = A 0 * PA * (B 0 * PB) * (C 0 * PC) := by simp only [mul_assoc]

theorem gates_val (Q : Partition L) (T : Fin Q.n → unitaryGroup (Config L) ℂ) :
    ((BHComponents.gates (Q.parts T) : unitaryGroup (Config L) ℂ) : Op L) =
      (List.ofFn fun c => ((T c : unitaryGroup (Config L) ℂ) : Op L)).prod := by
  unfold BHComponents.gates
  show ((List.map Prod.snd (List.ofFn fun j => (Q.cell j, T j))).prod : Op L) = _
  rw [List.map_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
  rfl

theorem diag_commute (f g : Config L → ℂ) : Commute (diagonal f : Op L) (diagonal g) := by
  show diagonal f * diagonal g = diagonal g * diagonal f
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext x; exact mul_comm _ _

/-- **F3, the total rotation.** Cell rotations `T'_{c'} = r_{c'} T_{c'} Φ*` (each `r_{c'}` a
phase), all supported on their cells, and `Φ` factorised along a refinement of the partition:
`T'all = Ψ Tall Φ*` with `Ψ` a phase factorised along the partition. -/
theorem tall_gauge {old Q : Partition L} (href : old.Refines Q) {p : Phase (Config L)}
    (hf : Factorised old p) (T T' : Fin Q.n → unitaryGroup (Config L) ℂ)
    (hT : ∀ c, MFI.SupportedOn (Q.cell c) (T c).val)
    (hT' : ∀ c, MFI.SupportedOn (Q.cell c) (T' c).val)
    (hrel : ∀ c, ∃ r : Phase (Config L), (T' c).val = r.U.val * (T c).val * star p.U.val) :
    ∃ q : Phase (Config L), Factorised Q q ∧
      ((BHComponents.gates (Q.parts T') : unitaryGroup (Config L) ℂ) : Op L) =
        q.U.val * ((BHComponents.gates (Q.parts T) : unitaryGroup (Config L) ℂ) : Op L) *
          star p.U.val := by
  obtain ⟨f, hfr, hfn, hfp⟩ := hf
  let g : Fin old.n → Fin Q.n := fun c => Q.cellOf ((old.cell c).min' (old.cell_nonempty c))
  have hg : ∀ c, old.cell c ⊆ Q.cell (g c) := fun c => by
    obtain ⟨c', h⟩ := href c
    have e : g c = c' := Q.cellOf_eq (h (Finset.min'_mem _ _))
    rw [e]; exact h
  -- the part of the phase inside a new cell, and the rest
  let Pc : Fin Q.n → Phase (Config L) := fun c' =>
    ⟨fun x => ∏ c ∈ univ.filter (fun c : Fin old.n => g c = c'), f c x, fun x => by
      rw [norm_prod]; exact Finset.prod_eq_one fun c _ => hfn c x⟩
  let Rc : Fin Q.n → Phase (Config L) := fun c' =>
    ⟨fun x => ∏ c'' ∈ univ.erase c', (Pc c'').φ x, fun x => by
      rw [norm_prod]; exact Finset.prod_eq_one fun c _ => (Pc c).norm x⟩
  have hPread : ∀ c' x y, (∀ i ∈ Q.cell c', x i = y i) → (Pc c').φ x = (Pc c').φ y :=
    fun c' x y h => by
      show ∏ c ∈ univ.filter (fun c : Fin old.n => g c = c'), f c x =
        ∏ c ∈ univ.filter (fun c : Fin old.n => g c = c'), f c y
      refine Finset.prod_congr rfl fun c hc => hfr c x y fun i hi => h i ?_
      have e : g c = c' := (Finset.mem_filter.1 hc).2
      rw [← e]; exact hg c hi
  have hRread : ∀ c' x y, (∀ i ∈ (Q.cell c')ᶜ, x i = y i) → (Rc c').φ x = (Rc c').φ y :=
    fun c' x y h => by
      show ∏ c'' ∈ univ.erase c', (Pc c'').φ x = ∏ c'' ∈ univ.erase c', (Pc c'').φ y
      refine Finset.prod_congr rfl fun c'' hc'' => hPread c'' x y fun i hi => h i ?_
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.1 (Q.cell_disjoint (Finset.ne_of_mem_erase hc'')) hi
  have hpPR : ∀ c', p.U.val = (Pc c').U.val * (Rc c').U.val := fun c' => by
    rw [← Phase.mul_U, Phase.U_val, Phase.U_val]
    congr 1; funext x
    show p.φ x = (Pc c').φ x * ∏ c'' ∈ univ.erase c', (Pc c'').φ x
    rw [Finset.mul_prod_erase univ (fun c'' => (Pc c'').φ x) (Finset.mem_univ c'), hfp x]
    exact (Finset.prod_fiberwise univ g (fun c => f c x)).symm
  have hPsupp : ∀ c', MFI.SupportedOn (Q.cell c') (Pc c').U.val := fun c' =>
    diag_supp _ _ (hPread c')
  have hRsupp : ∀ c', MFI.SupportedOn (Q.cell c')ᶜ (star (Rc c').U.val) := fun c' =>
    IntervalAverage.SupportedOn.star' (diag_supp _ _ (hRread c'))
  choose r hr using hrel
  let ψ : Fin Q.n → Phase (Config L) := fun c => (r c).mul (Rc c).inv
  have hT'eq : ∀ c, (T' c).val = (ψ c).U.val * (T c).val * star (Pc c).U.val := fun c => by
    have hcomm : Commute (T c).val (star (Rc c).U.val) :=
      QPCI.Sc.commute_disj (hT c) (hRsupp c) disjoint_compl_right
    rw [hr c, hpPR c, Phase.mul_U, Phase.inv_U, star_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (T c).val, hcomm.eq, ← Matrix.mul_assoc]
  have hψ : ∀ c, (ψ c).U.val = (T' c).val * (Pc c).U.val * star (T c).val := fun c => by
    rw [hT'eq c]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (Pc c).U.val), Unitary.coe_star_mul_self, Matrix.one_mul,
      Unitary.mul_star_self_of_mem (T c).2, Matrix.mul_one]
  have hψsupp : ∀ c, MFI.SupportedOn (Q.cell c) (ψ c).U.val := fun c => by
    rw [hψ c]
    exact IntervalAverage.SupportedOn.mul' (IntervalAverage.SupportedOn.mul' (hT' c) (hPsupp c))
      (IntervalAverage.SupportedOn.star' (hT c))
  have hψread : ∀ c x y, (∀ i ∈ Q.cell c, x i = y i) → (ψ c).φ x = (ψ c).φ y := fun c x y h => by
    have := diag_reads (hψsupp c) x y h
    rwa [Phase.U_val, diagonal_apply_eq, diagonal_apply_eq] at this
  let q : Phase (Config L) := ⟨fun x => ∏ c, (ψ c).φ x, fun x => by
    rw [norm_prod]; exact Finset.prod_eq_one fun c _ => (ψ c).norm x⟩
  refine ⟨q, ⟨fun c x => (ψ c).φ x, hψread, fun c x => (ψ c).norm x, fun x => rfl⟩, ?_⟩
  rw [gates_val, gates_val]
  rw [show (List.ofFn fun c => (T' c).val) =
      List.ofFn fun c => (ψ c).U.val * (T c).val * star (Pc c).U.val from
    congrArg List.ofFn (funext hT'eq)]
  rw [prod_three]
  · congr 1
    · congr 1
      rw [show (List.ofFn fun c => (ψ c).U.val) = List.ofFn fun c => (diagonal (ψ c).φ : Op L)
        from rfl, prod_diag]
      rfl
    · rw [show (List.ofFn fun c => star (Pc c).U.val) =
          List.ofFn fun c => (diagonal (fun x => star ((Pc c).φ x)) : Op L) from
        congrArg List.ofFn (funext fun c => Phase.star_U_val _), prod_diag, Phase.star_U_val]
      congr 1; funext x
      rw [hfp x, ← Finset.prod_fiberwise univ g (fun c => f c x)]
      simp only [Complex.star_def, map_prod]
      exact Finset.prod_congr rfl fun c' _ => map_prod (starRingEnd ℂ) (fun c => f c x) _
  · intro i j hij
    exact QPCI.Sc.commute_disj (hT i) (hψsupp j) (Q.cell_disjoint hij)
  · intro i j _
    rw [Phase.star_U_val, Phase.U_val]; exact diag_commute _ _
  · intro i j hij
    exact QPCI.Sc.commute_disj (IntervalAverage.SupportedOn.star' (hPsupp i)) (hT j)
      (Q.cell_disjoint hij)

end Tall

/-! ## §4 The strong step -/

section Strong
variable {D D' : Diag L}

theorem T_def (P : Params) (D : Diag L) (W : GState L) (lg : PP.Reg × List PP.Event)
    (c : Fin (partL L lg).n) :
    (dataL P D W lg).T c = if h : ∃ τ : TIdxL L lg, tCellL L lg τ = c then
      rotL P D W (bCL (Classical.choose h)) (bBL (Classical.choose h)) else 1 := rfl

theorem T_congr (P : Params) (D : Diag L) {W W' : GState L} (lg : PP.Reg × List PP.Event)
    (h : ∀ C B, birthOp P W' C B = birthOp P W C B) (c : Fin (partL L lg).n) :
    (dataL P D W' lg).T c = (dataL P D W lg).T c := by
  rw [T_def P D W' lg c, T_def P D W lg c]
  unfold rotL
  simp only [h]

/-- **The strong step on one log** (F3): the `D`-data on `Z` gated, the `D'`-rotations on
`cjOps p Z` supported on their cells, every birth of the log passed the rule's gate on `Z`, `p`
factorised along `Z`'s partition, `Z`'s atoms diagonal. -/
theorem strong_core (hD : Canon D) (hD' : Canon D') (P : Params) (bp : BoxPar) {ω : Disorder}
    {o : ℤ} (R : PP.Reg) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (Z : GState L)
    (lg : PP.Reg × List PP.Event) (p : Phase (Config L)) (hf : Factorised Z.st.part p)
    (hd : ∀ j, (Z.st.atom j).op.IsDiag)
    (hgate : ∀ τ : TIdxL L lg, ruleGate bp P ω o Z R (bCL τ) (bBL τ) = true)
    (hg : IsGated P (dataL P D Z lg))
    (hT' : ∀ c, MFI.SupportedOn ((partL L lg).cell c) ((dataL P D' (cjOps p Z) lg).T c).val) :
    ∃ q : Phase (Config L),
      GaugeRel q (dataL P D Z lg).out (dataL P D' (cjOps p Z) lg).out := by
  have hrel : ∀ c : Fin (partL L lg).n, ∃ r : Phase (Config L),
      ((dataL P D' (cjOps p Z) lg).T c).val =
      r.U.val * ((dataL P D Z lg).T c).val * star p.U.val := by
    intro c
    rw [T_def P D' (cjOps p Z) lg c, T_def P D Z lg c]
    by_cases h : ∃ τ : TIdxL L lg, tCellL L lg τ = c
    · rw [dite_eq_left h, dite_eq_left h]
      exact rotG_gauge hD hD' bp P (fun _ => Z) (fun _ => cjOps p Z) Z Z R _ _ hτ hε
        (hgate _) p (birthOp_cjOps P p Z _ _)
    · rw [dite_eq_right h, dite_eq_right h]
      refine ⟨p, ?_⟩
      show (1 : Op L) = p.U.val * 1 * star p.U.val
      rw [Matrix.mul_one, Unitary.mul_star_self_of_mem p.U.2]
  obtain ⟨q, hq, hTall⟩ := tall_gauge (Q := partL L lg) hg.strong.coarsen hf (dataL P D Z lg).T
    (dataL P D' (cjOps p Z) lg).T hg.strong.T_supp hT' hrel
  exact ⟨q, out_gauge P D D' Z lg p q hTall hd hg.strong.diag, hq⟩

/-- **The field `strong` of `GaugeRunHyp`, conditionally** (`QP_GAUGE_log.md` §8): for canonical
`D`, `D'`, `τ₀ > 0`, `ε > 0`, a covariant residual (the field `resid`), diagonal atoms of the
`D`-side intermediate state, and both rule data gated (so `safeDataZ` takes the rule's branch on
both sides; along the actual runs this is `RP.runW_inv`). -/
theorem strong_of (hD : Canon D) (hD' : Canon D') (P : Params) (par : PP.RegParams) (bp : BoxPar)
    {ω : Disorder} {o : ℤ} (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
    (hres : ∀ (p : Phase (Config L)) (Y : GState L) (i : Y.st.ord.idx),
      Weak.R P (cjOps p Y).st i = cj p.U (Weak.R P Y.st i))
    {p : Phase (Config L)} {Y Y' : GState L} (R : PP.Reg) (hY : GaugeEq p Y Y')
    (hZ : GaugeRel p (gpassZ P Y) (gpassZ P Y'))
    (hd : ∀ j, ((gpassZ P Y).st.atom j).op.IsDiag)
    (hg : IsGated P (ruleDataG P par D (ruleGate bp P ω o) (gpassZ P) Y R))
    (hg' : IsGated P (ruleDataG P par D' (ruleGate bp P ω o) (gpassZ P) Y' R)) :
    ∃ q : Phase (Config L), GaugeRel q (safeDataZ P par D (ruleGate bp P ω o) Y R).out
      (safeDataZ P par D' (ruleGate bp P ω o) Y' R).out := by
  rw [safeDataZ_eq P par D _ Y R hg, safeDataZ_eq P par D' _ Y' R hg']
  have hlog : regLogG P par (ruleGate bp P ω o) (gpassZ P) Y' R =
      regLogG P par (ruleGate bp P ω o) (gpassZ P) Y R :=
    regG_gauge P par (ruleGate_inv bp P ω o) (gpassZ P) R (k_gauge hY)
      (seedList_gauge P hY (hres p Y) R) hZ.1
  rw [ruleDataG_eq] at hg hg' ⊢
  rw [ruleDataG_eq]
  rw [hlog] at hg' ⊢
  set lg := regLogG P par (ruleGate bp P ω o) (gpassZ P) Y R
  set Z := gpassZ P Y
  set Z' := gpassZ P Y'
  have hB : ∀ C B, birthOp P Z' C B = birthOp P (cjOps p Z) C B := fun C B => by
    rw [birthOp_gauge P hZ.1 C B, birthOp_cjOps]
  have hT' : ∀ c, MFI.SupportedOn ((partL L lg).cell c) ((dataL P D' (cjOps p Z) lg).T c).val :=
    fun c => by rw [← T_congr P D' lg hB c]; exact hg'.strong.T_supp c
  obtain ⟨q, hq1, hq2⟩ := strong_core hD hD' P bp R hτ hε Z lg p hZ.2 hd
    (fun τ => I1ActGate.birth_gate P par (ruleGate bp P ω o) (gpassZ P) Y R τ) hg hT'
  refine ⟨q, ?_, hq2⟩
  show physG (dataL P D' Z' lg).out = _
  rw [← out_physG P D' Z' lg, hZ.1, out_physG]
  exact hq1

/-- The case `D = Diag.spectral`. -/
theorem strong_spectral (hD' : Canon D') (P : Params) (par : PP.RegParams) (bp : BoxPar)
    {ω : Disorder} {o : ℤ} (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
    (hres : ∀ (p : Phase (Config L)) (Y : GState L) (i : Y.st.ord.idx),
      Weak.R P (cjOps p Y).st i = cj p.U (Weak.R P Y.st i))
    {p : Phase (Config L)} {Y Y' : GState L} (R : PP.Reg) (hY : GaugeEq p Y Y')
    (hZ : GaugeRel p (gpassZ P Y) (gpassZ P Y'))
    (hd : ∀ j, ((gpassZ P Y).st.atom j).op.IsDiag)
    (hg : IsGated P (ruleDataG P par (Diag.spectral L) (ruleGate bp P ω o) (gpassZ P) Y R))
    (hg' : IsGated P (ruleDataG P par D' (ruleGate bp P ω o) (gpassZ P) Y' R)) :
    ∃ q : Phase (Config L), GaugeRel q
      (safeDataZ P par (Diag.spectral L) (ruleGate bp P ω o) Y R).out
      (safeDataZ P par D' (ruleGate bp P ω o) Y' R).out :=
  strong_of (spectral_canon L) hD' P par bp hτ hε hres R hY hZ hd hg hg'

end Strong

end QPGauge
