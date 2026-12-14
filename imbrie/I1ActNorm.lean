import imbrie.I1Act
import imbrie.RURun
import imbrie.RPLen

/-! # I1ActNorm · W1 in the envelope's form, W1 (iv)–(v), W3′ and W11 (c) along the actual run

Counterparts, along the rule's run from the prefix (`SH.runX`, notation of `I1Act`), of

* **W1** (`i1_bounds.md` §1 l.69–77; `envelope_delta_audit.md` §5 l.497–506) in the form the envelope
  quotes it (`envelope_consolidated.md` §3 (I1) = R1 and R6 of `one_birth_envelope.md` 05: norms and
  inventory, for all positive records): (i) `‖Φ_g‖ ≤ α_g Γ^{p_g}` for every record at both phases
  (`W1i_run`), and the **pointed sums** `Σ_{anchor y, grade p} ‖Φ_g‖ ≤ q_*^p` for ordinary records
  (`normInv_run`), ordinary records plus pending words at both phases (`normInvW_run`,
  `normInvW_inter_run`), pending records `≤ C_res (1+p)^5 q_*^p` (`pendInv_run`), stored generators
  `≤ P_sh^c(p) q_*^p` (`genInv_run`); (iv) `‖Â_t‖ ≤ M_t` (`W1iv_run`); (v) `Σ_t A_t = A_g` (`W1v_run`);
* **W3′**, third clause (`i1_bounds.md` §1 l.96–98): `‖K_B^{ph}‖ ≤ C_ref |S_B ∩ Λ|` for every birth
  committed by the rule along the run (`W3_birth_run`), and per cell for every table of every state
  (`tables_cell_run`);
* **W11 (c)**, first clause (`i1_structure.md` §2 l.80), working frame: the birth matrix of every
  committed birth is supported on `S_B ∩ Λ` (`W11c_birth_run`).

Already in Lean and only instantiated here (log §1): (J6), (J8), (J10G) inside `GInv` (`SJ.run_from_prefix`),
`PW.pendInv`, `RU.shellInv_state`, `Weak.norm_Ahat_le`, `PX.T2a`, `RS.tCell_cell`, `RS.birthOp_supp`,
`RP.rpst_Atab`. New as statements: the pointed norm sums of the run from the prefix (T3′(c) was a `have`
inside `RU.error_state`), the generator sum, the run forms of (iv), (v), and the birth bounds.

Hypotheses: those of `SJ.run_from_prefix` (`SB.Hyp`, `P.Small`, `P.Compat`); nothing of a conclusion is
assumed. Vacuity: see `I1Act_log.md` §1 (no birth and no nonzero generator is exhibited in any run
state; the ordinary sums are witnessed at `SJ.PJ`, `I1ActInst`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace I1ActNorm

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1Act
open Birth.Stage (Numerics)

/-! ## W1 (i) at one phase -/

section W1
variable {L : ℕ}

/-- **W1 (i) at a phase**, physical values: every ordinary and pending record, positive atom and table
obeys the norm bound of the state ((J6)). -/
structure NormPhase (P : Params) (X : State L) : Prop where
  ord : ∀ i, ‖phys X (X.ord.entry i).op‖ ≤ P.M (X.ord.entry i).weight (X.ord.entry i).grade
  pend : ∀ q, ‖phys X (X.pend.entry q).op‖ ≤ P.M (X.pend.entry q).weight (X.pend.entry q).grade
  pos : ∀ a p x α I0, (X.atom a).kind = .pos p x α I0 → ‖phys X (X.atom a).op‖ ≤ P.M α p
  table : ∀ a K ρ, (X.atom a).kind = .table K ρ → ‖phys X (X.atom a).op‖ ≤ ρ

theorem normPhase_of_j6 {P : Params} {X : State L} (h : J6 P X) : NormPhase P X where
  ord := fun i => (norm_phys X _).trans_le (h.ord i)
  pend := fun q => (norm_phys X _).trans_le (h.pend q)
  pos := fun a p x α I0 hk => (norm_phys X _).trans_le (h.pos a p x α I0 hk)
  table := fun a K ρ hk => (norm_phys X _).trans_le (h.table a K ρ hk)

/-- A pointed sum of norms from a pointed sum of weights. -/
theorem sum_norm_le {ι : Type*} (s : Finset ι) (F : ι → Op L) (α : ι → ℝ) (Γ D : ℝ) (p : ℕ)
    (hΓ : 0 ≤ Γ) (hF : ∀ i ∈ s, ‖F i‖ ≤ α i * Γ ^ p) (hα : ∑ i ∈ s, α i ≤ D ^ p) :
    ∑ i ∈ s, ‖F i‖ ≤ Γ ^ p * D ^ p := by
  calc ∑ i ∈ s, ‖F i‖ ≤ ∑ i ∈ s, α i * Γ ^ p := Finset.sum_le_sum hF
    _ = Γ ^ p * ∑ i ∈ s, α i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ Γ ^ p * D ^ p := mul_le_mul_of_nonneg_left hα (pow_nonneg hΓ p)

/-- **T3′(c) at one state, physical values**: the ordinary records with anchor `y` and grade `p`
have total norm `≤ q_*^p` ((J6) with (J10) at `D_{k−1}`, and `Γ D_{k−1} ≤ q_*`). -/
theorem normInv_state (θ0 : ℝ) (K : Count.Consts) {P : Params} {ω : Disorder} {o : ℤ}
    (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K) {X : State L} (hX : WellFormed P ω o X)
    (y : Fin L) (p : ℕ) (s : Finset X.ord.idx)
    (hs : ∀ i ∈ s, (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p) :
    ∑ i ∈ s, ‖phys X (X.ord.entry i).op‖ ≤ P.qstar ^ p := by
  have h1 : ∑ i ∈ s, ‖phys X (X.ord.entry i).op‖ = ∑ i ∈ s, ‖(X.ord.entry i).op‖ :=
    Finset.sum_congr rfl fun i _ => norm_phys X _
  rw [h1]
  refine (sum_norm_le s (fun i => (X.ord.entry i).op) (fun i => (X.ord.entry i).weight) P.Γ
    (P.Dprev X.k) p (Params.Γ_nonneg hP) (fun i hi => ?_) (hX.j10.ord y p s hs)).trans
    (Params.Γ_Dprev_le θ0 K hP hS hK X.k p)
  have := hX.j6.ord i
  rw [(hs i hi).2] at this
  exact this

/-- **(ord⁺) in norm form at one state**: ordinary records and pending words (grade above their
origin's) with anchor `y` and grade `p`, given (J6) and the weight bound `D^p` of (J10G)/(J10GI), have
total norm `≤ q_*^p` whenever `Γ D ≤ q_*`. -/
theorem normInvW_state {P : Params} (hP : P.Valid) {Y : GState L} (h6 : J6 P Y.st) (D : ℝ)
    (hD : ∀ p : ℕ, P.Γ ^ p * D ^ p ≤ P.qstar ^ p)
    (hw : ∀ (y : Fin L) (p : ℕ) (s : Finset Y.st.ord.idx) (t : Finset Y.st.pend.idx),
      (∀ i ∈ s, (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p) →
      (∀ q ∈ t, (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = p ∧
        (Y.ori q).n < p) →
      ∑ i ∈ s, (Y.st.ord.entry i).weight + ∑ q ∈ t, (Y.st.pend.entry q).weight ≤ D ^ p)
    (y : Fin L) (p : ℕ) (s : Finset Y.st.ord.idx) (t : Finset Y.st.pend.idx)
    (hs : ∀ i ∈ s, (Y.st.ord.entry i).anchor = y ∧ (Y.st.ord.entry i).grade = p)
    (ht : ∀ q ∈ t, (Y.st.pend.entry q).anchor = y ∧ (Y.st.pend.entry q).grade = p ∧
      (Y.ori q).n < p) :
    ∑ i ∈ s, ‖phys Y.st (Y.st.ord.entry i).op‖ + ∑ q ∈ t, ‖phys Y.st (Y.st.pend.entry q).op‖ ≤
      P.qstar ^ p := by
  have hΓ : 0 ≤ P.Γ ^ p := pow_nonneg (Params.Γ_nonneg hP) p
  have h1 : ∑ i ∈ s, ‖phys Y.st (Y.st.ord.entry i).op‖ ≤
      P.Γ ^ p * ∑ i ∈ s, (Y.st.ord.entry i).weight := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_phys]
    have := h6.ord i
    rw [(hs i hi).2] at this
    calc ‖(Y.st.ord.entry i).op‖ ≤ (Y.st.ord.entry i).weight * P.Γ ^ p := this
      _ = P.Γ ^ p * (Y.st.ord.entry i).weight := mul_comm _ _
  have h2 : ∑ q ∈ t, ‖phys Y.st (Y.st.pend.entry q).op‖ ≤
      P.Γ ^ p * ∑ q ∈ t, (Y.st.pend.entry q).weight := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [norm_phys]
    have := h6.pend q
    rw [(ht q hq).2.1] at this
    calc ‖(Y.st.pend.entry q).op‖ ≤ (Y.st.pend.entry q).weight * P.Γ ^ p := this
      _ = P.Γ ^ p * (Y.st.pend.entry q).weight := mul_comm _ _
  calc _ ≤ P.Γ ^ p * ∑ i ∈ s, (Y.st.ord.entry i).weight +
        P.Γ ^ p * ∑ q ∈ t, (Y.st.pend.entry q).weight := add_le_add h1 h2
    _ = P.Γ ^ p * (∑ i ∈ s, (Y.st.ord.entry i).weight + ∑ q ∈ t, (Y.st.pend.entry q).weight) := by
        ring
    _ ≤ P.Γ ^ p * D ^ p := mul_le_mul_of_nonneg_left (hw y p s t hs ht) hΓ
    _ ≤ P.qstar ^ p := hD p

/-- `0 ≤ M_t` on a state with (J0). -/
theorem tM_nonneg {P : Params} {ω : Disorder} {o : ℤ} (hP : P.Valid) {X : State L}
    (h0 : J0 ω o X) (i : X.ord.idx) (t : ShellIx X.aIdx) : 0 ≤ Weak.tM P X i t :=
  mul_nonneg (PX.WeakA.tWeight_pos P ω o hP h0 i t).le (pow_nonneg (Params.Γ_nonneg hP) _)

/-- **W1 (iv) at one state**, physical values: every shell of a short principal has, after the cap,
norm at most `M_t`. -/
theorem W1iv_state {P : Params} {ω : Disorder} {o : ℤ} (hP : P.Valid) {X : State L}
    (h0 : J0 ω o X) {i : X.ord.idx} (hi : i ∈ Weak.short P X) {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) : ‖phys X (Weak.Ahat P X i t)‖ ≤ Weak.tM P X i t := by
  rw [norm_phys]
  exact Weak.norm_Ahat_le P X hP hi ht (tM_nonneg hP h0 i t)

/-- `0 ≤ P_sh^c(p)`. -/
theorem psh_nonneg {P : Params} (hP : P.Valid) {K : Count.Consts} (hK : P.Compat K) (p : ℕ) :
    0 ≤ Count.Psh (K.crowd P.cfac) p := by
  rw [Count.Psh_crowd]
  have hc : 0 ≤ P.cfac := by unfold Params.cfac; split_ifs <;> norm_num
  exact mul_nonneg hc (Count.Psh_nonneg K (Params.Compat.ok hP hK) p)

/-- **The stored generators at one state, pointed** (T3′(b) in norm form): the accepted shells of
the short principals with anchor `y` and grade `p` have, after the cap, total physical norm
`≤ P_sh^c(p) q_*^p`. -/
theorem genInv_state (θ0 : ℝ) (K : Count.Consts) {P : Params} {ω : Disorder} {o : ℤ}
    (hP : P.Valid) (hS : P.Small θ0) (hK : P.Compat K) {Y : GState L} (hG : GInv P ω o Y)
    (y : Fin L) (p : ℕ) :
    ∑ x ∈ (Weak.accSet P Y.st).filter (fun x => (Y.st.ord.entry x.1).anchor = y ∧
        Weak.tGrade P Y.st x.1 x.2 = p), ‖phys Y.st (Weak.Ahat P Y.st x.1 x.2)‖ ≤
      Count.Psh (K.crowd P.cfac) p * P.qstar ^ p := by
  have hmem : ∀ x ∈ (Weak.accSet P Y.st).filter (fun x => (Y.st.ord.entry x.1).anchor = y ∧
      Weak.tGrade P Y.st x.1 x.2 = p),
      ‖phys Y.st (Weak.Ahat P Y.st x.1 x.2)‖ ≤ Weak.tWeight P Y.st x.1 x.2 * P.Γ ^ p := by
    intro x hx
    obtain ⟨hx1, -, hx3⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.1 hx1
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx'
    have hb := W1iv_state hP hG.wf.j0 hi (Finset.mem_filter.1 ht).1
    have e : Weak.tM P Y.st i t = Weak.tWeight P Y.st i t * P.Γ ^ p := by
      unfold Weak.tM Params.M; rw [hx3]
    exact hb.trans_eq e
  have h2 := RU.shellInv_state θ0 K hP hS hK hG y p
  have hΓ : 0 ≤ P.Γ ^ p := pow_nonneg (Params.Γ_nonneg hP) p
  calc _ ≤ ∑ x ∈ (Weak.accSet P Y.st).filter (fun x => (Y.st.ord.entry x.1).anchor = y ∧
        Weak.tGrade P Y.st x.1 x.2 = p), Weak.tWeight P Y.st x.1 x.2 * P.Γ ^ p :=
        Finset.sum_le_sum hmem
    _ = P.Γ ^ p * ∑ x ∈ (Weak.accSet P Y.st).filter (fun x => (Y.st.ord.entry x.1).anchor = y ∧
        Weak.tGrade P Y.st x.1 x.2 = p), Weak.tWeight P Y.st x.1 x.2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ P.Γ ^ p * (Count.Psh (K.crowd P.cfac) p * P.Dprev Y.st.k ^ p) :=
        mul_le_mul_of_nonneg_left h2 hΓ
    _ = Count.Psh (K.crowd P.cfac) p * (P.Γ ^ p * P.Dprev Y.st.k ^ p) := by ring
    _ ≤ Count.Psh (K.crowd P.cfac) p * P.qstar ^ p :=
        mul_le_mul_of_nonneg_left (Params.Γ_Dprev_le θ0 K hP hS hK Y.st.k p) (psh_nonneg hP hK p)

end W1

/-! ## W3′: tables at one state, and the birth matrix of a committed birth -/

section W3
variable {L : ℕ}

/-- **W3′ per cell at one state**: the tables booked on one cell `c` have total physical norm at most
`C_ref |c|` ((J6) table and (J8) budget). -/
theorem tables_cell_state {P : Params} {X : State L} (h6 : J6 P X) (h8 : J8 P X)
    (c : Fin X.part.n) :
    ∑ a ∈ univ.filter (fun a => (X.atom a).IsTable ∧ (X.atom a).book = {c}),
      ‖phys X (X.atom a).op‖ ≤ P.Cref * (X.part.cell c).card := by
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) (h8.budget c)
  obtain ⟨K, ρ, hk⟩ := (Finset.mem_filter.1 ha).2.1
  rw [norm_phys]
  have e : (X.atom a).raw = ρ := by simp [Atom.raw, hk]
  rw [e]
  exact h6.table a K ρ hk

/-- The guard `S_B` of a birth of the rule's step over a pass (as `RP.bCG`, `RP.bBG`). -/
def bSG {P : Params} {par : PP.RegParams} {gate : GateRule L} {pass : Pass L} {Y : GState L}
    {R : PP.Reg} (τ : TIdxG P par gate pass Y R) : PP.Iv :=
  ((bsG P par gate pass Y R).get τ.1).2.2

variable {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ} (D : Diag L) (gate : GateRule L)
  {Y : GState L} {R : PP.Reg}

/-- **W3′ for a committed birth, one step**: if the state after the rule's step has (J6), (J8) (as
`GInv` gives), every birth `τ` committed by the step (quantum interval meeting `Λ`) has
`‖K_B‖ ≤ ρ_τ ≤ C_ref |S_B ∩ Λ|`, `K_B` the birth matrix on the state after the (ZN) pass. The cell of
the new table is `S_B ∩ Λ` (`RS.tCell_cell`), its operator is `T K_B T^*` (`RP.rpst_Atab`). -/
theorem birth_norm_step (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
    (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R)
    (hG' : GInv P ω o (ruleDataG P par D gate (gpassZ P) Y R).out)
    (τ : TIdxG P par gate (gpassZ P) Y R) :
    ‖birthOp P (gpassZ P Y) (bCG τ) (bBG τ)‖ ≤ P.Cref * ((clip L (bSG τ)).card : ℝ) := by
  set g := ruleDataG P par D gate (gpassZ P) Y R
  have hk : (g.out.st.atom (Sum.inr τ)).kind = .table (g.tCore τ) (g.rho τ) := rfl
  have hbook : (g.out.st.atom (Sum.inr τ)).book = {g.tCell τ} := rfl
  have h6 : ‖g.Ftab τ‖ ≤ g.rho τ := hG'.wf.j6.table (Sum.inr τ) _ _ hk
  have hnn : ∀ a ∈ univ.filter (fun a => (g.out.st.atom a).IsTable ∧
      (g.out.st.atom a).book = {g.tCell τ}), 0 ≤ (g.out.st.atom a).raw := by
    intro a ha
    obtain ⟨K', ρ', hk'⟩ := (Finset.mem_filter.1 ha).2.1
    have e : (g.out.st.atom a).raw = ρ' := by simp [Atom.raw, hk']
    rw [e]
    exact (norm_nonneg _).trans (hG'.wf.j6.table a K' ρ' hk')
  have hmem : (Sum.inr τ : g.out.st.aIdx) ∈ univ.filter (fun a => (g.out.st.atom a).IsTable ∧
      (g.out.st.atom a).book = {g.tCell τ}) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, _, hk⟩, hbook⟩
  have hraw : (g.out.st.atom (Sum.inr τ)).raw = g.rho τ := by simp [Atom.raw, hk]
  have hρ : g.rho τ ≤ P.Cref * (g.out.st.part.cell (g.tCell τ)).card := by
    rw [← hraw]
    exact (Finset.single_le_sum hnn hmem).trans (hG'.wf.j8.budget (g.tCell τ))
  have hcell : (partG P par gate (gpassZ P) Y R).cell (tCellG P par gate (gpassZ P) Y R τ) =
      clip L (bS (show TIdx P par (rpstGate P gate Y) Y R from τ)) :=
    RS.tCell_cell (rpstGate P gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR τ
  have hA : g.Atab τ = birthOp P (gpass P Y) (bCG τ) (bBG τ) := rpst_Atab D gate hS hI hp hR τ
  have hN : ‖g.Ftab τ‖ = ‖birthOp P (gpassZ P Y) (bCG τ) (bBG τ)‖ := by
    show ‖(g.Tall : Op L) * g.Atab τ * star (g.Tall : Op L)‖ = _
    rw [norm_uconj, hA, birthOp_Z]
  calc ‖birthOp P (gpassZ P Y) (bCG τ) (bBG τ)‖ = ‖g.Ftab τ‖ := hN.symm
    _ ≤ g.rho τ := h6
    _ ≤ P.Cref * (g.out.st.part.cell (g.tCell τ)).card := hρ
    _ = P.Cref * ((clip L (bSG τ)).card : ℝ) := by
        have e : g.out.st.part.cell (g.tCell τ) = clip L (bSG τ) := hcell
        rw [e]

/-- **W11 (c) for a committed birth, one step** (working frame): the birth matrix is supported on
`S_B ∩ Λ` (`RS.birthOp_supp` through the (ZN) bridge). -/
theorem birth_supp_step (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
    (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R) (τ : TIdxG P par gate (gpassZ P) Y R) :
    MFI.SupportedOn (clip L (bSG τ)) (birthOp P (gpassZ P Y) (bCG τ) (bBG τ)) := by
  rw [birthOp_Z]
  exact RS.birthOp_supp (rpstGate P gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR τ

end W3

/-! ## Along the rule's run from the prefix -/

section Run
variable {L : ℕ} {P : Params} {par : PP.RegParams} {n : Numerics} {Cp : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (gate : GateRule L) (θ0 : ℝ) (K : Count.Consts)
  (h : SB.Hyp P par n Cp ω) (hSm : P.Small θ0) (hK : P.Compat K)
include h hSm hK

/-- **W1 (i) along the run**, physical values, at both phases of every step. -/
theorem W1i_run (j : ℕ) :
    NormPhase P (SH.runX P par D gate n ω o plus j).st ∧
      NormPhase P (gpassZ P (SH.runX P par D gate n ω o plus j)).st :=
  ⟨normPhase_of_j6 (ginv_run (o := o) plus D gate θ0 K h hSm hK j).wf.j6,
    normPhase_of_j6 (inter_run (o := o) plus D gate θ0 K h hSm hK j).1.j6⟩

/-- **T3′(c) along the run from the prefix** (the envelope's R1 with R6 for ordinary records): at every
step, the ordinary records with anchor `y` and grade `p` have total physical norm `≤ q_*^p`. -/
theorem normInv_run (j : ℕ) (y : Fin L) (p : ℕ)
    (s : Finset (SH.runX P par D gate n ω o plus j).st.ord.idx)
    (hs : ∀ i ∈ s, ((SH.runX P par D gate n ω o plus j).st.ord.entry i).anchor = y ∧
      ((SH.runX P par D gate n ω o plus j).st.ord.entry i).grade = p) :
    ∑ i ∈ s, ‖phys (SH.runX P par D gate n ω o plus j).st
      ((SH.runX P par D gate n ω o plus j).st.ord.entry i).op‖ ≤ P.qstar ^ p :=
  normInv_state θ0 K h.valid hSm hK (ginv_run (o := o) plus D gate θ0 K h hSm hK j).wf y p s hs

/-- **(ord⁺) in norm form along the run** (R1 with R6 for ordinary records and pending words), at the
state after every step (bound `D_{k−1}`). -/
theorem normInvW_run (j : ℕ) (y : Fin L) (p : ℕ)
    (s : Finset (SH.runX P par D gate n ω o plus j).st.ord.idx)
    (t : Finset (SH.runX P par D gate n ω o plus j).st.pend.idx)
    (hs : ∀ i ∈ s, ((SH.runX P par D gate n ω o plus j).st.ord.entry i).anchor = y ∧
      ((SH.runX P par D gate n ω o plus j).st.ord.entry i).grade = p)
    (ht : ∀ q ∈ t, ((SH.runX P par D gate n ω o plus j).st.pend.entry q).anchor = y ∧
      ((SH.runX P par D gate n ω o plus j).st.pend.entry q).grade = p ∧
      ((SH.runX P par D gate n ω o plus j).ori q).n < p) :
    ∑ i ∈ s, ‖phys (SH.runX P par D gate n ω o plus j).st
        ((SH.runX P par D gate n ω o plus j).st.ord.entry i).op‖ +
      ∑ q ∈ t, ‖phys (SH.runX P par D gate n ω o plus j).st
        ((SH.runX P par D gate n ω o plus j).st.pend.entry q).op‖ ≤ P.qstar ^ p := by
  have hG := ginv_run (o := o) plus D gate θ0 K h hSm hK j
  exact normInvW_state h.valid hG.wf.j6 (P.Dprev (SH.runX P par D gate n ω o plus j).st.k)
    (fun p => Params.Γ_Dprev_le θ0 K h.valid hSm hK _ p) hG.j10g.ordw y p s t hs ht

/-- **(ord⁺) in norm form after every weak pass** (bound `D_k`, from (J10GI) of the (ZN) pass). -/
theorem normInvW_inter_run (j : ℕ) (y : Fin L) (p : ℕ)
    (s : Finset (gpassZ P (SH.runX P par D gate n ω o plus j)).st.ord.idx)
    (t : Finset (gpassZ P (SH.runX P par D gate n ω o plus j)).st.pend.idx)
    (hs : ∀ i ∈ s, ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.ord.entry i).anchor = y ∧
      ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.ord.entry i).grade = p)
    (ht : ∀ q ∈ t, ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.pend.entry q).anchor = y ∧
      ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.pend.entry q).grade = p ∧
      ((gpassZ P (SH.runX P par D gate n ω o plus j)).ori q).n < p) :
    ∑ i ∈ s, ‖phys (gpassZ P (SH.runX P par D gate n ω o plus j)).st
        ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.ord.entry i).op‖ +
      ∑ q ∈ t, ‖phys (gpassZ P (SH.runX P par D gate n ω o plus j)).st
        ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.pend.entry q).op‖ ≤ P.qstar ^ p := by
  have hL := gpassZ_laws (L := L) P ω o θ0 K h.valid hSm hK h.unit
  have hG := ginv_run (o := o) plus D gate θ0 K h hSm hK j
  have hI := (inter_run (o := o) plus D gate θ0 K h hSm hK j).1
  exact normInvW_state h.valid hI.j6
    (P.Dprev ((gpassZ P (SH.runX P par D gate n ω o plus j)).st.k + 1))
    (fun p => Params.Γ_Dprev_le θ0 K h.valid hSm hK _ p) (hL.j10 _ hG).ordw y p s t hs ht

/-- **T3′(d) along the run, physical values** (`PW.pendInv` at every state of the run; not new): the
pending records with anchor `y` and grade `p` have total norm `≤ C_res (1+p)^5 q_*^p`. -/
theorem pendInv_run (j : ℕ) (y : Fin L) (p : ℕ)
    (s : Finset (SH.runX P par D gate n ω o plus j).st.pend.idx)
    (hs : ∀ q ∈ s, ((SH.runX P par D gate n ω o plus j).st.pend.entry q).anchor = y ∧
      ((SH.runX P par D gate n ω o plus j).st.pend.entry q).grade = p) :
    ∑ q ∈ s, ‖phys (SH.runX P par D gate n ω o plus j).st
      ((SH.runX P par D gate n ω o plus j).st.pend.entry q).op‖ ≤
        P.Cres * (1 + p) ^ 5 * P.qstar ^ p := by
  have hG := ginv_run (o := o) plus D gate θ0 K h hSm hK j
  have e : ∑ q ∈ s, ‖phys (SH.runX P par D gate n ω o plus j).st
      ((SH.runX P par D gate n ω o plus j).st.pend.entry q).op‖ =
      ∑ q ∈ s, ‖((SH.runX P par D gate n ω o plus j).st.pend.entry q).op‖ :=
    Finset.sum_congr rfl fun q _ => norm_phys _ _
  rw [e]
  exact PX.PW.pendInv θ0 K h.valid hSm hK hG.wf hG.hist y p s hs

/-- **W1 (iv) along the run**: every accepted shell of every short principal, at every step, has
physical norm `≤ M_t` after the cap. -/
theorem W1iv_run (j : ℕ) {i : (SH.runX P par D gate n ω o plus j).st.ord.idx}
    (hi : i ∈ Weak.short P (SH.runX P par D gate n ω o plus j).st)
    {t : ShellIx (SH.runX P par D gate n ω o plus j).st.aIdx}
    (ht : t ∈ Weak.shells (SH.runX P par D gate n ω o plus j).st i) :
    ‖phys (SH.runX P par D gate n ω o plus j).st
      (Weak.Ahat P (SH.runX P par D gate n ω o plus j).st i t)‖ ≤
        Weak.tM P (SH.runX P par D gate n ω o plus j).st i t :=
  W1iv_state h.valid (ginv_run (o := o) plus D gate θ0 K h hSm hK j).wf.j0 hi ht

/-- **The stored generators along the run, pointed**: at every step the accepted shells with anchor
`y` and grade `p` have total physical norm `≤ P_sh^c(p) q_*^p`. -/
theorem genInv_run (j : ℕ) (y : Fin L) (p : ℕ) :
    ∑ x ∈ (Weak.accSet P (SH.runX P par D gate n ω o plus j).st).filter
        (fun x => ((SH.runX P par D gate n ω o plus j).st.ord.entry x.1).anchor = y ∧
          Weak.tGrade P (SH.runX P par D gate n ω o plus j).st x.1 x.2 = p),
      ‖phys (SH.runX P par D gate n ω o plus j).st
        (Weak.Ahat P (SH.runX P par D gate n ω o plus j).st x.1 x.2)‖ ≤
      Count.Psh (K.crowd P.cfac) p * P.qstar ^ p :=
  genInv_state θ0 K h.valid hSm hK (ginv_run (o := o) plus D gate θ0 K h hSm hK j) y p

/-- **W1 (v) along the run** (working frame, `PX.T2a`): the shells of a short principal sum to its
inverse `A_g`; in physical values, the sum of the physical shells is the physical inverse. -/
theorem W1v_run (j : ℕ) {i : (SH.runX P par D gate n ω o plus j).st.ord.idx}
    (hi : i ∈ Weak.short P (SH.runX P par D gate n ω o plus j).st) :
    ∑ t ∈ Weak.shells (SH.runX P par D gate n ω o plus j).st i,
        Weak.A P (SH.runX P par D gate n ω o plus j).st i t =
      Weak.Ag P (SH.runX P par D gate n ω o plus j).st i ∧
    ∑ t ∈ Weak.shells (SH.runX P par D gate n ω o plus j).st i,
        phys (SH.runX P par D gate n ω o plus j).st
          (Weak.A P (SH.runX P par D gate n ω o plus j).st i t) =
      phys (SH.runX P par D gate n ω o plus j).st
        (Weak.Ag P (SH.runX P par D gate n ω o plus j).st i) := by
  have e := PX.T2a P ω o h.valid (ginv_run (o := o) plus D gate θ0 K h hSm hK j).wf hi
  exact ⟨e, by rw [← phys_sum, e]⟩

/-- **W3′ per cell along the run**: at every step, the tables booked on a cell `c` have total
physical norm `≤ C_ref |c|`. -/
theorem tables_cell_run (j : ℕ) (c : Fin (SH.runX P par D gate n ω o plus j).st.part.n) :
    ∑ a ∈ univ.filter (fun a => ((SH.runX P par D gate n ω o plus j).st.atom a).IsTable ∧
        ((SH.runX P par D gate n ω o plus j).st.atom a).book = {c}),
      ‖phys (SH.runX P par D gate n ω o plus j).st
        ((SH.runX P par D gate n ω o plus j).st.atom a).op‖ ≤
      P.Cref * ((SH.runX P par D gate n ω o plus j).st.part.cell c).card := by
  have hG := ginv_run (o := o) plus D gate θ0 K h hSm hK j
  exact tables_cell_state hG.wf.j6 hG.wf.j8 c

/-- **W3′ for every committed birth along the run** (`i1_bounds.md` §1 l.97): at every step `j`, every
birth `τ` committed by the rule's step whose quantum interval meets `Λ` has
`‖K_B^{ph}‖ ≤ C_ref |S_B ∩ Λ|`, `K_B` its birth matrix on the state after the weak pass. -/
theorem W3_birth_run (j : ℕ)
    (τ : TIdxG P par gate (gpassZ P) (SH.runX P par D gate n ω o plus j)
      (runR P par D gate n ω o plus j)) :
    ‖phys (gpassZ P (SH.runX P par D gate n ω o plus j)).st
        (birthOp P (gpassZ P (SH.runX P par D gate n ω o plus j)) (bCG τ) (bBG τ))‖ ≤
      P.Cref * ((clip L (bSG τ)).card : ℝ) := by
  rw [norm_phys]
  have hI := inter_run (o := o) plus D gate θ0 K h hSm hK j
  have hG' : GInv P ω o (ruleDataG P par D gate (gpassZ P) (SH.runX P par D gate n ω o plus j)
      (runR P par D gate n ω o plus j)).out := by
    rw [← runX_succ (o := o) plus D gate θ0 K h hSm hK j]
    exact ginv_run (o := o) plus D gate θ0 K h hSm hK (j + 1)
  exact birth_norm_step D gate h.sched hI.1 hI.2 (rinv_run (o := o) plus D gate θ0 K h hSm hK j) hG' τ

/-- **W10 (iii), physical length** (and R7 of `one_birth_envelope.md` 05, first clause): under the
rule's `C_ph` condition at `β′ = 1`, every ordinary record of every state of the run has
`|I(Σ_g) ∩ Λ| ≤ C_ph p_g` (`RP.not_longPhys`: Lemma N for bookings, from `RInv`). -/
theorem length_run (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / par.qm) ≤ P.Cph) (j : ℕ)
    (i : (SH.runX P par D gate n ω o plus j).st.ord.idx) :
    (((SH.runX P par D gate n ω o plus j).st.part.phys
        ((SH.runX P par D gate n ω o plus j).st.ord.entry i).book).card : ℝ) ≤
      P.Cph * ((SH.runX P par D gate n ω o plus j).st.ord.entry i).grade := by
  have hk := (SJ.run_from_prefix (o := o) plus D gate θ0 K h hSm hK j).1
  have hreg := (SJ.run_from_prefix (o := o) plus D gate θ0 K h hSm hK j).2.2.2.1
  have ha : P.a (SH.runX P par D gate n ω o plus j).st.k = par.a (j + 1) := by
    rw [show (SH.runX P par D gate n ω o plus j).st.k = j + 1 from hk]
    exact h.sched.a (j + 1)
  have hN := RP.not_longPhys (ginv_run (o := o) plus D gate θ0 K h hSm hK j).wf hreg
    (rinv_run (o := o) plus D gate θ0 K h hSm hK j).part ha h.sched.s hCph i
  unfold Weak.IsLongPhys at hN
  exact not_lt.1 hN

/-- **W11 (c) for every committed birth along the run** (working frame): the birth matrix is
supported on `S_B ∩ Λ`. -/
theorem W11c_birth_run (j : ℕ)
    (τ : TIdxG P par gate (gpassZ P) (SH.runX P par D gate n ω o plus j)
      (runR P par D gate n ω o plus j)) :
    MFI.SupportedOn (clip L (bSG τ))
      (birthOp P (gpassZ P (SH.runX P par D gate n ω o plus j)) (bCG τ) (bBG τ)) := by
  have hI := inter_run (o := o) plus D gate θ0 K h hSm hK j
  exact birth_supp_step gate h.sched hI.1 hI.2 (rinv_run (o := o) plus D gate θ0 K h hSm hK j) τ

end Run

end I1ActNorm
