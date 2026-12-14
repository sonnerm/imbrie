import imbrie.PXDelta
import imbrie.QXRadius
import imbrie.FCGenLRun
import imbrie.RURun

/-!
# QDLimit · from the canonical run on the sector to exact outputs (QA round, designer DD)

The deterministic half's analytic content, assembled from theorems that are already Lean:

* T1 with T3′–T6′ along the canonical run under `FC.LegalRunHypL` (start invariant
  `FC.startY_inv_withRq_ofL`, `gpassZ_laws`, `FrameExp` of the start frame);
* T4′(c): `Conv` (= `RU.GRunW.FloorDiv`) makes the pending floor diverge
  (`floor_of_floorDiv`, the construction inside the proof of `RU.GRunW.error_of_floor'`);
* T6′: `RU.GRunW.stages'` with that floor: stage outputs whose error
  `δ_{1+j}(L) + pendLoad L π_j` tends to `0`, coarsening partitions;
* `PMLimit.exists_limit`, `PMLimit.limit_radius_le_iff`: an exact `PKOutputs.Outputs` whose
  component radius at `i` is `≤ m` iff every stage's is.

Headlines (paper source: `CP2_Deterministic.md` §§3–6, here replaced by the Lean route of
`QD_design.md` §2; what is bypassed and why is in `QD_DD_log.md` D6):

* `floor_of_floorDiv`: `FloorDiv` of any run over a pass with `PassLaws` and `GInv` at the start
  gives a pending floor `π → ∞` below every nonzero pending record.
* `stages_of_conv`: on `QXRadius.Sector θ ω L` and under `LegalRunHypL` at `θ`, stage outputs
  of the canonical run with errors tending to `0`, its parts, coarsening, and `RInv` at every step.
* `outputs_of_conv`: an exact `Outputs (KwT lam βb) (lam − 2βb) (boxHam θ.P.γ ω 0 L)` whose
  radius at `i` is `≤ m` iff every stage's physical cell radius at `i` is `≤ m`.
* `radius_parts_le_cellRad`: under `PCoh` (part of `RInv`), the physical cell radius is at most
  the integer register cell radius `QXRadius.cellRad`.
* `outputs_radius_le`: on the sector, `R_i ≤ m < L` gives `out.radius i ≤ m`.

Hypotheses: `LegalRunHypL` (21 conditions on the constants; an instance at `PSJ` is
`FC.legalRunHyp_PSJ.toL`, see `QDInst`) and the sector (unit box and `Conv`, a property of the
sample, the definition of the event's complement; `QD_DD_log.md` D2).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QDLimit

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP Filter Topology

/-- The weak-locality constant of T5′/T6′ at rate `lam`, budget `βb`. -/
def KwT (lam βb : ℝ) : ℝ := 32 * Real.exp lam / (1 - Real.exp (-(lam - 2 * βb))) ^ 2

theorem two_le_KwT {lam βb : ℝ} (hlam : 0 ≤ lam) (hloc : 2 * βb < lam) : 2 ≤ KwT lam βb := by
  unfold KwT
  have hq : 0 < 1 - Real.exp (-(lam - 2 * βb)) := by
    have := Real.exp_lt_one_iff.mpr (show -(lam - 2 * βb) < 0 by linarith); linarith
  have hq1 : (1 - Real.exp (-(lam - 2 * βb))) ^ 2 ≤ 1 :=
    pow_le_one₀ hq.le (by linarith [Real.exp_pos (-(lam - 2 * βb))])
  have he : 1 ≤ Real.exp lam := Real.one_le_exp hlam
  rw [le_div_iff₀ (sq_pos_of_pos hq)]
  linarith

/-! ## The pending floor from `FloorDiv` -/

/-- **A diverging pending floor from `FloorDiv`** (the construction in the proof of
`RU.GRunW.error_of_floor'`): below `π j` every pending record of step `j` is zero. -/
theorem floor_of_floorDiv {P : Params} {ω : Disorder} {o : ℤ} {L : ℕ} {pass : Pass L}
    (R : GRunW P L pass) (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hS : P.Small θ0)
    (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hL : PassLaws P ω o pass)
    (h0 : GInv P ω o (R.st 0)) (h : RU.GRunW.FloorDiv R) :
    ∃ π : ℕ → ℕ, (∀ j q, ((R.st j).st.pend.entry q).op ≠ 0 →
      π j ≤ ((R.st j).st.pend.entry q).grade) ∧ Tendsto π atTop atTop := by
  choose k0 hk0 using h
  let Q : ℕ → ℕ → Prop := fun k N => ∀ N' ≤ N, k0 N' ≤ k
  let π : ℕ → ℕ := fun k => Nat.findGreatest (Q k) k
  refine ⟨π, ?_, ?_⟩
  · intro k q hq
    have hinv := PX.RU.GRunW.ginv R θ0 K hP hS hK hω hL h0 k
    have hnz : ((R.st k).ori q).nz = true := by
      cases hz : ((R.st k).ori q).nz
      · exact absurd (hinv.pend.zero q hz) hq
      · rfl
    have hgr := hinv.pend.p3.grade q
    by_cases h0' : π k = 0
    · rw [h0']; exact Nat.zero_le _
    · have hQ : Q k (π k) := Nat.findGreatest_of_ne_zero rfl h0'
      have := hk0 (π k) k (hQ _ le_rfl) ((R.st k).orig q) (hinv.pend.o.live q) hnz
      exact (lt_of_lt_of_le this hgr).le
  · refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (max M ((Finset.range (M + 1)).sup k0))] with k hk
    refine Nat.le_findGreatest (le_of_max_le_left hk) fun N' hN' => ?_
    exact (Finset.le_sup (f := k0) (Finset.mem_range.2 (Nat.lt_succ_of_le hN'))).trans
      (le_of_max_le_right hk)

/-! ## Stage outputs and the exact limit on the sector -/

section Sector
variable {θ : QXRadius.RunPar} {C θ0 β' : ℝ} {K : Count.Consts} {lam βb : ℝ}

/-- **Stage outputs of the canonical run with vanishing error on the sector.** -/
theorem stages_of_conv (h : FC.LegalRunHypL θ.P θ.par θ.n C θ0 β' K lam βb) {ω : Disorder}
    {L : ℕ} (hS : QXRadius.Sector θ ω L) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∃ st : ∀ j, PMLimit.StageOutputs (KwT lam βb) (lam - 2 * βb) (boxHam θ.P.γ ω 0 L) (δ j),
        (∀ j, (st j).parts =
          (QXRadius.run θ ω L j).1.st.part.parts (QXRadius.run θ ω L j).1.st.gate) ∧
        PMLimit.Coarsening st ∧
        ∀ j, RInv θ.par (QXRadius.run θ ω L j).1 (QXRadius.run θ ω L j).2 := by
  obtain ⟨hω, hc⟩ := hS
  have hH := FC.hypY_withRq θ.bp 0 (h.hypY hω)
  have hSI := FC.startY_inv_withRq_ofL h θ.bp hω 0 L (θ.plus L)
  have hS' := SJ.withRq_small θ.bp θ.P ω 0 h.small_θ
  have hK' := SJ.withRq_compat θ.bp θ.P ω 0 h.compat
  have hV := hH.hyp.valid
  have hlaws := gpassZ_laws (L := L) (RT.withRq θ.bp θ.P ω 0) ω 0 θ0 K hV hS' hK' hω
  have hF := FC.frameExp_start_ofL (h.hypY hω).hyp 0 L (θ.plus L) h.lam_nonneg
  let Rr := ruleRunW (RT.withRq θ.bp θ.P ω 0) θ.par (θ.D L)
    (ruleGate θ.bp (RT.withRq θ.bp θ.P ω 0) ω 0)
    (I1YDefs.startY (RT.withRq θ.bp θ.P ω 0) θ.n ω 0 L θ.par (θ.plus L))
    (SB.startReg (RT.withRq θ.bp θ.P ω 0) θ.n ω 0 L θ.par) hV.a_mono
  have hfd : RU.GRunW.FloorDiv Rr := (QXRadius.conv_iff_floorDiv hV.a_mono).1 hc
  obtain ⟨π, hπ, hπt⟩ := floor_of_floorDiv Rr θ0 K hV hS' hK' hω hlaws hSI.inv hfd
  obtain ⟨st, hst, hco⟩ := RU.GRunW.stages' Rr θ0 K hV hS' hK' hω hlaws hSI.inv
    (RU.gpassZ_cell _) π hπ hF h.series h.series_sum h.budget h.hloc
  refine ⟨_, ?_, st, fun j => (hst j).2, hco, fun j => ?_⟩
  · have hδ := (δk_tendsto (RT.withRq θ.bp θ.P ω 0) θ0 hV hS' L).comp
      (tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩ :
        Tendsto (fun j => (Rr.st 0).st.k + j) atTop atTop)
    have h2 := hδ.add (pendLoad_tendsto (P := RT.withRq θ.bp θ.P ω 0) L hπt)
    rw [add_zero] at h2
    exact h2
  · exact (FC.run_from_startY (o := 0) (θ.plus L) (θ.D L)
      (ruleGate θ.bp (RT.withRq θ.bp θ.P ω 0) ω 0) θ0 K hH hS' hK' j).2.2.1

/-- **The exact outputs on the sector**: the limit of the stage outputs, with the limit radius
read off the stages. -/
theorem outputs_of_conv (h : FC.LegalRunHypL θ.P θ.par θ.n C θ0 β' K lam βb) {ω : Disorder}
    {L : ℕ} (hS : QXRadius.Sector θ ω L) :
    ∃ out : PKOutputs.Outputs (KwT lam βb) (lam - 2 * βb) (boxHam θ.P.γ ω 0 L),
      (∀ (i : Fin L) (m : ℕ), out.radius i ≤ m ↔ ∀ j, BHComponents.radius
        ((QXRadius.run θ ω L j).1.st.part.parts (QXRadius.run θ ω L j).1.st.gate) i ≤ m) ∧
      ∀ j, RInv θ.par (QXRadius.run θ ω L j).1 (QXRadius.run θ ω L j).2 := by
  obtain ⟨δ, hδ, st, hparts, hco, hR⟩ := stages_of_conv h hS
  obtain ⟨out, ho, -⟩ := PMLimit.exists_limit hδ st
  refine ⟨out, fun i m => ?_, hR⟩
  rw [PMLimit.limit_radius_le_iff hco ho i m]
  exact forall_congr' fun j => by rw [hparts j]

end Sector

/-! ## Physical cells against integer register cells -/

/-- **Under `PCoh`, a physical cell radius is at most the integer cell radius** (a part flagged
`part` is the clip of a stored cell; a singleton has radius `0`). -/
theorem radius_parts_le_cellRad {L : ℕ} {X : State L} {Rg : PP.Reg} (hP : PCoh X Rg)
    (g : Fin X.part.n → unitaryGroup (Config L) ℂ) (i : Fin L) :
    BHComponents.radius (X.part.parts g) i ≤ QXRadius.cellRad Rg (i.val : ℤ) := by
  unfold BHComponents.radius
  rw [QXRadius.foldr_max_le_iff]
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
  dsimp only
  split_ifs with hi
  · cases hb : X.isPart c
    · obtain ⟨i', hcell, -⟩ := hP.free c hb
      rw [hcell] at hi ⊢
      rw [Finset.mem_singleton] at hi
      subst hi
      unfold AJBlockTail.blockRadius
      simp [Nat.dist]
    · obtain ⟨d, hd, hcell⟩ := hP.stored c hb
      rw [hcell] at hi ⊢
      rw [mem_clip] at hi
      refine le_trans ?_ (QXRadius.le_cellRad Rg hd hi)
      unfold AJBlockTail.blockRadius
      refine Finset.sup_le fun j hj => ?_
      rw [mem_clip] at hj
      unfold Nat.dist
      omega
  · exact Nat.zero_le _

/-- **On the sector, `R_i ≤ m < L` bounds the radius of the exact outputs.** -/
theorem outputs_radius_le {θ : QXRadius.RunPar} {ω : Disorder} {L : ℕ} {i : Fin L} {m : ℕ}
    {Kw μ : ℝ} {H : Op L} (out : PKOutputs.Outputs Kw μ H)
    (hout : ∀ (i : Fin L) (m : ℕ), out.radius i ≤ m ↔ ∀ j, BHComponents.radius
        ((QXRadius.run θ ω L j).1.st.part.parts (QXRadius.run θ ω L j).1.st.gate) i ≤ m)
    (hR : ∀ j, RInv θ.par (QXRadius.run θ ω L j).1 (QXRadius.run θ ω L j).2)
    (hm : QXRadius.capR θ L i ω ≤ m) (hmL : m < L) : out.radius i ≤ m :=
  (hout i m).2 fun j => (radius_parts_le_cellRad (hR j).part _ i).trans
    (QXRadius.cellRad_le_of_capR_le hm hmL j)

end QDLimit
